"""Rebuild into an empty directory, audit all declarations and replay the kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

os.chdir(Path(__file__).resolve().parent)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--packages", type=Path, default=Path(".lake/packages"),
                 help="directory containing the nine pinned Lake packages")
cli.add_argument("--record", action="store_true", help="write verification/check.txt on success")
cli.add_argument("--prepare", action="store_true",
                 help="regenerate Pack.lean and Audit.lean from modules and focus.txt, then stop without certifying")
args = cli.parse_args()
if args.prepare and args.record:
    raise SystemExit("Prepare and verify separately")
env = dict(os.environ, LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0")
log = []
if args.record:
    Path("verification").mkdir(exist_ok=True)
    console = Path("verification/console.txt").open("w", encoding="utf-8", newline="\n")


def note(line):
    log.append(line)
    if args.record:
        print(line, file=console, flush=True)
    print(line, flush=True)


def run(cmd, cwd=None):
    res = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if args.record and str(cmd[-1]) in {"Audit.lean", "Replay.lean"}:
        Path("verification", Path(cmd[-1]).stem + ".raw.txt").write_bytes(res.stdout)
    text = res.stdout.decode("utf-8").replace("\r\n", "\n").rstrip()
    if text:
        note(text)
    if res.returncode or any(w in text for w in ("PANIC", "uncaught exception", "error:", "warning:")):
        raise SystemExit("Command failed: " + " ".join(map(str, cmd)))
    return text


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    fixed = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Replay.lean",
             "Audit.lean", "Pack.lean", "verify.py", "base.sha256", "kr.sha256", "LICENSE", "focus.txt"]
    paths = [Path(s) for s in fixed] + sorted(Path("Pack").glob("*.lean"))
    return {p.as_posix(): sha(p) for p in paths}


def proof_files():
    return {p.stem if p.parent == Path(".") else "Pack." + p.stem: p
            for p in [Path("Pack.lean"), *sorted(Path("Pack").glob("*.lean"))]}


def imports(src):
    for line in src.splitlines():
        if m := re.match(r"^\s*import\s+(.+)", line):
            for name in m[1].split("--", 1)[0].split():
                if name == "Pack" or name.startswith("Pack."):
                    yield name
                elif not name.startswith("Mathlib.") and name not in ("Lean", "Mathlib") and not name.startswith("Lean."):
                    raise SystemExit("Unexpected import: " + name)


def order(files):
    seen, done, visiting = set(), [], set()

    def visit(name):
        if name in seen:
            return
        if name in visiting:
            raise SystemExit("Cyclic import " + name)
        if name not in files:
            raise SystemExit("Missing module " + name)
        visiting.add(name)
        src = files[name].read_text(encoding="utf-8")
        if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|"
                     r"ofReduce\w*|implemented_by|extern|run_tac|run_cmd|"
                     r"proof_wanted|implementedBy|trustCompiler)\b", src):
            raise SystemExit("Unexpected construct in " + name)
        for dep in imports(src):
            visit(dep)
        visiting.remove(name)
        seen.add(name)
        done.append(name)

    visit("Pack")
    if seen != set(files):
        raise SystemExit("Unreachable sources: " + str(set(files) - seen))
    return done


def public(path):
    # Explicitly named public declarations using this project's Lean source conventions.
    stack = []
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        line = line.split("--", 1)[0].strip()
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif re.match(r"^(?:noncomputable\s+)?section(?:\s|$)", line):
            stack.append(None)
        elif re.match(r"^end(?:\s|$)", line) and stack:
            stack.pop()
        decl = re.match(r"^(?:@\[[^]]+\]\s*)*(?:(?:protected|noncomputable|public)\s+)*"
                        r"(theorem|lemma|def|abbrev|inductive|structure|opaque)\s+([^\s(:{\[]+)", line)
        if decl:
            yield (decl[1] in ("theorem", "lemma"),
                   ".".join([s for s in stack if s] + [decl[2].split(".{", 1)[0].rstrip(".")]))


check_code = """
run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  let mut extra := 0
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Pack).isPrefixOf moduleName then
      for id in info.constNames do
        decls := decls.insert id
        unless (env.checked.get.find? id).isSome do throwError "Missing declaration {id}"
      -- Include e.g. proof projections of structures alongside source theorem commands.
      for ci in info.constants do
        if let .thmInfo th := ci then
          let id := th.name
          if !isPrivateName id && !named.contains id && (← findDeclarationRangesCore? id).isSome then
            let axs ← collectAxioms id
            logInfo m!"Supplemental public proof {id} : {th.type}, axioms {axs}"
            extra := extra + 1
  if decls.isEmpty then throwError "Empty library"
  for id in named do
    unless decls.contains id do throwError "Not a project declaration {id}"
    unless (env.find? id).any (fun ci => ci.isTheorem) do throwError "Not a theorem {id}"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS {named.size} named proofs, {extra} supplemental public proofs"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
"""


def generate():
    files = proof_files()
    leaf = set(files) - {"Pack"}
    for name, path in files.items():
        if name != "Pack":
            leaf.difference_update(imports(path.read_text(encoding="utf-8-sig")))
    root = "".join(f"import {n}\n" for n in sorted(leaf))
    audit = ["import Pack", "import Lean", "open Lean", "set_option pp.funBinderTypes true", ""]
    thms = []
    for name, path in files.items():
        if name == "Pack":
            continue
        audit.append("-- " + path.name)
        for is_thm, n in public(path):
            if is_thm:
                thms.append(n)
                audit.extend(["#check " + n, "#print axioms " + n])
            else:
                audit.append("#print " + n)
    focus = [n.strip() for n in Path("focus.txt").read_text(encoding="utf-8-sig").splitlines()
             if n.strip() and not n.strip().startswith("#")]
    if not focus or len(set(focus)) != len(focus) or set(focus) - set(thms):
        raise SystemExit("Empty, repeated, or unknown theorem name in focus.txt: " + str(set(focus) - set(thms)))
    if len(thms) != len(set(thms)):
        raise SystemExit("Repeated theorem name")
    audit.extend("#print " + n for n in focus)
    names = "  let named : Array Name := #[\n    " + ",\n    ".join("`" + n for n in thms) + "]\n"
    audit.append(check_code.replace("  let env ← getEnv", names + "  let env ← getEnv"))
    for path, content in [(Path("Pack.lean"), root), (Path("Audit.lean"), "\n".join(audit))]:
        if args.prepare:
            path.write_bytes(content.encode("utf-8"))
        elif path.read_bytes() != content.encode("utf-8"):
            raise SystemExit(f"Stale {path}, run verify.py --prepare first")
    return thms, focus


if not args.prepare:
    initial = inputs()
theorems, focus = generate()
if args.prepare:
    initial = inputs()
if sha(Path("base.sha256")) != "ce18b82f5152c14246ca1ee1dce474358c7b7f679f7f648cc8543dd6e8dbac57":
    raise SystemExit("Upstream list changed")
for entry in Path("base.sha256").read_text().splitlines():
    h,n = entry.split("  ")
    if initial[n] != h: raise SystemExit("Mismatch in "+n)
note("PASS unchanged R73 inputs 5bb3c7e4faf4904b1ee50567be28daf5ca408b02")
if initial["kr.sha256"] != "aaa3b1b4a4bae20b1a5b8b1f0b2a3c1e9bafb63a03e23c4672cda160222ccb7f":
    raise SystemExit("Upstream Kr list changed")
for entry in Path("kr.sha256").read_text().splitlines():
    h,n = entry.split("  ")
    if n not in {"Audit.lean", "Pack.lean", "verify.py", "README.md"} and initial[n] != h:
        raise SystemExit("Kr mismatch in "+n)
note("PASS unchanged A-R73-KR-20261227-01 proof modules and dependency locks")
if len(json.loads(Path("lake-manifest.json").read_bytes())["packages"]) != 9:
    raise SystemExit("Expected nine packages")
files = proof_files()
if set(Path("Pack").rglob("*.lean")) | {Path("Pack.lean")} != set(files.values()):
    raise SystemExit("Unexpected source")
modules = order(files)
audit = Path("Audit.lean").read_text(encoding="utf-8")
if not theorems or sorted(theorems) != sorted(re.findall(r"^#print axioms (\S+)", audit, re.M)):
    raise SystemExit("Audit.lean does not cover the current theorem list")
note("Source checks passed for %d modules and %d named public theorems and lemmas."
     % (len(modules), len(theorems)))
if args.prepare:
    note(f"Prepared {len(modules)} modules, {len(theorems)} named proofs, {len(focus)} focus proofs. NOT VERIFIED.")
    sys.exit(0)
note("$ lean --version")
version = run(["lean", "--version"])
if "version 4.19.0," not in version or "6caaee842e94" not in version:
    raise SystemExit("Use the pinned Lean release")
paths = []
note("Checking git rev-parse HEAD and git status --porcelain --untracked-files=all")
for pkg in json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    folder = (args.packages / pkg["name"]).resolve()
    note(pkg["name"])
    if run(["git", "rev-parse", "HEAD"], folder) != pkg["rev"]:
        raise SystemExit("Dependency revision mismatch")
    if run(["git", "status", "--porcelain", "--untracked-files=all"], folder):
        raise SystemExit("Modified dependency")
    paths.append(folder / ".lake/build/lib/lean")
    if not paths[-1].is_dir():
        note("No compiled directory for this dependency. Any needed imports must still resolve.")
opts = ["lean", "-j1", "-DwarningAsError=true"]
with tempfile.TemporaryDirectory(prefix="rb-") as tmp:
    env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp, *paths]))
    note("LEAN_PATH consists of a fresh build directory and the package build paths.")
    for name in modules:
        src = files[name]
        out = src.with_suffix(".olean")
        (tmp / out).parent.mkdir(exist_ok=True)
        note("$ " + " ".join(opts) + " -o $BUILD/" + out.as_posix() + " " + src.as_posix())
        run([*opts, "-o", tmp / out, src])
    note("PASS fresh compilation")
    note("$ " + " ".join(opts) + " Audit.lean")
    text = run([*opts, "Audit.lean"])
    check = re.search(r"PASS transitive axiom audit for (\d+) declarations", text)
    if (not check or f"PASS {len(theorems)} named proofs," not in text
            or any(not re.search(r"^'" + re.escape(t) + "' (?:depends on axioms:|does not depend on any axioms)", text, re.M)
                   for t in theorems)):
        raise SystemExit("Incomplete audit")
    note("$ " + " ".join(opts) + " --run Replay.lean")
    replay = run([*opts, "--run", "Replay.lean"])
    if (f"PASS kernel replay, {len(modules)} modules, {check[1]} declarations," not in replay
            or any("\n" + name + "  " not in "\n" + replay for name in modules)):
        raise SystemExit("Incomplete replay")
    # BEGIN EXTRA REPLAY
    note("$ " + " ".join(opts) + " --run Details.lean")
    result = subprocess.run([*opts, "--run", "Details.lean"], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if args.record:
        Path("verification/Details.jsonl").write_bytes(result.stdout)
    if result.returncode:
        raise SystemExit(result.stdout[-3000:].decode("utf-8", "replace"))
    records = [json.loads(row) for row in result.stdout.splitlines()]
    last = records[-1]
    if last["row"] != "PASS" or last["unique"] != int(check[1]) or last["modules"] != len(modules):
        raise SystemExit("Details mismatch")
    note("PASS independent per-slot replay: " + json.dumps(last))
    # END EXTRA REPLAY
for pkg in json.loads(Path("lake-manifest.json").read_bytes())["packages"]:
    folder = (args.packages / pkg["name"]).resolve()
    if run(["git", "rev-parse", "HEAD"], folder) != pkg["rev"] or run(["git", "status", "--porcelain", "--untracked-files=all"], folder):
        raise SystemExit("Dependency changed: " + pkg["name"])
note("PASS dependency post-check")
if initial != inputs():
    raise SystemExit("Inputs changed during verification")
note("SHA-256 of verification inputs")
for path, digest in initial.items():
    note(f"{digest}  {path}")
lines = "\n".join(log).splitlines()
selected = ["Excerpts from check.txt, original line numbers"]
for t in focus:
    end = next(i for i, line in enumerate(lines) if line.startswith("'" + t + "' "))
    start = next(i for i in range(end-1, -1, -1) if re.match(r"^" + re.escape(t) + r"(?:\.\{|\s|$)", lines[i]))
    selected.extend(["", f"Line {start+1}", *lines[start:end+1]])
note(f"PASS {len(focus)} focus statement excerpts")
note("PASS all checks")
if args.record:
    console.close()
    target = Path("verification/check.txt")
    target.write_bytes(("\n".join(log) + "\n").encode("utf-8"))
    if target.read_bytes() != Path("verification/console.txt").read_bytes():
        raise SystemExit("Console log differs")
    Path("verification/statements.txt").write_bytes(("\n".join(selected) + "\n").encode("utf-8"))
