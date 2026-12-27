import Lean
import Lean.Replay

/-! Extra per-slot check. This program does not import the project into
    the checker itself. It reads the real root and separately constructs
    the kernel environment from the direct external dependencies. -/
open Lean

namespace Details

def project (n : Name) : Bool := (`Pack).isPrefixOf n

def kind : ConstantInfo → String
  | .defnInfo _   => "def"
  | .thmInfo _    => "thm"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "induct"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"
  | .quotInfo _   => "quot"
  | .axiomInfo _  => "axiom"

/-- In addition to the native equality tests for constructors and recursors,
    compare expression binder names and annotations, also in theorem bodies. -/
def same (x y : ConstantInfo) : Bool :=
  x.name == y.name && x.levelParams == y.levelParams && x.type.equal y.type &&
  match x, y with
  | .defnInfo a, .defnInfo b => a == b && a.value.equal b.value
  | .thmInfo a, .thmInfo b => a == b && a.value.equal b.value
  | .opaqueInfo a, .opaqueInfo b => a == b && a.value.equal b.value
  | .inductInfo a, .inductInfo b =>
    a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all &&
    a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
    a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b =>
    a == b && (a.rules.zip b.rules).all fun (i,j) => i.rhs.equal j.rhs
  | _, _ => false

def emit (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj fields).compress

def check (src : Environment) : IO Unit := do
  unless src.header.moduleNames.size == src.header.moduleData.size do
    throw <| IO.userError "mismatched module arrays"
  let mut mods : Std.HashSet Name := {}
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut total := 0
  let mut thms := 0
  let mut repeats := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    if project m then
      if mods.contains m then throw <| IO.userError s!"repeated module {m}"
      mods := mods.insert m
      unless data.constNames == data.constants.map (·.name) do
        throw <| IO.userError s!"inconsistent name and declaration arrays in {m}"
      unless data.extraConstNames.isEmpty do
        throw <| IO.userError s!"unexpected code generator names in {m}"
      for dep in data.imports do
        if !project dep.module && !deps.any (fun d => d.module == dep.module) then
          deps := deps.push dep
      total := total + data.constants.size
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial || kind ci == "axiom" || kind ci == "quot" then
          throw <| IO.userError s!"rejected declaration {ci.name}"
        if let some prev := decls[ci.name]? then
          unless ci.isTheorem && same prev ci do
            throw <| IO.userError s!"invalid repeated declaration {ci.name}"
          repeats := repeats + 1
        else
          if ci.isTheorem then thms := thms + 1
          decls := decls.insert ci.name ci
  unless mods.contains `Pack && thms > 0 && total == decls.size + repeats do
    throw <| IO.userError "missing Pack root or inconsistent source totals"
  let base ← importModules deps {} 0
  let ext := src.header.moduleNames.filter fun m => !project m
  if base.header.moduleNames.any project || base.header.moduleNames.size != ext.size ||
      !ext.all (fun m => base.header.moduleNames.contains m) then
    throw <| IO.userError "external base import mismatch"
  for (n, _) in decls do
    if (base.checked.get.find? n).isSome then throw <| IO.userError s!"already in base: {n}"
  let checked ← base.replay decls
  let added := checked.constants.foldStage2 (fun a n _ => a.push n) (#[] : Array Name)
  unless added.size == decls.size && added.all (fun n => decls.contains n) do
    throw <| IO.userError "kernel declaration set mismatch"
  let mut seen : Std.HashSet Name := {}
  let mut slots := 0
  let mut thmSlots := 0
  let mut modules := 0
  let mut duplicates := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    if project m then
      modules := modules + 1
      emit [("row",toJson "module"),("module",toJson m.toString),
        ("slots",toJson data.constants.size)]
      for ci in data.constants, idx in [:data.constants.size] do
        let some original := src.checked.get.find? ci.name
          | throw <| IO.userError s!"absent from imported root: {ci.name}"
        let some rebuilt := checked.checked.get.find? ci.name
          | throw <| IO.userError s!"absent after replay: {ci.name}"
        unless same ci original && same ci rebuilt do
          throw <| IO.userError s!"changed declaration in {m} at {idx}: {ci.name}"
        let dup := seen.contains ci.name
        if dup then duplicates := duplicates + 1
        seen := seen.insert ci.name
        slots := slots + 1
        if ci.isTheorem then thmSlots := thmSlots + 1
        let (_, audit) := ((CollectAxioms.collect ci.name).run checked).run {}
        for ax in audit.axioms do
          unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
            throw <| IO.userError s!"unapproved axiom {ax} in {ci.name}"
        emit [("row",toJson "slot"),("module",toJson m.toString),("index",toJson idx),
          ("name",toJson ci.name.toString),("kind",toJson (kind ci)),
          ("private",toJson (isPrivateName ci.name)),("repeat",toJson dup),
          ("levels",toJson (ci.levelParams.map Name.toString)),("type",toJson (toString ci.type)),
          ("axioms",toJson (audit.axioms.map Name.toString))]
  unless modules == mods.size && slots == total && seen.size == decls.size &&
      thmSlots == thms + repeats && duplicates == repeats do
    throw <| IO.userError "inconsistent per-slot totals"
  emit [("row",toJson "PASS"),("modules",toJson modules),("baseModules",toJson ext.size),
    ("slots",toJson slots),("unique",toJson seen.size),("repeats",toJson duplicates),
    ("theorems",toJson thms),("thmSlots",toJson thmSlots)]

end Details

def main : IO Unit := do
  initSearchPath (← findSysroot)
  Details.check (← importModules #[{module := `Pack}] {} 0)
