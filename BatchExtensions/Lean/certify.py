"""Make a locked copy, rebuild, replay twice, and cross-check raw evidence."""
from pathlib import Path
import json,os,sys,subprocess,re,shutil,argparse,hashlib,tempfile,collections,time
if not __debug__: raise SystemExit("Use normal Python without -O")
p=Path(__file__).resolve().parent
cli=argparse.ArgumentParser()
cli.add_argument('--packages',required=True,type=Path)
cli.add_argument('--work',required=True,type=Path,help='empty private working directory')
cli.add_argument('--record',action='store_true',help='also save successful evidence beside this file')
args=cli.parse_args()
w=args.work.resolve()
w.mkdir(parents=True,exist_ok=True)
assert not list(w.iterdir()),'workspace must be empty'
pkg=args.packages.resolve()
def sha(x):
    with x.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def manifest(paths):
    return ''.join(sha(x)+'  '+n+'\n' for n,x in sorted(paths)).encode()
def inputs(root):
    files=[f for f in root.iterdir() if f.is_file() and f.name!='README.md']
    files+=list((root/'Pack').rglob('*.lean'))
    files+=[f for f in (root/'parent').iterdir() if f.is_file()]
    return manifest([(f.relative_to(root).as_posix(),f) for f in files])
def lock_external():
    exe=Path(shutil.which('lean')).resolve()
    paths=[('bin/lean',exe)]
    for f in exe.parent.glob('*lean*.dll'):
        paths.append(('bin/'+f.name,f))
    roots={'sysroot':exe.parent.parent/'lib/lean'}
    for a in json.loads((p/'lake-manifest.json').read_bytes())['packages']:
        roots[a['name']]=pkg/a['name']/'.lake/build/lib/lean'
    assert len(roots)==10
    for name,root in roots.items():
        assert not (root/'Pack').exists() and not (root/'Pack.olean').exists()
        for f in root.rglob('*.olean'):
            paths.append((name+'/'+f.relative_to(root).as_posix(),f))
    return manifest(paths)
def check_parent():
    u=p/'parent'
    off={'Pack.lean','Audit.lean','focus.txt','verify.py','README.md'}
    for item in (u/'parent.sha256').read_text('utf8').splitlines():
        h,n=item.split('  ')
        assert sha((u if n in off else p)/n)==h,n
    assert re.sub(rb'    # BEGIN EXTRA REPLAY\n.*?    # END EXTRA REPLAY\n',b'',(p/'verify.py').read_bytes(),flags=re.S)==(u/'verify.py').read_bytes()
    assert (p/'focus.txt').read_bytes().endswith((u/'focus.txt').read_bytes())
def cross(v):
    logs=(v/'check.txt').read_bytes()
    assert logs==(v/'console.txt').read_bytes()==(v/'process.txt').read_bytes().replace(b'\r\n',b'\n')
    def extract(n):
        r=(v/(n+'.raw.txt')).read_bytes().replace(b'\r\n',b'\n').rstrip()
        assert r in logs
        return r.decode('utf8')
    audit=extract('Audit')
    replay=extract('Replay')
    records=[json.loads(s) for s in (v/'Details.jsonl').read_bytes().splitlines()]
    expected={'Pack'}|{'Pack.'+f.stem for f in (p/'Pack').glob('*.lean')}
    counts={m:int(a) for m,a in re.findall(r'^(Pack\S*)  (\d+) declarations$',replay,re.M)}
    assert set(counts)==expected
    assert len(re.findall(rb'^\$ lean -j1 -DwarningAsError=true -o ',logs,re.M))==len(expected)
    idx=0
    mods=set()
    seen={}
    repeats=[]
    priv=0
    thm=0
    union=set()
    for row in records[:-1]:
        mod=row['module']
        if row['row']=='module':
            assert mod not in mods and row['slots']==counts[mod]
            if mods:assert idx==counts[cur]
            cur=mod
            mods.add(mod)
            idx=0
            continue
        assert row['row']=='slot' and cur==mod and row['index']==idx
        idx+=1
        name=row['name']
        assert row['type'] and row['repeat']==(name in seen)
        assert set(row['axioms'])<={'propext','Quot.sound','Classical.choice'}
        union.update(row['axioms'])
        priv+=int(row['private'])
        if row['repeat']:
            assert row['kind']=='thm'
            assert all(row[f]==seen[name][f] for f in ('type','levels','kind','axioms'))
            repeats.append(name)
        else:
            thm+=int(row['kind']=='thm')
            seen[name]=row
    assert idx==counts[cur] and mods==expected
    assert repeats==re.findall(r'^  identical theorem (.*)$',replay,re.M)
    total=sum(counts.values())
    assert total==len(seen)+len(repeats)
    assert f'{total} entries, {len(repeats)} identical repeats' in replay
    assert f'PASS kernel replay, {len(mods)} modules, {len(seen)} declarations, {thm} theorem declarations' in replay
    assert f'PASS transitive axiom audit for {len(seen)} declarations,' in audit
    last=records[-1]
    assert last==dict(row='PASS',modules=len(mods),slots=total,unique=len(seen),repeats=len(repeats),theorems=thm,thmSlots=thm+len(repeats),baseModules=last['baseModules'])
    named=re.findall(r'^#print axioms (\S+)$',(p/'Audit.lean').read_text('utf8'),re.M)
    for n in named:
        assert seen[n]['kind']=='thm'
        m=re.findall("^'"+re.escape(n)+"' (.*)$",audit,re.M)
        assert len(m)==1 and set(re.findall(r'Classical\.choice|propext|Quot\.sound',m[0]))==set(seen[n]['axioms']),n
    focus=(p/'focus.txt').read_text("utf8").splitlines()
    for n in focus:
        assert re.search(r'^theorem '+re.escape(n)+r'(?:\.\{|\s|$)',audit,re.M), n
    summary=dict(last,named=len(named),focus=len(focus),privateSlots=priv,repeatNames=repeats,allowedUsed=sorted(union),moduleSlots=counts)
    return json.dumps(summary,ensure_ascii=False,indent=2)
check_parent()
a=inputs(p)
b=lock_external()
print('Locked',len(a.splitlines()),'local inputs and',len(b.splitlines()),'external files',flush=True)
root=w/'clean'
root.mkdir()
for line in a.decode().splitlines():
    h,n=line.split('  ')
    f=root/n
    f.parent.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(p/n,f)
assert inputs(root)==a and not list(root.rglob('*.olean'))
v=root/'verification'
v.mkdir()
(v/'inputs.sha256').write_bytes(a)
(v/'external.sha256').write_bytes(b)
env=dict(os.environ,LEAN_NUM_THREADS='1',TEMP=str(w),TMP=str(w),GIT_OPTIONAL_LOCKS='0')
for name in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS']:
    env.pop(name,None)
start=time.time()
with (v/'process.txt').open('wb') as log:
    subprocess.run([sys.executable,'-B','-X','utf8','verify.py','--packages',pkg,'--record'],cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
summary=cross(v)
assert a==inputs(p)==inputs(root)
assert b==lock_external()
check_parent()
(v/'cross.json').write_text(summary+'\n','utf8')
record=f"PASS fresh copy, byte-for-byte input and external postcheck, raw logs, all slots and proof coverage. Time {time.time()-start:.1f}s\n"
(v/'result.txt').write_bytes(record.encode())
if args.record:
    target=p/'verification'
    if target.exists() and list(target.iterdir()): raise SystemExit('Existing record kept, new results are under --work')
    shutil.copytree(v,target,dirs_exist_ok=True)
    for f in v.iterdir():assert sha(f)==sha(target/f.name)
print(summary,record,sep='\n')
