"""Run from the distribution. Input: verified Zenodo ZIP, Lean 4.19 bin + prebuilt packages."""
import argparse,hashlib,json,os,pathlib,re,shutil,subprocess,sys,time,zipfile,ctypes
P=pathlib.Path
home=P(__file__).resolve().parent
def mem():
    if os.name!='nt':return 100000
    x=(ctypes.c_ulonglong*8)()
    x[0]=64
    assert ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(x))
    return x[2]//(1024**2)
def sha(b):return hashlib.sha256(b).hexdigest()
def run(args):
    w=args.work.resolve()
    if args.quick:
        w.mkdir(parents=True,exist_ok=True)
    else:
        w.mkdir(parents=True,exist_ok=False)
    files={}
    z=args.archive.read_bytes()
    assert sha(z)==json.loads((home.parent/'公开归档.json').read_text(encoding='utf8'))['25684633']['sha256']
    assert hashlib.md5(z).hexdigest()=='542ace8576c90010f2a393c5b8ebbcf4'
    with zipfile.ZipFile(args.archive) as f:
        for p in f.namelist():
            if re.fullmatch('BatchExtensions/Lean/Pack/[A-Za-z0-9]+[.]lean',p):
                files['Pack.'+P(p).stem]=f.read(p)
    local=[p for p in home.glob('*.lean') if p.stem not in ['Audit','Replay']]
    files.update({p.stem:p.read_bytes() for p in local})
    env=os.environ.copy()
    packages=sorted(p for p in args.packages.glob('*/.lake/build/lib/lean') if p.is_dir())
    env.update(LEAN_PATH=os.pathsep.join(map(str,[w]+packages)),LEAN_NUM_THREADS='1',PATH=str(args.bin)+os.pathsep+env['PATH'])
    for k in ['LEAN_SRC_PATH','LEAN_SYSROOT']:env.pop(k,None)
    print('available MiB',mem(), 'packages',len(packages),flush=True)
    inputs={}
    timings={}
    def execute(name,opts):
        for _ in range(180):
            if mem()>(3100 if name=='Replay' else 1450):break
            time.sleep(4)
        else: raise RuntimeError('low memory')
        t=time.time()
        cmd=[str(args.bin/('lean.exe' if os.name=='nt' else 'lean'))]+opts
        r=subprocess.run(cmd,cwd=w,env=env,capture_output=True)
        timings[name]=round(time.time()-t,2)
        for suffix,s in [('out',r.stdout),('err',r.stderr)]:
            (w/(name+'.'+suffix)).write_bytes(s)
        result=r.stdout.decode('utf8',errors='replace').replace('\r','')
        if r.returncode or r.stderr.strip() or re.search(r'(?:error|warning):|sorryAx|admitAx|Lean\.ofReduceBool|Lean\.trustCompiler',result):
            print(result[:9500],r.stderr.decode('utf8',errors='replace')[:2000])
            raise SystemExit(name+' failed code '+str(r.returncode))
        print(name,'OK',timings[name],flush=True)
        return result
    ver=execute('version',['--version'])
    assert '4.19.0' in ver and '6caaee842e94' in ver
    done=set()
    def build(mod):
        if mod in done:return
        data=files[mod]
        for dep in re.findall(r'^import ([\w.]+)',data.decode('utf8'),re.M):
            if dep in files:build(dep)
        done.add(mod)
        p=P(*mod.split('.')).with_suffix('.lean')
        name=str(p).replace('\\','/')
        inputs[name]=sha(data)
        (w/p.parent).mkdir(exist_ok=True)
        if args.quick and (w/p.with_suffix('.olean')).exists() and mod not in args.quick and (w/p).read_bytes()==data:return
        (w/p).write_bytes(data)
        execute(mod,['-j1','-DwarningAsError=true','-o',str(p.with_suffix('.olean')),str(p)])
    for name in args.quick or ['Transfer']:build(name)
    if args.quick:return
    assert set(p.stem for p in local)<=done
    for name in ['Audit','Replay']:
        p=name+'.lean'
        data=(home/p).read_bytes()
        inputs[p]=sha(data)
        (w/p).write_bytes(data)
        res=execute(name,['-j1','-DwarningAsError=true']+(['--run'] if name=='Replay' else [])+[p])
        if name=='Audit':
            deps=re.findall(r'depends on axioms: \[([^\]]*)\]',res)
            expected=data.decode().count('#print axioms ')
            assert len(deps)+res.count('does not depend on any axioms')==expected
            assert deps and all(set(a.strip() for a in s.split(',')) <= {'propext','Classical.choice','Quot.sound'} for s in deps)
        else:
            assert 'PASS kernel replay, '+str(len(done))+' modules,' in res
    checks=dict(version=ver.strip(),archive=sha(z),sourceSHA256=inputs,seconds=timings,modules=len(done),parentModules=sum(n.startswith('Pack.') for n in done),exitCodes='all zero',stderrBytes=sum(f.stat().st_size for f in w.glob('*.err')),replay=res.strip().splitlines()[-1],availableMiBAfter=mem())
    assert checks['stderrBytes']==0
    (w/'checks.json').write_text(json.dumps(checks,indent=2),encoding='utf8')
    print(checks['replay'])
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for a in ['work','archive','packages','bin']:ap.add_argument('--'+a,type=lambda s:P(s).resolve(),required=True)
    ap.add_argument('--quick',nargs='+')
    run(ap.parse_args())
