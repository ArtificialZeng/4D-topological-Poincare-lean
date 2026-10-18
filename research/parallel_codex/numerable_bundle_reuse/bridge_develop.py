"""Complete-source 4.35 port development in an isolated complete namespace overlay."""
from pathlib import Path
import os,re,sys,json,hashlib,importlib.util,subprocess,time,difflib
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;ROOT=W.parents[2];D=W/'bridge-development';O=D/'objects';O.mkdir(parents=True,exist_ok=True)
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';FORMAL=ROOT/'stable435/formal'
pkgs=[p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
base=[FORMAL/'.lake/build/lib/lean',ROOT/'stable435/differential-geometry/.lake/build/lib/lean']+[p/'.lake/build/lib/lean' for p in pkgs]+[ROOT/'toolchains/lean-4.35.0-darwin_aarch64/lib/lean']
search=[W/'ported',W,FORMAL,ROOT/'stable435/differential-geometry']+pkgs+[ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean',ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean/lake']
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(p):return str(p.relative_to(ROOT))
def save(n,v):(D/n).write_text(json.dumps(v,indent=2)+'\n')
def imports(p):
 out=[];pre=False
 for line in parser.without_comments(p.read_text()).splitlines():
  l=line.strip()
  if not l or l=='module':continue
  if l=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
resolved={};order=[]
def resolve(n):
 if n in resolved:return
 f=Path(*n.split('.')).with_suffix('.lean');p=next((s/f for s in search if(s/f).is_file()),None);assert p,('nosource',n)
 resolved[n]=p.resolve()
 for d in imports(p):resolve(d)
 order.append(n)
resolve(sys.argv[1] if len(sys.argv)>1 else 'SectionPreservingTrivialization')
ours=[n for n in order if resolved[n].is_relative_to(W)]
cache={};missing=[]
for n in order:
 if n in ours:continue
 f=Path(*n.split('.')).with_suffix('.olean');p=next((s/f for s in base if(s/f).is_file()),None);dest=O/f;dest.parent.mkdir(parents=True,exist_ok=True)
 if p:
  target=p.resolve();arts=sorted(set([target]+list(target.parent.glob(target.name+'.*'))+list(target.parent.glob(target.stem+'.ir*'))))
  for a in arts:
   q=dest.parent/a.name
   if not q.exists():q.symlink_to(a.resolve())
  cache[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),selected_path=rel(p),sha256=sha(target),artifacts=list(map(rel,arts)))
 else:missing.append(n)
save('cache-provenance.json',cache);save('resolved-real-headers.json',{n:rel(p) for n,p in resolved.items()});save('environment.json',dict(LEAN_PATH=str(O),source_search_paths=list(map(str,search)),tool=str(TOOL),cwd=str(FORMAL),own_order=ours,missing_native=missing))
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=str(O)
runs=json.loads((D/'runs.json').read_text()) if(D/'runs.json').exists() else []
print('headers',len(resolved),'own',len(ours),'missing-native',missing,flush=True)
for n in order:
 if n not in ours and n not in missing:continue
 p=resolved[n];out=O/Path(*n.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 prev=next((r for r in reversed(runs) if r['module']==n and r['source_sha256']==sha(p) and r['exit_code']==0 and r['diagnostic_bytes']==0),None)
 if prev and out.is_file() and sha(out)==prev['object_sha256']:continue
 cmd=[str(TOOL),'-DautoImplicit=false','--root='+str(p.parents[len(n.split('.'))-1]),str(p),'-o',str(out)]
 st=time.monotonic();q=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True);log=q.stdout+q.stderr;(D/(n+'.log')).write_text(log)
 r=dict(module=n,source=rel(p),source_sha256=sha(p),command=cmd,output=rel(out),exit_code=q.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-st)
 if q.returncode==0:r['object_sha256']=sha(out)
 runs.append(r);save('runs.json',runs);print(n,q.returncode,len(log.encode()),flush=True)
 if q.returncode or log:
  print(log,flush=True);raise SystemExit(1)
print('COMPLETE',flush=True)
