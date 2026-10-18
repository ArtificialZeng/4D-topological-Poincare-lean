from pathlib import Path
import hashlib, importlib.util, json, os, subprocess, sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent; ROOT=W.parents[2]
c=json.loads((ROOT/'research/parallel_codex/edwards_kirby_multi_handle/index-two-deformation-independent/environment.json').read_text())
base=[p for p in c['LEAN_PATH'].split(':') if '/research/' not in p]
obj=W/'development-objects';obj.mkdir(exist_ok=True)
native_dg=ROOT/'stable435/differential-geometry/.lake/build/lib/lean/DifferentialGeometry'
if not (obj/'OVERLAY_READY').exists():
 for p in native_dg.rglob('*'):
  if not p.is_file():continue
  target=obj/'DifferentialGeometry'/p.relative_to(native_dg)
  target.parent.mkdir(parents=True,exist_ok=True)
  if not target.exists():target.symlink_to(p)
 (obj/'OVERLAY_READY').write_text('Read-only native cache symlinks; missing prerequisites compiled here.\n')
e=os.environ.copy();e.pop('LEAN_SYSROOT',None);e.pop('LEAN_SRC_PATH',None);e['LEAN_PATH']=':'.join([str(obj),*base])
n=sys.argv[1] if len(sys.argv)>1 else 'DerivedHandlePair'
stage=sys.argv[2] if len(sys.argv)>2 else 'compile'
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
search=[W,*[Path(p) for p in c['source_search_paths'] if '/research/' not in p]]
def imports(p):
 out=[];pre=False
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l=='module':continue
  if l=='prelude':pre=True;continue
  import re
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
seen={};order=[]
def resolve(m):
 if m in seen:return
 f=Path(*m.split('.')).with_suffix('.lean')
 p=next((p/f for p in search if (p/f).is_file()),None)
 assert p,('missing source',m)
 seen[m]=p
 for d in imports(p):resolve(d)
 order.append(m)
resolve(n)
missing=[]
for m in order:
 f=Path(*m.split('.')).with_suffix('.olean')
 if m==n or any((Path(p)/f).is_file() for p in base):continue
 missing.append(m)
(W/'development-prerequisites.json').write_text(json.dumps({m:str(seen[m].relative_to(ROOT)) for m in missing},indent=2)+'\n')
print('missing reference prerequisite count',len(missing),flush=True)
for m in missing:
 out=obj/Path(*m.split('.')).with_suffix('.olean')
 if out.is_file():continue
 out.parent.mkdir(parents=True,exist_ok=True)
 root=next(p for p in search if seen[m].is_relative_to(p))
 rr=subprocess.run([c['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(root),str(seen[m]),'-o',str(out)],cwd=c['cwd'],env=e,capture_output=True,text=True)
 (W/('dependency-'+m.split('.')[-1]+'.log')).write_text(rr.stdout+rr.stderr)
 print('dependency',m,rr.returncode,flush=True)
 if rr.returncode:print(rr.stdout+rr.stderr);sys.exit(rr.returncode)
r=subprocess.run([c['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(W/(n+'.lean')),'-o',str(obj/(n+'.olean'))],cwd=c['cwd'],env=e,capture_output=True,text=True)
(W/(stage+'.log')).write_text(r.stdout+r.stderr)
print(r.stdout+r.stderr);print('exit',r.returncode)
sys.exit(r.returncode)
