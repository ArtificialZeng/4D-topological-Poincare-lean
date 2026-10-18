from pathlib import Path
import json,os,re,subprocess,hashlib,importlib.util,sys
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
EV=W/'reference-build';O=EV/'objects';O.mkdir(parents=True,exist_ok=True)
cfg=json.loads((W.with_name('casson_normal_product')/'torus-environment.json').read_text())
base=[str(W.with_name('casson_planar_reference_port')/'objects')]+cfg['LEAN_PATH'].split(':')[1:]
search=[W/'ported',W.with_name('casson_planar_reference_port')/'ported']+[Path(x) for x in cfg['source_search_paths']]
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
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
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(p):return str(p.relative_to(ROOT))
record={};active=set();runs=json.loads((EV/'runs.json').read_text()) if (EV/'runs.json').exists() else []
# Complete selected-cache overlay prevents sparse namespace shadowing.
seed=json.loads((W.with_name('casson_normal_product')/'torus-evidence/cache-reuse.json').read_text())
for mod,d in seed.items():
 ob=ROOT/d['selected_path'];f=Path(*mod.split('.')).with_suffix('.olean');dest=O/f;dest.parent.mkdir(parents=True,exist_ok=True)
 for a in [ob]+list(ob.parent.glob(ob.name+'.*'))+list(ob.parent.glob(ob.stem+'.ir*')):
  q=dest.parent/a.name
  if not q.exists():q.symlink_to(a.resolve())

env=os.environ.copy();env['LEAN_PATH']=':'.join([str(O)]+base)
def resolve(m):
 if m in record:return
 assert m not in active,m
 active.add(m);f=Path(*m.split('.'));src=next((r/f.with_suffix('.lean') for r in search if (r/f.with_suffix('.lean')).is_file()),None)
 assert src,('nosource',m)
 for dep in imports(src):resolve(dep)
 ob=next((Path(b)/f.with_suffix('.olean') for b in base if (Path(b)/f.with_suffix('.olean')).is_file()),None)
 dest=O/f.with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
 forced=m in ['DifferentialGeometry.Topology.Homeomorph.PlanarGermIsotopy','DifferentialGeometry.Topology.Homeomorph.Conjugate','DifferentialGeometry.Topology.Homeomorph.ConjugateFamily']
 prev=next((d for d in runs if d['module']==m and d['exit_code']==0 and d['diagnostic_bytes']==0 and d['source_sha256']==sha(src)),None)
 if dest.is_file() and not dest.is_symlink() and prev is not None:
  record[m]=dict(prev,sha256=sha(dest))
 elif ob is not None and not forced:
  arts=[ob]+list(ob.parent.glob(ob.name+'.*'))+list(ob.parent.glob(ob.stem+'.ir*'))
  for a in arts:
   d=dest.parent/a.name
   if not d.exists():d.symlink_to(a.resolve())
  record[m]=dict(source=rel(src),source_sha256=sha(src),selected_path=rel(ob),sha256=sha(ob),mode='reused-readonly')
 else:
  assert not dest.exists(),('preserve',m)
  root=src.parents[len(f.parts)-1]
  cmd=[cfg['tool'],'-DmaxHeartbeats=4000000','--root='+str(root),str(src),'-o',str(dest)]
  p=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
  log=p.stdout+p.stderr;(EV/(m+'.log')).write_text(log)
  d=dict(module=m,source=rel(src),source_sha256=sha(src),output=rel(dest),command=cmd,exit_code=p.returncode,diagnostic_bytes=len(log.encode()),mode='fresh-library-source')
  runs.append(d);(EV/'runs.json').write_text(json.dumps(runs,indent=2)+'\n');print(m,p.returncode,len(log.encode()),flush=True)
  if p.returncode or log:print(log,flush=True);raise SystemExit(1)
  d['sha256']=sha(dest);record[m]=d
 active.remove(m)
for m in (sys.argv[1:] or ['DifferentialGeometry.Topology.Homeomorph.PlanarGermIsotopy','DifferentialGeometry.Topology.Homeomorph.Conjugate']):resolve(m)
(EV/'resolution.json').write_text(json.dumps(record,indent=2)+'\n')
(EV/'environment.json').write_text(json.dumps(dict(LEAN_PATH=env['LEAN_PATH'],tool=cfg['tool'],cwd=cfg['cwd'],source_search_paths=list(map(str,search))),indent=2)+'\n')
print('REFERENCE COMPLETE',len(runs),len(record),flush=True)
