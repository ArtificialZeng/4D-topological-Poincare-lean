from pathlib import Path
import json,re,os,subprocess,time,hashlib
R=Path(__file__).resolve().parent;CFG=json.loads((R/'environment.json').read_text());OBJ=R/'objects'
search=list(map(Path,CFG['source_search_paths']));base=list(map(Path,CFG['LEAN_PATH'].split(':')))[1:]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s.startswith('/-',i):depth+=1;i+=2
  elif depth and s.startswith('-/',i):depth-=1;i+=2
  elif depth:i+=1
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j;out.append('\n')
  else:out.append(s[i]);i+=1
 return ''.join(out)
def imports(p):
 result=[];prelude=False
 for raw in clean(p.read_text()).splitlines():
  line=raw.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  result+=m[1].split()
 if not prelude and 'Init' not in result:result.insert(0,'Init')
 return result
resolved={};order=[];records={};missing=[]
def visit(n):
 if n in resolved:return
 frag=Path(*n.split('.')).with_suffix('.lean')
 p=next((d/frag for d in search if (d/frag).is_file()),None)
 assert p,('missing source',n)
 resolved[n]=p.resolve()
 for k in imports(p):visit(k)
 order.append(n)
visit('ActualNativeLocalDynamics')
visit('DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension')
for n in order:
 frag=Path(*n.split('.')).with_suffix('.olean')
 o=next((d/frag for d in base if (d/frag).is_file()),None)
 if o is None:
  assert n.startswith('DifferentialGeometry.'),(n,'missing nonreference')
  missing.append(n);continue
 physical=o.resolve();records[n]=dict(source=str(resolved[n]),source_sha256=sha(resolved[n]),object=str(o),physical_object=str(physical),object_sha256=sha(physical))
 if n.startswith('DifferentialGeometry.'):
  dest=OBJ/frag;dest.parent.mkdir(parents=True,exist_ok=True)
  artifacts=set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*')))
  for a in artifacts:
   link=dest.parent/a.name
   if not link.exists():link.symlink_to(a)
(R/'reference-order.json').write_text(json.dumps({n:str(resolved[n]) for n in missing},indent=2)+'\n')
(R/'development-import-provenance.json').write_text(json.dumps(records,indent=2)+'\n')
print('Missing reference modules',len(missing),missing,flush=True)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=CFG['LEAN_PATH']
for n in missing:
 p=resolved[n];out=OBJ/(n.replace('.','/')+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
 root=p
 for _ in n.split('.'):root=root.parent
 cmd=[CFG['tool'],'-DmaxHeartbeats=4000000','--root='+str(root),str(p),'-o',str(out)]
 start=time.monotonic();q=subprocess.run(cmd,cwd=CFG['cwd'],env=env,capture_output=True,text=True);log=q.stdout+q.stderr
 (R/'logs'/(n+'.log')).write_text(log);(R/'logs'/(n+'.json')).write_text(json.dumps(dict(command=cmd,exit_code=q.returncode,source_sha256=sha(p),seconds=time.monotonic()-start),indent=2)+'\n')
 print(n,q.returncode,log,flush=True)
 if q.returncode:raise SystemExit(q.returncode)
