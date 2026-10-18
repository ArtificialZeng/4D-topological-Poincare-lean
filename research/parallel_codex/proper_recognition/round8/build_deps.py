from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time,difflib
sys.dont_write_bytecode=True
w=Path(__file__).resolve().parent;root=w.parents[3];ref=root/'stable435/differential-geometry'
prior=json.loads((w/'evidence/environment.json').read_text())
base=[p for p in prior['LEAN_PATH'].split(':') if p != str(w/'objects')];env=os.environ.copy();env['LEAN_PATH']=':'.join([str(w/'objects')]+base)
search=[w/'ported',w]+[Path(p) for p in prior['source_search_paths']]
tool=Path(prior['tool']);ev=w/'evidence'
memo_path=ev/'iteration-hash-memo.json';memo=json.loads(memo_path.read_text()) if memo_path.exists() else {}
def sha(p):
 p=p.resolve();st=p.stat();key=str(p)+'|'+str(st.st_size)+'|'+str(st.st_mtime_ns)
 if key not in memo:memo[key]=hashlib.sha256(p.read_bytes()).hexdigest()
 return memo[key]
# Header parser strips comments before handling both old and module/public import syntax.
spec=__import__('importlib.util',fromlist=['x']).spec_from_file_location('parser',root/'research/build435stable/verify-current.py')
p=__import__('importlib.util',fromlist=['x']).module_from_spec(spec);spec.loader.exec_module(p)
def imports(src):
 out=[]
 for l in p.without_comments(src.read_text()).splitlines():
  l=l.strip()
  if not l or l in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out+=m[1].split()
 return out
def source(name):
 rel=Path(*name.split('.')).with_suffix('.lean')
 for d in search:
  if (d/rel).is_file():return d/rel,d
 raise RuntimeError('missing source '+name)
def objpath(name):return w/'objects'/Path(*name.split('.')).with_suffix('.olean')
def existing(name):
 rel=Path(*name.split('.')).with_suffix('.olean')
 return next((Path(d)/rel for d in [str(w/'objects')]+base if (Path(d)/rel).is_file()),None)
order=[];seen=set();reused={}
def visit(name):
 if name in seen:return
 seen.add(name)
 s,d=source(name)
 for n in imports(s):visit(n)
 o=existing(name)
 if o:
  reused[name]={'object':str(o),'sha256':sha(o),'source':str(s),'source_sha256':sha(s)}
 else:order.append((name,s,d))
targets=[a for a in sys.argv[1:] if not a.startswith('--')]
for n in targets:visit(n)
(ev/'dependency-plan.json').write_text(json.dumps({'targets':targets,'missing_modules':[{'module':n,'source':str(s),'sha256':sha(s)} for n,s,d in order],'reused':reused},indent=2)+'\n')
(ev/'dependency-environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'tool':str(tool),'source_search_paths':list(map(str,search)),'round6_provenance':'independent fresh2/all6 PASS; only independent selected objects','shared_sources_and_objects_read_only':True},indent=2)+'\n')
# Lean resolves a namespace at the first prefix containing its directory.
# Mirror selected cached objects as READ-ONLY symlink targets when fresh
# DifferentialGeometry/Mathlib objects make round7 that first prefix.
lp=ev/'cache-links.json';links={r['link']:r for r in json.loads(lp.read_text())} if lp.exists() else {}
for name,r in reused.items():
 if name.split('.')[0] not in ['DifferentialGeometry','Mathlib']:continue
 local=objpath(name);target=Path(r['object']).resolve()
 if str(target).startswith(str(w/'objects')):continue
 artifacts=[target]+list(target.parent.glob(target.name+'.*'))+list(target.parent.glob(target.stem+'.ir*'))
 for src in artifacts:
  dst=local.parent/src.name
  if not dst.exists():dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(src)
  if dst.is_symlink():links[str(dst)]={'module':name,'link':str(dst),'target':str(src),'target_sha256':sha(src)}
lp.write_text(json.dumps(list(links.values()),indent=2)+'\n')
memo_path.write_text(json.dumps(memo)+'\n')
print('planned missing modules:',len(order),flush=True)
if '--plan' in sys.argv:sys.exit(0)
history=ev/'dependency-builds.json';runs=json.loads(history.read_text()) if history.exists() else []
for name,s,d in order:
 out=objpath(name);out.parent.mkdir(parents=True,exist_ok=True)
 cmd=[str(tool),'--root='+str(d),str(s),'-o',str(out)]
 t=time.time();r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
 log=ev/'dependency-logs'/Path(*name.split('.')).with_suffix('.log');log.parent.mkdir(parents=True,exist_ok=True);log.write_text(r.stdout+r.stderr)
 rec={'module':name,'source':str(s),'source_sha256':sha(s),'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len((r.stdout+r.stderr).encode()),'warning_count':(r.stdout+r.stderr).count('warning:'),'log':str(log),'seconds':round(time.time()-t,2)}
 if r.returncode==0:rec.update({'object':str(out),'object_sha256':sha(out)})
 runs.append(rec);history.write_text(json.dumps(runs,indent=2)+'\n')
 print(name,r.returncode,rec['seconds'],flush=True)
 if r.returncode:
  print(r.stdout+r.stderr,flush=True);sys.exit(r.returncode)
