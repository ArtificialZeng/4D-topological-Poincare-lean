from pathlib import Path
import json,os,subprocess,re,hashlib
r=Path(__file__).resolve().parent;w=r.parent;c=json.loads((r/'environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=c['LEAN_PATH']
records=json.loads((r/'dependency-links.json').read_text());known={x['module'] for x in records}
for i in range(40):
 cmd=[c['tool'],'-DmaxHeartbeats=2000000','--root='+str(w),str(w/'RegularSlabFields.lean'),'-o',str(r/'objects/RegularSlabFields.olean')]
 q=subprocess.run(cmd,cwd=c['cwd'],env=env,capture_output=True,text=True);out=q.stdout+q.stderr;(r/'logs/RegularSlabFields.log').write_text(out)
 m=re.search("of module ([A-Za-z0-9_.]+) does not exist",out)
 if not m:
  print(q.returncode,out);break
 n=m[1];frag=Path(*n.split('.')).with_suffix('.olean')
 source=next((Path(d)/frag for d in c['LEAN_PATH'].split(':')[1:] if (Path(d)/frag).is_file()),None)
 if source is None:print('NO OBJECT',n,out);break
 dest=r/'objects'/frag;dest.parent.mkdir(parents=True,exist_ok=True);dest.symlink_to(source.resolve())
 for p in list(source.parent.glob(source.name+'.*'))+list(source.parent.glob(source.stem+'.ir*')):
  d=dest.parent/p.name
  if not d.exists():d.symlink_to(p.resolve())
 records.append(dict(module=n,object=str(dest),target=str(source.resolve()),object_sha256=hashlib.sha256(source.read_bytes()).hexdigest()))
 (r/'dependency-links.json').write_text(json.dumps(records,indent=2)+'\n');print('linked',n,flush=True)
