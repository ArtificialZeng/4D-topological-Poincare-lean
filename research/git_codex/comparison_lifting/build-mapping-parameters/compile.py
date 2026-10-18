from pathlib import Path
import sys,json,os,subprocess,hashlib,datetime,time
B=Path(__file__).resolve().parent
e=json.loads((B/'environment.json').read_text())
mod=sys.argv[1];tag=sys.argv[2]
source=Path(e['root'])/(mod+'.lean') if mod=='MappingParameters' else B/(mod+'.lean')
root=Path(e['root']) if mod=='MappingParameters' else B
out=Path(e['object_root'])/(mod+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
if out.is_symlink():raise RuntimeError('Refusing overwrite of inherited alias')
args=[e['lean'],'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(root),str(source),'-o',str(out)]
start=time.time();data=source.read_bytes();r=subprocess.run(args,cwd=root,env={**os.environ,'LEAN_PATH':e['LEAN_PATH']},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(B/(tag+'.source.lean')).write_bytes(data);(B/(tag+'.log')).write_bytes(r.stdout)
a={'command':args,'cwd':str(root),'LEAN_PATH':e['LEAN_PATH'],'exit_code':r.returncode,'elapsed_seconds':round(time.time()-start,3),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_path':str(source),'source_sha256':hashlib.sha256(data).hexdigest(),'log_sha256':hashlib.sha256(r.stdout).hexdigest()}
(B/(tag+'.json')).write_text(json.dumps(a,indent=2)+'\n')
print(r.stdout.decode());print(json.dumps(a));sys.exit(r.returncode)
