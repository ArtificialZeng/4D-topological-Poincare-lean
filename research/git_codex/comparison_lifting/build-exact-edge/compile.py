from pathlib import Path
import sys,json,os,subprocess,hashlib,datetime,time
B=Path(__file__).resolve().parent
e=json.loads((B/'environment.json').read_text())
mod=sys.argv[1];tag=sys.argv[2]
if mod.startswith('Mathlib.'):
 source=Path(e['source_root'])/(mod.replace('.','/')+'.lean'); root=Path(e['source_root'])
else:
 source=Path(e['root'])/(mod+'.lean');root=Path(e['root'])
out=Path(e['object_root'])/(mod.replace('.','/')+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
if out.is_symlink():raise RuntimeError('Refusing overwrite of inherited alias')
args=[e['lean'],'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(root),str(source),'-o',str(out)]
started=time.time();r=subprocess.run(args,cwd=root,env={**os.environ,'LEAN_PATH':e['LEAN_PATH']},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=B/(tag+'.log');log.write_bytes(r.stdout)
record={'command':args,'cwd':str(root),'LEAN_PATH':e['LEAN_PATH'],'exit_code':r.returncode,'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'elapsed_seconds':round(time.time()-started,3),'source_path':str(source),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'log_path':str(log),'log_sha256':hashlib.sha256(r.stdout).hexdigest()}
(B/(tag+'.json')).write_text(json.dumps(record,indent=2)+'\n')
print(r.stdout.decode());print(json.dumps(record))
sys.exit(r.returncode)
