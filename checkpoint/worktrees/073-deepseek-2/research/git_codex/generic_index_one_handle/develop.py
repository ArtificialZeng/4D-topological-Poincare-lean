from pathlib import Path
import json,subprocess,os,sys,hashlib,time
w=Path(__file__).resolve().parent
e=json.loads((w/'development/environment.json').read_text())
mods=sys.argv[1:] or json.loads((w/'source-order.json').read_text())
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env['LEAN_PATH']=e['LEAN_PATH']
for mod in mods:
 src=w/(mod+'.lean');out=w/'development/objects'/(mod+'.olean');attempt=1
 while (w/'development'/('%s-%03d.log'%(mod,attempt))).exists():attempt+=1
 prefix=w/'development'/('%s-%03d'% (mod,attempt))
 command=[e['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(w),str(src),'-o',str(out)]
 started=time.monotonic();r=subprocess.run(command,cwd=w,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=300)
 prefix.with_suffix('.log').write_bytes(r.stdout)
 prefix.with_suffix('.source.txt').write_bytes(src.read_bytes())
 rec={'command':command,'exit_code':r.returncode,'seconds':time.monotonic()-started,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'object_sha256':hashlib.sha256(out.read_bytes()).hexdigest() if out.exists() else None,'diagnostic_bytes':len(r.stdout)}
 prefix.with_suffix('.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(mod,r.returncode,len(r.stdout),flush=True)
 if r.returncode or r.stdout:
  print(r.stdout.decode(errors='replace'));sys.exit(r.returncode or 2)
