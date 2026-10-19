from pathlib import Path
import json,subprocess,os,sys,hashlib,time
w=Path(__file__).resolve().parent
e=json.loads((w/'development/environment.json').read_text())
modules=sys.argv[1:] or ['ThreeHandleCollarRegions','ThreeHandleInitialPatch','ThreeHandleSeamGoodPosition','ThreeHandleTwoStageExtension','ThreeHandleNormalizedExtension']
env=os.environ.copy();env['LEAN_PATH']=e['LEAN_PATH']
for mod in modules:
 src=w/(mod+'.lean');out=w/'development/objects'/(mod+'.olean')
 attempt=1
 while (w/'development'/('%s-%03d.log'%(mod,attempt))).exists():attempt+=1
 command=[e['tool'],'-DautoImplicit=false','-DmaxHeartbeats=4000000','--root='+str(w),str(src),'-o',str(out)]
 started=time.monotonic();r=subprocess.run(command,cwd=w,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 log=w/'development'/('%s-%03d.log'%(mod,attempt));log.write_bytes(r.stdout)
 record={'command':command,'exit_code':r.returncode,'seconds':time.monotonic()-started,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'object_sha256':hashlib.sha256(out.read_bytes()).hexdigest() if out.exists() else None,'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest()}
 log.with_suffix('.json').write_text(json.dumps(record,indent=2)+'\n')
 print(mod,r.returncode,len(r.stdout),flush=True)
 if r.returncode or r.stdout:
  print(r.stdout.decode(errors='replace'));sys.exit(r.returncode or 2)
