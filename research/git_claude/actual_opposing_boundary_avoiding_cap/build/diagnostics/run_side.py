import json,os,subprocess,sys,time,resource
envf,src=sys.argv[1],sys.argv[2]
e=json.load(open(envf)); env=dict(os.environ); env['LEAN_PATH']=e['LEAN_PATH']
t=time.time(); p=subprocess.run([e['lean'],src],env=env,capture_output=True,text=True,timeout=600)
print(p.stdout[-3000:],p.stderr[-3000:],'exit',p.returncode,'time %.1f'%(time.time()-t))
