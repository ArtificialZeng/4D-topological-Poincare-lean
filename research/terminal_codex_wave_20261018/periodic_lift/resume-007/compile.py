from pathlib import Path
import json,os,subprocess,sys,time
r=Path(__file__).resolve().parent
e=json.loads((r/'environment.json').read_text())
src=r/(sys.argv[1] if len(sys.argv)>1 else 'MultiCoordinateBlock.lean')
env=os.environ.copy();env['LEAN_PATH']=e['LEAN_PATH']
cmd=[e['tool'],'--root='+str(r),str(src),'-o',str(r/'objects'/(src.stem+'.olean'))]
t=time.monotonic();p=subprocess.run(cmd,cwd=e['cwd'],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(r/(src.stem+'.log')).write_text(p.stdout)
(r/(src.stem+'.build.json')).write_text(json.dumps({'command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-t,'cwd':e['cwd']},indent=2)+'\n')
print(p.stdout,end='');sys.exit(p.returncode)
