from pathlib import Path
import hashlib,json,os,subprocess,sys,time
W=Path(__file__).resolve().parent
D=W/'development';D.mkdir(exist_ok=True)
O=D/'objects';O.mkdir(exist_ok=True)
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
tool=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
paths=[D/'native-objects',tool.parent.parent/'lib/lean']
paths += sorted((L/'stable435/formal/.lake/packages').glob('*/.lake/build/lib/lean'))
paths += [L/'stable435/differential-geometry/.lake/build/lib/lean']
cfg={'tool':str(tool),'cwd':str(W),'LEAN_PATH':':'.join(map(str,[O,*paths])),'scope':'DEVELOPMENT proper ray foundation; native/reference only'}
(D/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=cfg['LEAN_PATH'];env['PYTHONDONTWRITEBYTECODE']='1'
for m in sys.argv[1:] or ['ProperRay']:
 p=W/(m+'.lean');h=hashlib.sha256(p.read_bytes()).hexdigest()
 n=len(list(D.glob(m+'-*.json')))+1;stem=f'{m}-{n:03d}'
 (D/(stem+'.source.txt')).write_bytes(p.read_bytes())
 cmd=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(p),'-o',str(O/(m+'.olean'))]
 start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,text=True,capture_output=True,timeout=300)
 s=r.stdout+r.stderr;(D/(stem+'.log')).write_text(s)
 (D/(stem+'.json')).write_text(json.dumps({'command':cmd,'exit_code':r.returncode,'source_sha256':h,'seconds':time.monotonic()-start},indent=2)+'\n')
 print(stem,r.returncode,s,flush=True)
 if r.returncode:break
