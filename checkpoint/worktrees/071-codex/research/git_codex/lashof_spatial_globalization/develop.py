from pathlib import Path
import hashlib,json,os,subprocess,sys,time
W=Path(__file__).resolve().parent
D=W/'development';D.mkdir(exist_ok=True)
O=D/'objects';O.mkdir(exist_ok=True)
cfg=json.loads((W.parent/'regular_horn_face_pasting/evidence/environment.json').read_text())
paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W.parent/'regular_horn_face_pasting')]
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(O),*paths]),scope='DEVELOPMENT spatial locally finite source-neighborhood stability')
(D/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=cfg['LEAN_PATH']
for m in sys.argv[1:] or ['SpatialNeighborhoodStability']:
  p=W/(m+'.lean');h=hashlib.sha256(p.read_bytes()).hexdigest()
  n=len(list(D.glob(m+'-*.json')))+1;stem=f'{m}-{n:03d}'
  (D/(stem+'.source.txt')).write_bytes(p.read_bytes())
  cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(p),'-o',str(O/(m+'.olean'))]
  start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,text=True,capture_output=True,timeout=300)
  s=r.stdout+r.stderr;(D/(stem+'.log')).write_text(s)
  (D/(stem+'.json')).write_text(json.dumps({'command':cmd,'exit_code':r.returncode,'source_sha256':h,'seconds':time.monotonic()-start},indent=2)+'\n')
  print(stem,r.returncode,s,flush=True)
  if r.returncode:break
