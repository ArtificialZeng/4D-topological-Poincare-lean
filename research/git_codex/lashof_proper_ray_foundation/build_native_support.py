from pathlib import Path
import hashlib,json,os,subprocess,time
W=Path(__file__).resolve().parent; D=W/'development';D.mkdir(exist_ok=True)
O=D/'native-objects';O.mkdir(exist_ok=True)
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
B=L/'stable435/formal/.lake/packages/mathlib'
T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
# Lean resolves a dotted namespace from its first directory. Preserve the actual
# inherited cache through read-only symlinks, opening only three fresh output paths.
roots=[Path('Topology/Category/TopCat/Limits/Konig'),Path('CategoryTheory/CofilteredSystem'),Path('Combinatorics/SimpleGraph/Ends/Defs')]
def overlay(src,dst,rel=Path()):
 dst.mkdir(parents=True,exist_ok=True)
 for q in src.iterdir():
  r=rel/q.name;to=dst/q.name
  if q.is_dir() and any(str(x).startswith(str(r)+'/') for x in roots):overlay(q,to,r)
  elif not to.exists() and not to.is_symlink():to.symlink_to(q,target_is_directory=q.is_dir())
overlay(B/'.lake/build/lib/lean/Mathlib',O/'Mathlib')
paths=[O,T.parent.parent/'lib/lean',*sorted((L/'stable435/formal/.lake/packages').glob('*/.lake/build/lib/lean'))]
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=':'.join(map(str,paths));env['PYTHONDONTWRITEBYTECODE']='1'
for m in ['Mathlib.Topology.Category.TopCat.Limits.Konig','Mathlib.CategoryTheory.CofilteredSystem','Mathlib.Combinatorics.SimpleGraph.Ends.Defs']:
 p=(B/Path(*m.split('.'))).with_suffix('.lean');o=(O/Path(*m.split('.'))).with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
 n=len(list(D.glob(m+'-*.json')))+1;stem=f'{m}-{n:03d}'
 cmd=[str(T),'-DautoImplicit=false','--root='+str(B),str(p),'-o',str(o)]
 t=time.monotonic();r=subprocess.run(cmd,cwd=B,env=env,text=True,capture_output=True,timeout=300)
 (D/(stem+'.log')).write_text(r.stdout+r.stderr)
 (D/(stem+'.json')).write_text(json.dumps({'command':cmd,'exit_code':r.returncode,'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'seconds':time.monotonic()-t},indent=2)+'\n')
 print(m,r.returncode,r.stdout,r.stderr,flush=True)
 if r.returncode:break
