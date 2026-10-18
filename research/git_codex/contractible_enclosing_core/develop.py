from pathlib import Path
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
D=Path('/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-001-engulfing-build')
R=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
L=R.parent.parent/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
# Native official tool is outside stable435.
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
E=W/'development';E.mkdir(exist_ok=False);O=E/'objects';O.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();save=lambda n,x:(E/n).write_text(json.dumps(x,indent=2)+'\n')
pins={};links={}
for p in sorted((D/'merged').rglob('*')):
 if not p.is_file():continue
 q=O/p.relative_to(D/'merged');q.parent.mkdir(parents=True,exist_ok=True);real=p.resolve(strict=True)
 q.symlink_to(real);links[str(q)]=str(real)
 if str(real) not in pins:pins[str(real)]=sha(real)
save('deepseek-overlay-physical-hashes-before.json',pins);save('namespace-aliases.json',links)
mods=['DifferentialGeometry.Topology.Manifold.GeneralPosition.HigherPushOff','DifferentialGeometry.Topology.Homology.Punctures.PuncturedFilling','DifferentialGeometry.Topology.Manifold.GeneralPosition.OpenChartComplement','DifferentialGeometry.Topology.Manifold.GeneralPosition.PuncturedCellConnectivity']
sources={m:R/Path(*m.split('.')).with_suffix('.lean') for m in mods};sources['ContractibleEnclosingCore']=W/'ContractibleEnclosingCore.lean'
save('sources-before.json',{str(p):sha(p) for p in sources.values()})
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','LANG','LC_ALL'}};env['LEAN_PATH']=str(O)
save('environment.json',{'tool':str(L),'LEAN_PATH':str(O),'scope':'DEVELOPMENT ONLY frozen DeepSeek overlay has no preexisting complete source/main lock; this snapshots it without acceptance'})
runs=[]
for m,p in sources.items():
 out=O/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True);assert not out.exists()
 argv=[str(L),'--root='+str(W if m=='ContractibleEnclosingCore' else R),'-DautoImplicit=false','-DmaxHeartbeats=8000000',str(p),'-o',str(out)]
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,text=True,capture_output=True,timeout=300);log=E/(m+'.log');log.write_text(r.stdout+r.stderr)
 runs.append({'module':m,'argv':argv,'exit':r.returncode,'seconds':time.monotonic()-t,'source_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out.exists() else None});save('runs.json',runs)
 print(m,r.returncode,(r.stdout+r.stderr)[-4000:],flush=True)
 if r.returncode:break
save('deepseek-overlay-physical-hashes-after.json',{p:sha(Path(p)) for p in pins})
assert all(sha(Path(p))==h for p,h in pins.items())
