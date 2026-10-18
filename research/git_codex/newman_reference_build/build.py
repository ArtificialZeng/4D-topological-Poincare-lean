"""Verbatim pinned reference build; no shared source/cache writes or downloads."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time,re,sys
W=Path(__file__).resolve().parent;R=W.parents[2]
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');TOOL=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
B=R/'research/git_codex/contractible_enclosing_core/evidence02';E=W/'build-01';E.mkdir(exist_ok=False);O=E/'objects';O.mkdir();S=E/'sources';S.mkdir();LOG=E/'logs';LOG.mkdir()
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,x:(E/n).write_text(json.dumps(x,indent=2)+'\n')
x=read(W/'direct-import-dag.json');nodes=x['nodes'];assert not x['unresolved'];order=x['order']
bank=read(B/'inherited-source-object-pairs.json');fresh_prior=read(B/'fresh-source-object-pairs.json');known={**bank,**fresh_prior}
# A native main with no frozen source/main provenance is freshly rebuilt too.
fresh=[m for m in order if m not in known];assert len(fresh)==108,(len(fresh),fresh)
assert sum(m.startswith('DifferentialGeometry.') for m in fresh)==102
assert sum(m.startswith('Mathlib.') for m in fresh)==6
controls={};aliases={};oldpairs={};sources={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or v==h,('input drift',p,h,v);controls[str(p)]=v;return p
for f in ['verification.json','source-order.json','fresh-source-object-pairs.json','inherited-source-object-pairs.json','hashes-before.json','hashes-after.json','native-companion-bindings.json']:
 pin(B/f)
assert read(B/'hashes-before.json')==read(B/'hashes-after.json')
ch=read(B/'hashes-before.json')
# Merge only exact provenance-bound family files into ONE namespace overlay.
for m,row in known.items():
 if m=='ContractibleEnclosingCore':continue
 rel=Path(*m.split('.'));source=Path(row['source']);sourceh=row['source_sha256'];main=Path(row['physical_object']);h=row.get('object_sha256',row.get('sha256_before'))
 pin(source,sourceh);pin(main,h);oldpairs[m]={'source':str(source),'source_sha256':sourceh,'physical_object':str(main),'object_sha256':h,'inherited':'contractible_enclosing_core/evidence02; exact formal source/main reuse, not a new independent acceptance'}
 for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  cp=main.with_suffix(suffix)
  if cp.is_file():
   expected=h if suffix=='.olean' else ch.get(str(cp.resolve()))
   if expected is None:expected=sha(cp) # previous fresh-family outputs: snapshot, do not claim older bank.
   pin(cp,expected);a=O/rel.with_suffix(suffix);a.parent.mkdir(parents=True,exist_ok=True);assert not a.exists();a.symlink_to(cp.resolve());aliases[str(a)]=str(cp.resolve())
for m in fresh:
 p=Path(nodes[m]['source']);assert sha(p)==nodes[m]['source_sha256'];q=S/Path(*m.split('.')).with_suffix('.lean');q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(p.read_bytes());assert sha(q)==sha(p);sources[m]={'original':str(p),'copy':str(q),'sha256':sha(p),'verbatim':True};pin(p);pin(q);assert not (O/Path(*m.split('.')).with_suffix('.olean')).exists()
for p in [TOOL,Path(__file__),W/'direct-import-dag.json',W/'inspect_dag.py']:pin(p)
save('source-order.json',fresh);save('source-freeze.json',sources);save('inherited-source-object-pairs.json',oldpairs);save('namespace-aliases.json',aliases);save('hashes-before.json',controls)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env.update(LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
version=subprocess.check_output([str(TOOL),'--version'],env=env,text=True).strip();assert 'version 4.35.0,' in version
save('environment.json',{'tool':str(TOOL),'tool_sha256':sha(TOOL),'version':version,'LEAN_PATH':str(O),'fresh_references':len(fresh),'no_shared_cache_mutation':True,'inherited_core_reference_gate':'author formal75; precise source/main snapshot only, not a new independent review','inherited_old_count':len(oldpairs),'no_downloads':True,'maximum_new_regular_bytes':1024**3})
runs=[]
def size():return sum(p.stat().st_size for p in W.rglob('*') if not p.is_symlink() and p.is_file())
for i,m in enumerate(fresh):
 assert size()<1024**3,'1GiB private artifact budget exhausted'
 q=Path(sources[m]['copy']);out=O/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(S),str(q),'-o',str(out)]
 print('START',i+1,len(fresh),m,flush=True);start=time.monotonic()
 try:
  z=subprocess.run(cmd,cwd=W,env=env,capture_output=True,text=True,timeout=300);text=z.stdout+z.stderr;code=z.returncode
 except subprocess.TimeoutExpired as ex:
  text='TIMEOUT 300s\n'+str(ex.stdout or '')+str(ex.stderr or '');code=124
 lp=LOG/(str(i+1).zfill(3)+'-'+m+'.txt');lp.write_text(text);row={'module':m,'command':cmd,'exit_code':code,'seconds':round(time.monotonic()-start,3),'log':str(lp),'log_sha256':sha(lp),'diagnostic_bytes':len(text.encode()),'original_source':sources[m]['original'],'source_sha256':sha(q),'object_sha256':sha(out) if out.is_file() else None};runs.append(row);save('runs.json',runs)
 print('DONE',i+1,code,row['seconds'],row['diagnostic_bytes'],m,flush=True)
 if code or re.search(r'error:|sorryAx|declaration uses .sorry.',text):
  save('result.json',{'status':'REFERENCE_SOURCE_BUILD_BLOCKED','first_blocker':row,'new_regular_bytes':size(),'built':sum(z['exit_code']==0 for z in runs),'planned':len(fresh),'no_source_patch_applied':True});print(text[-10000:],flush=True);sys.exit(1)
 assert sha(q)==sources[m]['sha256'] and sha(sources[m]['original'])==sources[m]['sha256']
 assert size()<1024**3,'1GiB private artifact budget exhausted'
save('result.json',{'status':'VERBATIM_REFERENCE_BUILD_PASS_PENDING_NATIVE_AUDIT','built':len(runs),'planned':len(fresh),'new_regular_bytes':size(),'finished_utc':datetime.now(timezone.utc).isoformat()});print('ALL WHOLE SOURCES PASS',len(runs),size(),flush=True)
