"""Exact original277 reference recompilation. Writes only this new scope."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib,json,os,subprocess,time,sys,traceback
W=Path(__file__).resolve().parent; E=W/'evidence'; O=E/'objects'; R=W.parent
INPUT=W/'INPUT_UNRESOLVED277.json'; BANK=R/'puncture_centered_tube_peer/evidence/inherited-source-object-pairs.json'
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');TOOL=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
def save(n,v): (E/n).write_text(json.dumps(v,indent=2)+'\n')
assert not E.exists(),'Preserve prior actual attempts; no overwrite'
E.mkdir();O.mkdir();(E/'logs').mkdir()
controls={};aliases={};runs=[]
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or h==v,(str(p),h,v);assert str(p) not in controls or controls[str(p)]==v;controls[str(p)]=v;return p
try:
 d=read(INPUT);targets=d['rows'];bank=read(BANK);src_edges=read(W/'source-direct-imports.json')
 assert len(targets)==277 and read(W/'source-native-header-comparison.json')['exact_equal']
 assert set(targets)<=set(bank)
 for p in [INPUT,BANK,W/'HeaderScan.lean',W/'header-scan.log',W/'source-direct-imports.json',W/'source-native-header-comparison.json',Path(__file__),TOOL,R/'puncture_centered_tube_peer/FINAL_REVIEW_FREEZE.json',R/'puncture_centered_tube_peer/UNRESOLVED277.json']:pin(p)
 for m,r in bank.items():
  pin(r['source'],r['source_sha256']);obj=pin(r['physical_object'],r['object_sha256'])
  if m in targets:
   assert targets[m]['source_sha256']==r['source_sha256'] and targets[m]['object_sha256']==r['object_sha256'];continue
  dest=O.joinpath(*m.split('.')).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
  for f in r['family']:
   p=pin(f['physical'],f['sha256']);q=dest.parent/p.name;assert not q.exists() and not q.is_symlink();q.symlink_to(p);aliases[str(q)]=str(p)
  assert dest.is_symlink()
 for m in targets:
  p=O.joinpath(*m.split('.')).with_suffix('.olean');assert not p.exists() and not p.is_symlink();p.parent.mkdir(parents=True,exist_ok=True)
 deps={m:set(src_edges[m])&set(targets)for m in targets}
 pending=set(targets);topo=[]
 while pending:
  ready=sorted(m for m in pending if deps[m]<=set(topo));assert ready,'cycle'
  topo.extend(ready);pending.difference_update(ready)
 save('source-order.json',topo);save('source-direct-imports.json',src_edges);save('namespace-aliases.json',aliases)
 save('inherited-source-object-pairs.json',{m:dict(r,selected_object=str(O.joinpath(*m.split('.')).with_suffix('.olean')))for m,r in bank.items()if m not in targets})
 env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env['LEAN_PATH']=str(O);env['PYTHONDONTWRITEBYTECODE']='1'
 cfg={'tool':str(TOOL),'tool_sha256':sha(TOOL),'tool_version':subprocess.check_output([str(TOOL),'--version'],text=True).strip(),'LEAN_PATH':str(O),'fresh_targets':topo,'fresh_sources':277,'initial_target_slots_empty':True,'maximum_parallel_Lean':2,'reference_sources_modified':False,'old_full_ledger_size':len(bank),'old_alias_modules':len(bank)-277,'old_aliases_not_all_necessarily_loaded':True,'inherited_old_source_compile_receipt_not_upgraded':True,'third_party_credit':'Original Mathlib and DifferentialGeometry authors; this batch is a verbatim reference build, not new mathematics.'}
 save('environment.json',cfg)
 for p in [E/'source-order.json',E/'source-direct-imports.json',E/'namespace-aliases.json',E/'inherited-source-object-pairs.json',E/'environment.json']:pin(p)
 save('hashes-before.json',controls)
 print('PREPARED',len(targets),'targets',len(aliases),'old family aliases',len(controls),'locks',flush=True)
 def compile_one(m):
  r=targets[m];src=Path(r['source']);relative=Path(*m.split('.')).with_suffix('.lean');root=src
  for _ in relative.parts: root=root.parent
  assert root/relative==src
  out=O/relative.with_suffix('.olean');cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(root),str(src),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]
  log=E/'logs'/(m+'.log');start=time.monotonic()
  with log.open('wb') as f:
   try: p=subprocess.run(cmd,cwd=W,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600);code=p.returncode
   except subprocess.TimeoutExpired:code=124
  return {'module':m,'source':str(src),'source_sha256':sha(src),'root':str(root),'command':cmd,'exit_code':code,'seconds':round(time.monotonic()-start,3),'log':str(log),'log_sha256':sha(log),'diagnostic_bytes':log.stat().st_size,'object':str(out),'object_sha256':sha(out)if out.exists()else None}
 done=set();pending=set(topo);futures={};failed=[]
 with ThreadPoolExecutor(max_workers=2)as pool:
  while pending or futures:
   if not failed:
    ready=sorted((m for m in pending if deps[m]<=done),key=topo.index)
    for m in ready[:2-len(futures)]:
     pending.remove(m);futures[pool.submit(compile_one,m)]=m
   if not futures:break
   finished,_=wait(futures,return_when=FIRST_COMPLETED)
   for f in finished:
    m=futures.pop(f);row=f.result();runs.append(row)
    if row['exit_code']==0:done.add(m)
    else:failed.append(m)
    save('runs.json',runs);print('FRESH',len(done),'/',277,m,'exit',row['exit_code'],'sec',row['seconds'],'diag',row['diagnostic_bytes'],flush=True)
  assert not failed,('SOURCE_COMPILE_FAILED',failed)
 assert len(done)==277
 fresh={}
 for m in topo:
  src=targets[m]['source'];obj=O.joinpath(*m.split('.')).with_suffix('.olean');family={str(p):sha(p)for p in sorted(obj.parent.glob(obj.stem+'.*'))if p.is_file()and not p.is_symlink()}
  assert str(obj)in family
  fresh[m]={'source':src,'source_sha256':sha(src),'physical_object':str(obj),'object_sha256':sha(obj),'family':family,'compile_run':next(x for x in runs if x['module']==m)}
 save('fresh-source-object-pairs.json',fresh)
 for p,h in controls.items():assert sha(p)==h,('READ_ONLY_INPUT_DRIFT',p)
 for p,t in aliases.items():assert Path(p).is_symlink()and str(Path(p).resolve())==t
 save('hashes-after-build.json',{p:sha(p)for p in controls})
 save('build-verification.json',{'pass':True,'fresh_original_sources':277,'warnings_or_other_diagnostics':[r for r in runs if r['diagnostic_bytes']],'compiled_modules':topo,'controlled_hashes':len(controls),'all_readonly_inputs_unchanged':True,'native_all_owned_audit_pending':True})
 print('BUILD_PASS',277,flush=True)
except BaseException as ex:
 save('failure.json',{'pass':False,'exception':repr(ex),'traceback':traceback.format_exc(),'runs_completed':len(runs)})
 print(traceback.format_exc(),flush=True);sys.exit(1)
