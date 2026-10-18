"""NONAUTHOR scoped empty-joint-fresh2/native-all-owned verification."""
from pathlib import Path
import datetime as dt
import hashlib
import json
import os
import subprocess
import time

W=Path(__file__).resolve().parent
ROOT=W.parents[2]
AUTHOR=W.parent/'two_handle_model_self_compression'
WINDOW=W.parent/'two_handle_model_window'
SOURCES={'TwoHandleModelWindow':WINDOW/'TwoHandleModelWindow.lean',
         'TwoHandleModelSelfCompression':AUTHOR/'TwoHandleModelSelfCompression.lean'}
PREREQS=[W.parent/'two_handle_geometry_peer',W.parent/'two_handle_initial_patch_peer']
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()

def freezecheck(folder):
    p=folder/'FINAL_FREEZE.json'; d=json.loads(p.read_text())
    rows={str(p):sha(p)}
    for name,row in d['files'].items():
        q=Path(name);q=q if q.is_absolute() else folder/q
        digest=row['sha256'] if isinstance(row,dict) else row
        assert sha(q)==digest,('frozen artifact drift',str(q))
        rows[str(q)]=digest
    return rows

# Exact source bytes and complete frozen author artifacts, not author target objects as inputs.
checked={}
for p in [AUTHOR,WINDOW,*PREREQS]:checked.update(freezecheck(p))
for m,p in SOURCES.items():
    assert sha(p)==json.loads((p.parent/'SOURCE_FREEZE.json').read_text())['sha256'],m
snapshot=json.loads((W/'SOURCE_FREEZE.json').read_text())
for m,row in snapshot['targets'].items():assert sha(row['source'])==row['sha256'],m
OUT=W/'evidence';OUT.mkdir(exist_ok=False)
OBJ=OUT/'objects';OBJ.mkdir()
cfg=json.loads((AUTHOR/'evidence/environment.json').read_text())
paths=[p for p in cfg['LEAN_PATH'].split(':') if not p.startswith(str(AUTHOR)) and not p.startswith(str(WINDOW))]
for prefix in paths:
    for m in SOURCES:assert not (Path(prefix)/(m+'.olean')).exists(),('target fallback',prefix,m)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),
    scope='NONAUTHOR independent empty joint fresh2/native-all44 of actual two-handle window/self-compression. Old peer/native paths exact readonly reuse, not rebuilt.',
    reviewer_authored_targets=False,formal_prerequisites_all_accepted=False)
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=cfg['LEAN_PATH']
TOOL=cfg['tool'];runs=[]
def run(argv,name,body=None):
    start=dt.datetime.now(dt.timezone.utc).isoformat();t=time.monotonic()
    p=subprocess.run(argv,cwd=W,env=env,input=body,text=True,capture_output=True,timeout=240)
    log=OUT/name;log.write_text(p.stdout+p.stderr)
    runs.append(dict(argv=argv,started_utc=start,seconds=time.monotonic()-t,exit_code=p.returncode,log=str(log),log_sha256=sha(log)))
    assert p.returncode==0,(name,p.returncode,(p.stdout+p.stderr)[-3000:])
    return p

def loads(text):return dict(line.split('\t',2)[1:] for line in text.splitlines() if line.startswith('LOAD\t'))
priorcode='''import TwoHandleCollarRegions
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
(OUT/'PriorLoader.lean').write_text(priorcode)
prior=loads(run([TOOL,'--stdin'],'prior-loader.log',priorcode).stdout)
assert not set(SOURCES).intersection(prior)
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
assert not set(['SampleCollarRegions','CompactModelWindow','ModelWindowSelfCompression',
                'NormalizedHandleExtension','FiniteGridHandleAssembly','OriginalCubicalHandleBinding']).intersection(prior)
for m in ['TwoHandleGeometry','TwoHandleCollarDisplacement']:
    assert prior[m]==str(PREREQS[0]/'evidence/objects'/(m+'.olean'))
assert prior['TwoHandleCollarRegions']==str(PREREQS[1]/'evidence/objects/TwoHandleCollarRegions.olean')
bound=json.loads((AUTHOR/'evidence/old-object-lock.json').read_text())
assert set(bound)==set(prior)
oldlock={}
for m,p in prior.items():
    row=bound[m]
    assert p==row['selected_object'] and Path(p).resolve()==Path(row['physical_object']).resolve(),('old selection changed',m)
    digest=sha(p);assert digest==row['sha256_before']==row['sha256_after'],('old byte drift',m)
    oldlock[m]=dict(selected_object=p,physical_object=str(Path(p).resolve()),sha256_before=digest,
                    matches_frozen_author_prior_and_accepted_bank=row['matches_frozen_prior_bank'])
(OUT/'old-object-lock.json').write_text(json.dumps(oldlock,indent=2)+'\n')
direct=json.loads((AUTHOR/'evidence/direct-source-object-provenance.json').read_text())
for m,row in direct.items():
    assert sha(row['source'])==row['source_sha256'],('old direct source drift',m)
    checked[row['source']]=row['source_sha256']
    if m in prior:assert sha(prior[m])==row['object_sha256'],('old direct object drift',m)
(OUT/'direct-source-object-provenance.json').write_text(json.dumps(direct,indent=2)+'\n')
for p in [W/'SOURCE_FREEZE.json',W/'verify.py',W/'SEMANTIC_REVIEW.md',OUT/'environment.json',Path(TOOL)]:checked[str(p)]=sha(p)
(OUT/'hashes-before.json').write_text(json.dumps(checked,indent=2)+'\n')
for m,p in SOURCES.items():
    result=run([TOOL,'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(p.parent),str(p),'-o',str(OBJ/(m+'.olean'))],m+'.log')
    assert result.stdout+result.stderr=='',('new source diagnostic',m)
audit='''import TwoHandleModelWindow
import TwoHandleModelSelfCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`TwoHandleModelWindow, `TwoHandleModelSelfCompression]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check LashofTwoHandleModelWindow.closure_D₂_subset_W₀
#check LashofTwoHandleModelWindow.closure_W₀_subset_collar
#check LashofTwoHandleModelSelfCompression.exists_model_window_self_compression
'''
(OUT/'AllOwned.lean').write_text(audit)
result=run([TOOL,'--stdin'],'all-owned.log',audit)
actual=loads(result.stdout)
rows=[line.split('\t')[1:] for line in result.stdout.splitlines() if line.startswith('DECL\t')]
assert len(rows)==44
assert set(actual)==set(prior)|set(SOURCES)
for m in SOURCES:assert actual[m]==str(OBJ/(m+'.olean')),('target fallback',m)
for m,row in oldlock.items():
    assert actual[m]==row['selected_object'],('old loader drift',m)
    row['sha256_after']=sha(row['physical_object']);assert row['sha256_after']==row['sha256_before'],m
for p,h in checked.items():assert sha(p)==h,('source/control drift',p)
for folder in [AUTHOR,WINDOW,*PREREQS]:freezecheck(folder)
(OUT/'old-object-lock.json').write_text(json.dumps(oldlock,indent=2)+'\n')
(OUT/'actual-loader.json').write_text(json.dumps(actual,indent=2)+'\n')
(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n')
(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in checked},indent=2)+'\n')
(OUT/'runs.json').write_text(json.dumps(runs,indent=2)+'\n')
v=dict(status='NONAUTHOR_INDEPENDENT_FRESH2_ALL44_PASS',pass_=True,
    reviewer_authored_targets=False,mathematical_scope='Actual global physical p2 self-compression of two model windows for arbitrary original D/B; no full p2/B/S2.',
    sources={m:dict(source=str(p),sha256=sha(p),lines=len(p.read_text().splitlines())) for m,p in SOURCES.items()},
    fresh_whole_sources=2,whole_source_zero_diagnostics=True,all_owned_count=len(rows),
    all_owned_by_module={m:sum(row[0]==m for row in rows) for m in SOURCES},
    public_count=sum(row[2]=='false' and row[3]=='false' for row in rows),private_count=sum(row[3]=='true' for row in rows),
    private_generated_included=True,only_standard_three_axioms=True,strict_safety=True,
    tool_version=subprocess.check_output([TOOL,'--version'],text=True).strip(),tool_sha256=sha(TOOL),
    actual_loader_count=len(actual),old_main_objects_exactly_reused=len(prior),old_main_paths_and_hashes_fixed=True,
    tracked_control_and_source_count=len(checked),all_control_and_source_hashes_fixed=True,
    author_target_objects_excluded=True,new_targets_exactly_loaded_from_empty_fresh_prefix=True,
    old_closure_rebuilt=False,old_companions_comprehensively_rehashed=False,
    single_flat_contract_identity=True,full_p2_B_S2_Poincare_claimed=False,
    original_provisional_dependency_status_upgraded=False,git_operations=False,
    finished_utc=dt.datetime.now(dt.timezone.utc).isoformat())
v['pass']=v.pop('pass_')
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','pass','all_owned_count','all_owned_by_module','public_count','private_count','actual_loader_count','tracked_control_and_source_count']},indent=2))
