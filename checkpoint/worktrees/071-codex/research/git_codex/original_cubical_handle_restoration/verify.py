from pathlib import Path
import os,json,hashlib,subprocess,datetime
W=Path(__file__).resolve().parent
ROOT=W.parents[2]
OLD=ROOT/'research/git_codex/parameter_local_germ'
BASE=ROOT/'research/git_codex/model_window_self_compression/evidence'
MOD='OriginalCubicalHandleRestoration'
OUT=W/'evidence';OUT.mkdir(exist_ok=False)
OBJ=OUT/'objects';OBJ.mkdir()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
cfg=json.loads((OLD/'development/local/final/environment.json').read_text())
# Exclude this module's development prefix; no old copy of this module exists.
cfg['cwd']=str(W);cfg['LEAN_PATH']=str(OBJ)+':'+cfg['LEAN_PATH']
cfg['scope']='AUTHOR fresh1/all-owned: conditional original-U restoration only. Read-only flat compatibility3 author objects reused with prior exact identity; model-family extension remains an explicit mathematical input, not proved.'
cfg['formal_prerequisites_all_accepted']=False
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
ENV=os.environ.copy();ENV['LEAN_PATH']=cfg['LEAN_PATH'];ENV.pop('LEAN_SYSROOT',None)
TOOL=cfg['tool'];SOURCE=W/(MOD+'.lean')
assert all(q not in SOURCE.read_text() for q in ['sorry','admit','axiom '])
assert str(W/'development/objects') not in ENV['LEAN_PATH']

def run(cmd,log,body=None):
 started=datetime.datetime.now(datetime.timezone.utc).isoformat()
 p=subprocess.run(cmd,cwd=W,env=ENV,text=True,input=body,capture_output=True,timeout=240)
 (OUT/log).write_text(p.stdout+p.stderr)
 if p.returncode:raise RuntimeError(f'{log}: exit {p.returncode}: {(p.stdout+p.stderr)[-2000:]}')
 return p,{'argv':cmd,'started_utc':started,'exit_code':p.returncode,'log':str(OUT/log)}

priorcode='''import FlatCollarGermTransport
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
p,_=run([TOOL,'--stdin'],'prior-loader.log',priorcode)
prior=dict(l.split('\t',2)[1:] for l in p.stdout.splitlines() if l.startswith('LOAD\t'))
assert MOD not in prior
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
assert not any(m in prior for m in ['SampleCollarRegions','NormalizedHandleExtension','TwoStageHandleExtension','ParameterLocalGermExtension','FixedFactorizationChartExtension'])
oldlock=json.loads((BASE/'old-object-lock.json').read_text())
priorhash={}
for m,p in prior.items():
 assert m in oldlock,('old manifest missing',m)
 assert Path(p).resolve()==Path(oldlock[m]['physical_object']).resolve(),(m,p,oldlock[m])
 h=sha(p);assert h==oldlock[m]['sha256'],(m,h)
 priorhash[m]={'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256':h,'prior_exact_manifest':str(BASE/'old-object-lock.json')}
(OUT/'reused-prerequisite-objects.json').write_text(json.dumps(priorhash,indent=2)+'\n')
direct=json.loads((BASE/'direct-dependencies.json').read_text())
direct_sources={}
for m in ['FlatSourceOpenTransport','FlatCollarGermCompression','FlatCollarGermTransport']:
 row=direct[m];s=Path(row['source']);assert sha(s)==row['source_sha256']
 assert sha(prior[m])==row['object_sha256']
 direct_sources[m]=dict(row,scope='Old import-only compatibility source/body author fresh5 checked, peer acceptance not asserted; reused, not rebuilt.')
contract=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean')
direct_sources['LashofHandleContract']={'source':str(contract),'source_sha256':sha(contract),'selected_object':prior['LashofHandleContract'],'object_sha256':sha(prior['LashofHandleContract']),'scope':'One original flat Contract identity; definition unchanged; no canonical qualified duplicate loaded.'}
(OUT/'direct-source-provenance.json').write_text(json.dumps(direct_sources,indent=2)+'\n')
tracked={str(SOURCE):sha(SOURCE),str(W/'TARGET.md'):sha(W/'TARGET.md'),str(W/'verify.py'):sha(W/'verify.py'),str(OUT/'environment.json'):sha(OUT/'environment.json'),str(OLD/'compat/IMPORT_ONLY_MANIFEST.json'):sha(OLD/'compat/IMPORT_ONLY_MANIFEST.json'),str(OLD/'development/local/final/verification.json'):sha(OLD/'development/local/final/verification.json'),str(BASE/'old-object-lock.json'):sha(BASE/'old-object-lock.json')}
for row in direct_sources.values():tracked[row['source']]=sha(row['source'])
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
cmd=[TOOL,'--root='+str(W),str(SOURCE),'-o',str(OBJ/(MOD+'.olean'))]
p,compiled=run(cmd,MOD+'.log')
assert p.stdout+p.stderr=='','new source diagnostics'
audit='''import OriginalCubicalHandleRestoration
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `OriginalCubicalHandleRestoration then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check LashofOriginalCubicalHandleRestoration.cubicalIndexOneHandle_of_modelFamilyExtension
'''
(OUT/'AllOwned.lean').write_text(audit)
p,audited=run([TOOL,'--stdin'],'all-owned.log',audit)
loader=dict(l.split('\t',2)[1:] for l in p.stdout.splitlines() if l.startswith('LOAD\t'))
rows=[l.split('\t')[1:] for l in p.stdout.splitlines() if l.startswith('DECL\t')]
assert rows
assert loader[MOD]==str(OBJ/(MOD+'.olean'))
assert set(loader)==set(prior)|{MOD}
for m,p in prior.items():assert loader[m]==p,(m,loader[m],p)
for m,row in priorhash.items():assert sha(row['physical_object'])==row['sha256'],m
for p,h in tracked.items():assert sha(p)==h,p
(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
(OUT/'actual-loader.json').write_text(json.dumps(loader,indent=2)+'\n')
(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n')
v={'status':'AUTHOR_FRESH1_ALL_OWNED_PASS_CONDITIONAL_MODEL_INPUT_PENDING','pass':True,'mathematical_scope':'hmodel -> unchanged original CubicalIndexOneHandleInput; hmodel not proved, no full CX101 claim','tool_version':subprocess.check_output([TOOL,'--version'],text=True).strip(),'source':str(SOURCE),'source_sha256':sha(SOURCE),'fresh_whole_sources':1,'whole_source_diagnostics':'','compile':compiled,'all_owned_audit':audited,'all_owned_count':len(rows),'public_count':sum(x[1]=='false' and x[2]=='false' for x in rows),'only_standard_three_axioms':True,'strict_safety':True,'all_owned_private_generated_included':True,'actual_loader_count':len(loader),'reused_old_objects_count':len(prior),'old_selected_main_objects_exactly_match_prior_manifest':True,'old_closure_rebuilt':False,'old_companions_comprehensively_rehashed':False,'old_compat3_peer_acceptance_claimed':False,'sample_and_model_objects_loaded':False,'new_target_loader_exact_fresh':True,'target_object_sha256':sha(OBJ/(MOD+'.olean')),'tracked_small_controls_count':len(tracked),'all_old_main_and_tracked_hashes_unchanged':True,'git_operations':False,'full_CX101_proved':False,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','source_sha256','fresh_whole_sources','all_owned_count','public_count','actual_loader_count','reused_old_objects_count']},indent=2))
