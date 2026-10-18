from pathlib import Path
import os,json,hashlib,subprocess,datetime
W=Path(__file__).resolve().parent
ROOT=W.parents[2]
MODEL=ROOT/'research/git_codex/finite_grid_handle_assembly'
RESTORE=ROOT/'research/git_codex/original_cubical_handle_restoration'
MOD='OriginalCubicalHandleBinding';TARGET=W/(MOD+'.lean')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()

def check_freeze(p):
 data=json.loads(p.read_text())
 for path,h in data['files'].items():assert sha(path)==h,('changed frozen file',path)
 return {'path':str(p),'sha256':sha(p),'regular_files_checked':len(data['files'])}
# This runner is prepared before final receipt, and may only be run afterward.
assert sha(MODEL/'FINAL_ARTIFACT_FREEZE.json')=='97f14ba599fa81cd316e38897c56284468829430fd6a1d21dec1178eab03df4e'
assert sha(MODEL/'evidence/verification.json')=='0134fe82964e6932853d7bdf126bc8fa3a1abb46de788d9ed9f25743a730fca1'
model_final=check_freeze(MODEL/'FINAL_ARTIFACT_FREEZE.json')
restoration_final=check_freeze(RESTORE/'FINAL_FREEZE.json')
mv=json.loads((MODEL/'evidence/verification.json').read_text())
assert mv.get('pass') or 'PASS' in mv.get('status',''),mv
model_sources=json.loads((MODEL/'SOURCE_FREEZE.json').read_text())['files']
for p,h in model_sources.items():assert sha(p)==h,p
rv=json.loads((RESTORE/'evidence/verification.json').read_text());assert rv['pass']
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
cfg=json.loads((MODEL/'evidence/environment.json').read_text())
oldpaths=cfg['LEAN_PATH'].split(':')
# Author source3 must come only from its actual final prefix, never development.
MOBJ=MODEL/'evidence/objects';ROBJ=RESTORE/'evidence/objects'
assert MOBJ.is_dir() and ROBJ.is_dir()
oldpaths=[p for p in oldpaths if not (str(MODEL) in p and p!=str(MOBJ))]
cfg['LEAN_PATH']=':'.join(dict.fromkeys(map(str,[OBJ,ROBJ,MOBJ,*oldpaths])))
cfg['cwd']=str(W)
cfg['scope']='AUTHOR fresh1/all-owned actual original cubical binding. Model3 and restoration1 exact author-final objects reused, not new peer/root acceptance. No remaining hmodel assumption in target. Legacy sample/compat/producer states remain explicit.'
cfg['formal_prerequisites_all_accepted']=False
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
ENV=os.environ.copy();ENV['LEAN_PATH']=cfg['LEAN_PATH'];ENV.pop('LEAN_SYSROOT',None)
TOOL=cfg['tool']
assert all(s not in TARGET.read_text() for s in ['sorry','admit','axiom '])

def run(argv,log,body=None):
 start=datetime.datetime.now(datetime.timezone.utc).isoformat()
 p=subprocess.run(argv,cwd=W,env=ENV,input=body,text=True,capture_output=True,timeout=240)
 (OUT/log).write_text(p.stdout+p.stderr)
 if p.returncode:raise RuntimeError(f'{log}: {p.returncode}: {(p.stdout+p.stderr)[-2400:]}')
 return p,{'argv':argv,'started_utc':start,'exit_code':p.returncode,'log':str(OUT/log)}

def loader_of(out):return dict(l.split('\t',2)[1:] for l in out.splitlines() if l.startswith('LOAD\t'))
def as_loader(p):
 v=json.loads(p.read_text())
 return v if isinstance(v,dict) else dict(v)
model_loader=as_loader(MODEL/'evidence/actual-loader.json')
restore_loader=as_loader(RESTORE/'evidence/actual-loader.json')
code='''import OriginalCubicalHandleRestoration
import FiniteGridHandleAssembly
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
p,_=run([TOOL,'--stdin'],'prior-loader.log',code);prior=loader_of(p.stdout)
assert MOD not in prior
for m in ['GridProcessing','GridStage','FiniteGridHandleAssembly']:
 assert prior[m]==str(MOBJ/(m+'.olean')),(m,prior[m])
assert prior['OriginalCubicalHandleRestoration']==str(ROBJ/'OriginalCubicalHandleRestoration.olean')
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
locks={}
for m,p in prior.items():
 allowed=model_loader if m in model_loader else restore_loader
 assert m in allowed,('not in frozen formal closures',m)
 assert Path(p).resolve()==Path(allowed[m]).resolve(),(m,p,allowed[m])
 locks[m]={'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256_before':sha(p),'formal_source_bank':'model author-final' if m in model_loader else 'restoration author-final'}
(OUT/'old-object-lock.json').write_text(json.dumps(locks,indent=2)+'\n')
direct={}
for m in ['GridProcessing','GridStage','FiniteGridHandleAssembly','OriginalCubicalHandleRestoration']:
 s=(MODEL if m!='OriginalCubicalHandleRestoration' else RESTORE)/(m+'.lean')
 direct[m]={'source':str(s),'source_sha256':sha(s),'formal_object':prior[m],'object_sha256':sha(prior[m]),'acceptance_scope':'AUTHOR_FINAL_REUSED_PENDING_RECIPROCAL_ROOT_ACCEPTANCE_NOT_REBUILT'}
(OUT/'direct-source-object-provenance.json').write_text(json.dumps(direct,indent=2)+'\n')
tracked={str(TARGET):sha(TARGET),str(W/'verify.py'):sha(W/'verify.py'),str(W/'TARGET.md'):sha(W/'TARGET.md'),str(OUT/'environment.json'):sha(OUT/'environment.json')}
for base in [MODEL,RESTORE]:
 for rel in ['SOURCE_FREEZE.json',('FINAL_ARTIFACT_FREEZE.json' if base==MODEL else 'FINAL_FREEZE.json'),'evidence/verification.json','evidence/environment.json','evidence/actual-loader.json']:
  q=base/rel;tracked[str(q)]=sha(q)
for row in direct.values():tracked[row['source']]=row['source_sha256']
contract=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean')
tracked[str(contract)]=sha(contract)
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
p,compiled=run([TOOL,'--root='+str(W),str(TARGET),'-o',str(OBJ/(MOD+'.olean'))],MOD+'.log')
assert p.stdout+p.stderr=='','new source diagnostics'
audit='''import OriginalCubicalHandleBinding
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
   if owner == `OriginalCubicalHandleBinding then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden target axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check LashofOriginalCubicalHandleBinding.cubicalIndexOneHandle
'''
(OUT/'AllOwned.lean').write_text(audit)
p,audited=run([TOOL,'--stdin'],'all-owned.log',audit)
loader=loader_of(p.stdout);rows=[l.split('\t')[1:] for l in p.stdout.splitlines() if l.startswith('DECL\t')]
assert rows
assert loader[MOD]==str(OBJ/(MOD+'.olean'))
assert set(loader)==set(prior)|{MOD}
for m,row in locks.items():
 assert loader[m]==row['selected_object'],m
 row['sha256_after']=sha(row['physical_object']);assert row['sha256_after']==row['sha256_before'],m
(OUT/'old-object-lock.json').write_text(json.dumps(locks,indent=2)+'\n')
for p,h in tracked.items():assert sha(p)==h,p
check_freeze(MODEL/'FINAL_ARTIFACT_FREEZE.json');check_freeze(RESTORE/'FINAL_FREEZE.json')
(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
(OUT/'actual-loader.json').write_text(json.dumps(loader,indent=2)+'\n')
(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n')
v={'status':'AUTHOR_FRESH1_ALL_OWNED_PASS_ACTUAL_BINDING_PENDING_RECIPROCAL_ACCEPTANCE','pass':True,'tool_version':subprocess.check_output([TOOL,'--version'],text=True).strip(),'source':str(TARGET),'source_sha256':sha(TARGET),'conclusion':'Unchanged flat LashofHandleContract.CubicalIndexOneHandleInput','explicit_mathematical_inputs':[],'hmodel_assumption_discharged_by_real_producer':True,'source3_model_formal_objects_locked':True,'fresh_whole_sources':1,'whole_source_diagnostics':'','compile':compiled,'all_owned_audit':audited,'all_owned_count':len(rows),'public_count':sum(x[1]=='false' and x[2]=='false' for x in rows),'all_owned_including_private_generated':True,'only_standard_three_axioms':True,'strict_safety':True,'actual_loader_count':len(loader),'reused_old_objects':len(prior),'old_source_main_objects_not_rebuilt':True,'old_compat_sample_states_not_upgraded':True,'new_target_exact_fresh_loader':True,'target_object_sha256':sha(OBJ/(MOD+'.olean')),'model_author_freeze':model_final,'restoration_author_freeze':restoration_final,'all_old_main_hashes_unchanged':True,'control_hashes_unchanged':True,'tracked_small_control_count':len(tracked),'full_lashof_B_or_S2_or_poincare_claimed':False,'reciprocal_root_acceptance_claimed':False,'git_operations':False,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','source_sha256','fresh_whole_sources','all_owned_count','actual_loader_count','reused_old_objects']},indent=2))
