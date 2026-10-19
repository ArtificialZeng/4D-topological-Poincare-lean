"""AUTHOR fresh7 for the actual p1 arbitrary-Hausdorff-target cubical contract."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

W=Path(__file__).resolve().parent
ROOT=W.parents[2]
GENROOT=Path('/Users/zeng/Lean4D-worktrees/auto-codex-3')
GEN=GENROOT/'research/git_codex/generic_regular_factorization'
THREE=W.parent/'three_handle_lifting'
GRID=W.parent/'finite_grid_handle_assembly_peer'
MODEL=W.parent/'model_window_self_compression_peer'
MODS=json.loads((W/'source-order.json').read_text())
SOURCES=[W/(m+'.lean') for m in MODS]
EV,OBJ=W/'evidence',W/'evidence/objects'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not EV.exists(), 'Preserve any earlier attempt'
assert read(W/'SOURCE_FREEZE.json')['sources']=={str(p):sha(p) for p in SOURCES}
controls={}
def pin(path,expected=None):
 p=Path(path).resolve(strict=True);h=sha(p)
 assert expected is None or h==expected,('Frozen byte mismatch',str(p),h,expected)
 assert str(p) not in controls or controls[str(p)]==h
 controls[str(p)]=h

def freeze(folder,name):
 p=folder/name;pin(p);f=read(p)
 for k,row in f['files'].items():
  q=Path(k);q=q if q.is_absolute() else folder/q
  pin(q,row['sha256'] if isinstance(row,dict) else row)
 return len(f['files'])

prior_freezes={str(p):freeze(p,n) for p,n in [(THREE,'FINAL_FREEZE.json'),
 (GRID,'FINAL_REVIEW_FREEZE.json'),(MODEL,'FINAL_REVIEW_FREEZE.json')]}
summary_path=GEN/'provenance-summary.json';pin(summary_path);summary=read(summary_path)
assert summary['status']=='AUTHOR_PROVENANCE_LOCK_PASS_PENDING_OPPOSITE_REVIEW'
gate_path=GENROOT/summary['gate']/'verification.json';pin(gate_path,summary['gate_sha256'])
gate=read(gate_path);assert gate['status']=='AUTHOR_KERNEL_PASS_PENDING_PEER'
assert summary['author_only'] and not summary['independent_semantic_review']
for rel,row in summary['raw_inventories'].items():pin(GENROOT/rel,row['sha256'])
for row in summary['sources']:
 pin(GENROOT/row['path'],row['sha256'])
assert gate['sources']==summary['sources']
for rel,h in summary['target_objects'].items():pin(GENROOT/rel,h)
for row in read(W/'template-provenance.json'):pin(row['template'],row['template_sha256'])

main_banks={}
source_banks={}
def bank(path):
 pin(path)
 for module,row in read(path).items():
  obj=row.get('physical_object',row.get('object',row.get('selected_object')))
  h=row.get('sha256_before',row.get('sha256',row.get('object_sha256',row.get('object_sha256_before'))))
  if obj and h:main_banks.setdefault(module,[]).append({'physical_object':str(Path(obj).resolve()),'sha256':h,'manifest':str(path),'prior_role':row.get('role',row.get('object_role',row.get('inherited','prior exact-byte bank; original status retained')))})
  if row.get('source') and row.get('source_sha256'):
   source_banks.setdefault(module,[]).append({'source':row['source'],'source_sha256':row['source_sha256'],'object_sha256':h,'manifest':str(path),'source_role':row.get('source_role','exact prior source record; historical status retained')})

for p in [THREE/'evidence/old-object-lock.json',MODEL/'evidence/old-object-lock.json',
 GRID/'evidence/prerequisite-pairs.json',GEN/'evidence/objects/archive/source-object-pairs.json',
 W.parent/'three_handle_initial_and_stages/evidence/inherited-source-object-pairs.json',
 MODEL/'evidence/direct-dependencies.json']:
 bank(p)
# Actual generic math outputs are read-only author targets; the author audit module is not imported.
for row in summary['sources']:
 module=row['module']
 if module=='CX102GenericFactorizationAudit':continue
 matches=[(rel,h) for rel,h in summary['target_objects'].items() if Path(rel).name==module+'.olean']
 assert len(matches)==1
 rel,h=matches[0];obj=GENROOT/rel
 main_banks[module]=[{'physical_object':str(obj.resolve()),'sha256':h,'manifest':str(summary_path),'prior_role':'GENERIC_FACTORIZATION_AUTHOR37_PENDING_OPPOSITE'}]
 source_banks[module]=[{'source':str(GENROOT/row['path']),'source_sha256':row['sha256'],'object_sha256':h,'manifest':str(summary_path),'source_role':'EXACT_GENERIC_AUTHOR_SOURCE_OBJECT_PENDING_OPPOSITE'}]
# Fresh peer GridProcessing and model self-compression are inherited without rebuilding them.
gv=read(GRID/'evidence/verification.json');ga=read(GRID/'evidence/fresh-artifacts.json')
for src,h in gv['sources'].items():
 module=Path(src).stem
 if module!='GridProcessing':continue
 obj=GRID/'evidence/objects'/(module+'.olean');oh=ga[str(obj)]
 main_banks[module]=[{'physical_object':str(obj.resolve()),'sha256':oh,'manifest':str(GRID/'FINAL_REVIEW_FREEZE.json'),'prior_role':'EXACT_INTERNAL_NONAUTHOR_GRID_PRIMITIVE_WITH_PROVISIONAL_OLD_CHAIN'}]
 source_banks[module]=[{'source':src,'source_sha256':h,'object_sha256':oh,'manifest':str(GRID/'evidence/verification.json'),'source_role':'FROZEN_GRIDPROCESSING_SOURCE'}]
mv=read(MODEL/'evidence/verification.json');module='ModelWindowSelfCompression'
src=next(p for p in mv['source_sha256'] if Path(p).stem==module)
obj=MODEL/'evidence/objects'/(module+'.olean');oh=mv['new_object_sha256'][module]
main_banks.setdefault(module,[]).insert(0,{'physical_object':str(obj.resolve()),'sha256':oh,'manifest':str(MODEL/'FINAL_REVIEW_FREEZE.json'),'prior_role':mv['status']})
source_banks.setdefault(module,[]).insert(0,{'source':src,'source_sha256':mv['source_sha256'][src],'object_sha256':oh,'manifest':str(MODEL/'evidence/verification.json'),'source_role':'FROZEN_PURE_P1_MODEL_COMPRESSION_SOURCE'})

cfg=read(W/'development/environment.json')
paths=[Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W)]
assert all(p.is_dir() and not (p/(m+'.olean')).exists() for p in paths for m in MODS)
EV.mkdir();OBJ.mkdir();assert not list(OBJ.iterdir())
cfg.update(cwd=str(W),LEAN_PATH=':'.join(map(str,[OBJ,*paths])),scope='AUTHOR fresh7 actual p1 lifting into arbitrary T2 target; inherited exact flat identities and pending generic factorization disclosed',own_prefix_initially_empty=True,target_fallback=False,formal_prerequisites_all_accepted=False)
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2)+'\n')
save('environment.json',cfg)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env.update(LEAN_PATH=cfg['LEAN_PATH'],PYTHONDONTWRITEBYTECODE='1')
tool=Path(cfg['tool']).resolve(strict=True)
version=subprocess.check_output([str(tool),'--version'],env=env,text=True,timeout=30).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs=[]
def run(label,path,output=None):
 argv=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 argv+=['--root='+str(W),str(path),'-o',str(output)] if output else ['--stdin']
 start=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if output else path.read_text(),text=True,capture_output=True,timeout=300)
 s=r.stdout+r.stderr;(EV/(label+'.log')).write_text(s)
 runs.append({'label':label,'command':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'input_sha256':sha(path),'log_sha256':sha(EV/(label+'.log')),'object_sha256':sha(output) if output and output.exists() else None})
 save('runs.json',runs);print(label,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-15000:]
 if output:assert not s
 return s

imports=list(dict.fromkeys(m for p in SOURCES for m in re.findall(r'^import (\S+)',p.read_text(),re.M) if m not in MODS))
reader0=EV/'PriorLoader.input';reader0.write_text(''.join('import '+m+'\n' for m in imports)+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
log=run('prior-loader',reader0)
prior=dict(line.split('\t')[1:] for line in log.splitlines() if line.startswith('LOAD\t'))
assert not any(m in prior for m in MODS)
assert all(m in prior for m in imports)
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
for m in ['ThreeHandleGeometry','ThreeHandleGermTransport','ThreeHandleFiniteGridAssembly','TwoHandleGeometry','FiniteGridHandleAssembly','GridStage','OriginalCubicalHandleBinding','FixedFactorizationChartExtension','FixedChartIncomingExtension','FlatCollarGermTransport']:
 assert m not in prior,('Unnecessary old complete or target-specific proof imported',m)
pairs={}
for module,selected in prior.items():
 physical=Path(selected).resolve(strict=True);oh=sha(physical)
 options=[r for r in main_banks.get(module,[]) if r['sha256']==oh]
 assert options,('Unbound old main object',module,str(physical),oh)
 exact=[r for r in options if r['physical_object']==str(physical)];chosen=(exact or options)[0]
 pin(physical,chosen['sha256'])
 source_options=[r for r in source_banks.get(module,[]) if r['object_sha256']==oh]
 assert source_options,('Unbound old source',module,str(physical))
 src=source_options[0];pin(src['source'],src['source_sha256'])
 pairs[module]={'source':src['source'],'source_sha256':src['source_sha256'],'source_provenance':src['manifest'],'source_role':src['source_role'],'selected_object':selected,'physical_object':str(physical),'object_sha256':oh,'object_provenance':chosen['manifest'],'prior_object_role':chosen['prior_role'],'exact_prior_realpath':bool(exact),'prior_physical_object':chosen['physical_object'],'same_source_main_object_bytes':True}
save('inherited-source-object-pairs.json',pairs)
save('direct-import-source-object-pairs.json',{m:pairs[m] for m in imports})
reader=EV/'AllOwned.input'
reader.write_text(''.join('import '+m+'\n' for m in MODS)+'import Lean\n'+'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`GenericIndexOneGermTransport, `GenericIndexOneFiniteCharts,
  `GenericIndexOneFixedChartExtension, `GenericIndexOneIncomingExtension,
  `GenericIndexOneGridStage, `GenericIndexOneGridAssembly, `GenericIndexOneHandle]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected target axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofGenericIndexOneGridAssembly.exists_model_family_extension
#check @LashofGenericIndexOne.exists_original_cubical_handle_extension
#check @LashofGenericIndexOne.cubical_index_one_handle
#check @LashofGenericIndexOne.euclidean_target_recovers_original
#check @LashofGenericIndexOne.identity_input_data
''')
for p in [*SOURCES,W/'SOURCE_FREEZE.json',W/'TARGET.md',W/'PROOF_NOTES.md',W/'template-provenance.json',W/'source-order.json',Path(__file__),tool,reader0,reader,EV/'environment.json']:
 pin(p)
save('hashes-before.json',controls)
for m,p in zip(MODS,SOURCES):run(m,p,OBJ/(m+'.olean'))
audit=run('native-all-owned',reader)
actual,decls={},[]
for line in audit.splitlines():
 if line.startswith('LOAD\t'):
  _,m,path=line.split('\t');assert m not in actual;actual[m]=path
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(prior)|set(MODS)
for m in MODS:
 assert actual[m]==str(OBJ/(m+'.olean')) and any(d['module']==m for d in decls)
for m,p in prior.items():assert actual[m]==p and str(Path(p).resolve())==pairs[m]['physical_object']
assert len({d['name'] for d in decls})==len(decls)
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls)
v={'status':'AUTHOR_FRESH7_ALL_OWNED_PASS_PENDING_PEER','pass':True,'at':datetime.now(timezone.utc).isoformat(),'sources':{str(p):sha(p) for p in SOURCES},'source_order':MODS,'source_lines':{p.stem:len(p.read_text().splitlines()) for p in SOURCES},'objects':{m:{'path':str(OBJ/(m+'.olean')),'sha256':sha(OBJ/(m+'.olean'))} for m in MODS},'tool_version':version,'fresh_whole_sources':7,'source_diagnostics':0,'all_owned':len(decls),'owned_by_module':{m:sum(d['module']==m for d in decls) for m in MODS},'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private_generated_included':True,'std3_only':True,'strict_safety':True,'own_prefix_initially_empty':True,'target_fallback':False,'actual_loader_count':len(actual),'old_source_main_object_pairs':len(pairs),'old_exact_realpath_count':sum(r['exact_prior_realpath'] for r in pairs.values()),'old_same_byte_alias_realpath_count':sum(not r['exact_prior_realpath'] for r in pairs.values()),'locked_source_object_control_files':len(controls),'all_hashes_fixed':True,'prior_frozen_artifact_counts':prior_freezes,'generic_factorization_author37_pending_opposite':True,'generic_commit_supplied_by_root':'33825281c0a1451c7cc07a3e5f12e0c7bc0feda3','generic_historical_gate_base':gate['source_commit_at_start'],'generic_sources_and_objects_match_exact_author_gate':True,'single_flat_contract_identity':True,'original_geometry_and_framing_unchanged':True,'target_generic_TopologicalSpace_and_T2_only':True,'original_g_global_injectivity_assumed':False,'whole_image_target_chart_assumed':False,'model_family_extension_premise_remaining':False,'finite_cover_and_grid_constructed':True,'whole_original_front_and_same_original_germ':True,'all_cube_dimensions_including_zero':True,'euclidean_specialization_exact_original_Prop':True,'old_proofs_rebuilt_or_recensused':False,'all_old_companions_rehashed':False,'formal_prerequisites_all_accepted':False,'root_or_opposite_acceptance_claimed':False,'full_B_S2_Poincare_claimed':False,'Git_operations':False,'runs':runs}
save('verification.json',v);(W/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','all_owned','owned_by_module','private','actual_loader_count','old_same_byte_alias_realpath_count','locked_source_object_control_files']},indent=2),flush=True)
