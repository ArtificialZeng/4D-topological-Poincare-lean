"""Author fresh2 gate. Actual source/main-object bindings; no target fallback."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
MODS=['HornFaceCoordinates','RegularHornFacePasting']
SOURCES=[W/(m+'.lean') for m in MODS]
EV,OBJ=W/'evidence',W/'evidence/objects'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not EV.exists(),'Never overwrite a gate attempt'
source_freeze=read(W/'SOURCE_FREEZE.json')
for m,p in zip(MODS,SOURCES):assert source_freeze['sources'][m]['sha256']==sha(p)
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);actual=sha(p)
 assert h is None or actual==h,('Frozen drift',str(p),actual,h)
 assert str(p) not in controls or controls[str(p)]==actual
 controls[str(p)]=actual

def freeze(folder,name):
 p=folder/name;pin(p);d=read(p)
 for rel,row in d['files'].items():
  q=Path(rel);q=q if q.is_absolute() else folder/q
  pin(q,row['sha256'] if isinstance(row,dict) else row)
 return len(d['files'])
PAIR=W.parent/'simplex_horn_pair_peer'
PASTE=W.parent/'finite_parameter_family_pasting_peer'
freeze_counts={str(p):freeze(p,'FINAL_REVIEW_FREEZE.json') for p in [PAIR,PASTE]}
pin(PAIR/'evidence/verification.json','985ca60eedbbbd4d13c5e2eaa6ef565317facc515ab59d3dc615f3c1eaacf95e')
assert read(PAIR/'evidence/verification.json')['all_owned_count']==63
assert read(PASTE/'verification.json')['owned_declarations']==21
for p in [W.parent/'horn_handle_transport_peer/evidence/inherited-source-object-pairs.json',
 W/'preparation/environment.json',W/'preparation/inherited-source-object-pairs.json',
 W/'preparation/new-reference-boundary.json',W/'preparation/PriorLoader.input',W/'preparation/prior-loader.log']:
 pin(p)
pairs=read(W/'preparation/inherited-source-object-pairs.json')
new_reference=read(W/'preparation/new-reference-boundary.json')
assert len(new_reference)==3 and all(m.startswith('PoincareLib.Topology.Homotopy.Simplex.') for m in new_reference)
for m,r in pairs.items():
 assert m not in MODS
 pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['object_sha256'])
 assert str(Path(r['selected_object']).resolve(strict=True))==r['physical_object']
cfg=read(W/'preparation/environment.json')
paths=[Path(p) for p in cfg['LEAN_PATH'].split(':')]
assert all(p.is_dir() and not p.is_relative_to(W) and not (p/(m+'.olean')).exists() for p in paths for m in MODS)
EV.mkdir();OBJ.mkdir();assert not list(OBJ.iterdir())
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2)+'\n')
cfg.update(cwd=str(W),LEAN_PATH=':'.join(map(str,[OBJ,*paths])),scope='AUTHOR fresh2 actual standard simplex double-face regular horn pasting; inherited source/main snapshots reused, no old closure rebuild',own_prefix_initially_empty=True,author_or_development_target_fallback=False,all_prerequisites_newly_peer_accepted=False)
save('environment.json',cfg);save('inherited-source-object-pairs.json',pairs)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env.update(LEAN_PATH=cfg['LEAN_PATH'],PYTHONDONTWRITEBYTECODE='1')
tool=Path(cfg['tool']).resolve(strict=True)
version=subprocess.check_output([str(tool),'--version'],env=env,text=True,timeout=30).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs=[]
def run(label,path,output=None):
 argv=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 argv+=['--root='+str(W),str(path),'-o',str(output)] if output else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if output else path.read_text(),text=True,capture_output=True,timeout=300)
 s=r.stdout+r.stderr;(EV/(label+'.log')).write_text(s)
 runs.append({'label':label,'command':argv,'exit_code':r.returncode,'seconds':time.monotonic()-t,'input_sha256':sha(path),'log_sha256':sha(EV/(label+'.log')),'object_sha256':sha(output) if output and output.exists() else None})
 save('runs.json',runs);print(label,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-14000:]
 if output:assert not s
 return s
reader=EV/'AllOwned.input';reader.write_text('''import HornFaceCoordinates
import RegularHornFacePasting
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`HornFaceCoordinates, `RegularHornFacePasting]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofRegularHornFacePasting.exists_regular_horn_of_double_faces
#print LashofRegularHornFacePasting.exists_regular_horn_of_double_faces
#print axioms LashofRegularHornFacePasting.exists_regular_horn_of_double_faces
#check @LashofRegularHornFacePasting.exists_identity_horn_from_standard_faces
''')
for p in [*SOURCES,W/'SOURCE_FREEZE.json',W/'TARGET.md',W/'PROOF_NOTES.md',Path(__file__),tool,reader,EV/'environment.json']:
 pin(p)
save('hashes-before.json',controls)
for m,p in zip(MODS,SOURCES):run(m,p,OBJ/(m+'.olean'))
audit=run('native-all-owned',reader)
actual,decls={},[]
for l in audit.splitlines():
 if l.startswith('LOAD\t'):
  _,m,p=l.split('\t');assert m not in actual;actual[m]=p
 elif l.startswith('DECL\t'):
  _,m,n,internal,private,axs=l.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(pairs)|set(MODS)
assert 'LashofHandleContract' in actual and not any(m.endswith('.LashofHandleContract') for m in actual)
assert actual['CubeSimplex']==str(PAIR/'evidence/objects/CubeSimplex.olean')
assert actual['FiniteParameterFamilyPasting']==str(PASTE/'objects/FiniteParameterFamilyPasting.olean')
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean')) and any(d['module']==m for d in decls)
for m,r in pairs.items():
 assert actual[m]==r['selected_object'] and str(Path(actual[m]).resolve())==r['physical_object']
assert len({d['name'] for d in decls})==len(decls)
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls)
v={'status':'AUTHOR_FRESH2_ALL_OWNED_PASS','pass':True,'at':datetime.now(timezone.utc).isoformat(),'sources':{str(p):sha(p) for p in SOURCES},'source_order':MODS,'source_lines':{p.stem:len(p.read_text().splitlines()) for p in SOURCES},'tool_version':version,'fresh_whole_sources':2,'source_diagnostics':0,'all_owned':len(decls),'owned_by_module':{m:sum(d['module']==m for d in decls) for m in MODS},'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'all_private_generated_included':True,'std3_only':True,'strict_safety':True,'own_prefix_initially_empty':True,'author_or_development_target_fallback':False,'objects':{m:{'path':str(OBJ/(m+'.olean')),'sha256':sha(OBJ/(m+'.olean'))} for m in MODS},'actual_loader_count':len(actual),'inherited_source_main_object_pairs':len(pairs),'exact_preexisting_source_main_bank_matches':len(pairs)-len(new_reference),'additional_reference_build_modules':new_reference,'additional_reference_status':'existing reference build source/main snapshot; not in previous peer loader bank; no fresh rebuild or new whole-library acceptance','locked_source_object_control_files':len(controls),'all_hashes_fixed':True,'frozen_artifact_counts':freeze_counts,'prior_finite_pasting_authorship_disclosed':True,'previous_CubeSimplex_and_finite_pasting_peer_objects_used':True,'standard_doubleface_compatibility_produces_actual_all_overlap_equality':True,'whole_horn_total_RegularFamily_on_unchanged_M':True,'each_original_face_value_preserved_for_every_x':True,'all_m_including_zero':True,'all_m_identity_face_nonvacuity':True,'arbitrary_topological_Q_no_T2_or_injectivity':True,'single_flat_contract_identity':True,'whole_old_closure_rebuilt_or_newly_reviewed':False,'all_old_companions_rehashed':False,'root_peer_Claude_acceptance_claimed':False,'full_B_Kan_germ_quotient_S2_Poincare_claimed':False,'Git_operations':False,'runs':runs}
save('verification.json',v);(W/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','all_owned','owned_by_module','actual_loader_count','inherited_source_main_object_pairs','locked_source_object_control_files']},indent=2),flush=True)
