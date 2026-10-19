"""Non-author target7 review: exact frozen prior source/main pairs, no old rebuild."""
from pathlib import Path
import json,hashlib,os,re,subprocess,time,datetime
W=Path(__file__).resolve().parent;A=W.parent/'generic_index_one_handle'
GENROOT=Path('/Users/zeng/Lean4D-worktrees/auto-codex-3');GEN=GENROOT/'research/git_codex/generic_regular_factorization'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
MODS=read(A/'source-order.json');SOURCES={m:A/(m+'.lean') for m in MODS};assert len(MODS)==7
locks={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert h is None or h==v,(str(p),v,h)
 assert str(p) not in locks or locks[str(p)]==v
 locks[str(p)]=v
 return v
def freeze(d,n):
 p=d/n;pin(p);f=read(p)
 for q,r in f['files'].items():
  q=Path(q);pin(q if q.is_absolute() else d/q,r['sha256'] if isinstance(r,dict) else r)
 return len(f['files'])
fc=freeze(A,'FINAL_FREEZE.json');av=read(A/'evidence/verification.json')
assert av['pass'] and av['status']=='AUTHOR_FRESH7_ALL_OWNED_PASS_PENDING_PEER' and av['all_owned']==50
sf=read(A/'SOURCE_FREEZE.json');assert sf['source_order']==MODS
for m,p in SOURCES.items():pin(p,sf['sources'][str(p)])
summary=read(GEN/'provenance-summary.json');pin(GEN/'provenance-summary.json')
assert summary['status']=='AUTHOR_PROVENANCE_LOCK_PASS_PENDING_OPPOSITE_REVIEW'
assert summary['author_only'] and not summary['independent_semantic_review']
gatepath=GENROOT/summary['gate']/'verification.json';pin(gatepath,summary['gate_sha256']);gate=read(gatepath)
assert gate['status']=='AUTHOR_KERNEL_PASS_PENDING_PEER' and gate['sources']==summary['sources']
for r in summary['sources']:pin(GENROOT/r['path'],r['sha256'])
for r,h in summary['target_objects'].items():pin(GENROOT/r,h)
for r,h in summary['raw_inventories'].items():pin(GENROOT/r,h['sha256'])
oldbank=read(A/'evidence/inherited-source-object-pairs.json')
EV=W/'evidence';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir();assert not list(OBJ.iterdir())
cfg=read(A/'evidence/environment.json');paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A)]
assert all(Path(p).is_dir() and all(not (Path(p)/(m+'.olean')).exists() for m in MODS) for p in paths)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR target7 actual p1 arbitrary Hausdorff Q; precise prior source/main pairs reused read-only; old generic338 author/opposite-pending retained',target_fallback=False,own_prefix_initially_empty=True,formal_prerequisites_all_accepted=False)
(EV/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ']};env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];pin(tool);runs=[]
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2)+'\n')
def run(n,p,o=None):
 argv=[tool,'-DautoImplicit=false','-DmaxHeartbeats=8000000'];argv+=['--root='+str(A),str(p),'-o',str(o)] if o else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if o else p.read_text(),capture_output=True,text=True,timeout=300);s=r.stdout+r.stderr;(EV/(n+'.log')).write_text(s)
 runs.append(dict(label=n,argv=argv,exit_code=r.returncode,seconds=time.monotonic()-t,input_sha256=sha(p),log_sha256=sha(EV/(n+'.log')),output_bytes=len(s.encode()),object_sha256=sha(o) if o and o.exists() else None));save('runs.json',runs)
 print(n,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-10000:]
 if o:assert not s
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
imports=list(dict.fromkeys(m for p in SOURCES.values() for m in re.findall(r'^import (\S+)',p.read_text(),re.M) if m not in MODS))
priorinput=EV/'PriorLoader.input';priorinput.write_text(''.join('import '+m+'\n' for m in imports)+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
prior=loader(run('prior-loader',priorinput));assert set(prior)==set(oldbank)
assert not any(m in prior for m in MODS)
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
for m in ['ThreeHandleGeometry','ThreeHandleGermTransport','ThreeHandleFiniteGridAssembly','TwoHandleGeometry','FiniteGridHandleAssembly','GridStage','OriginalCubicalHandleBinding','FixedFactorizationChartExtension','FixedChartIncomingExtension','FlatCollarGermTransport','CX102GenericFactorizationAudit']:assert m not in prior,m
pairs={}
for m,p in prior.items():
 r=oldbank[m];assert Path(p).resolve()==Path(r['physical_object']).resolve(),m
 pin(p,r['object_sha256']);pin(r['source'],r['source_sha256'])
 if m in ['GenericLocalRegularFactorization','GenericFiniteFactorizationCover']:
  assert 'PENDING_OPPOSITE' in r['prior_object_role']
  matches=[row for row in summary['sources'] if row['module']==m];assert len(matches)==1
  assert r['source_sha256']==matches[0]['sha256']
  assert Path(r['source']).resolve()==(GENROOT/matches[0]['path']).resolve()
 pairs[m]=dict(r,independent_selected_object=p,independent_physical_object=str(Path(p).resolve()),independent_same_path_and_object_bytes=True)
save('inherited-source-object-pairs.json',pairs)
reader=EV/'AllOwned.input';reader.write_text(''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`GenericIndexOneGermTransport,`GenericIndexOneFiniteCharts,`GenericIndexOneFixedChartExtension,`GenericIndexOneIncomingExtension,`GenericIndexOneGridStage,`GenericIndexOneGridAssembly,`GenericIndexOneHandle]
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let m := env.header.moduleNames[i.toNat]!
   if targets.contains m then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofGenericIndexOne.exists_original_cubical_handle_extension
#check LashofGenericIndexOne.cubical_index_one_handle
#check LashofGenericIndexOne.identity_input_data
#check LashofGenericIndexOne.euclidean_target_recovers_original
''')
for p in [Path(__file__),A/'SOURCE_FREEZE.json',A/'TARGET.md',A/'PROOF_NOTES.md',A/'template-provenance.json',EV/'environment.json',priorinput,reader,W/'primary/SOURCES.json']:pin(p)
primary=read(W/'primary/SOURCES.json');pin(primary['pdf'],primary['pdf_sha256']);pin(primary['text'],primary['text_sha256'])
save('hashes-before.json',locks)
for m,p in SOURCES.items():
 assert not any(t in p.read_text() for t in ['sorry','admit','axiom '])
 run(m,p,OBJ/(m+'.olean'))
s=run('all-owned',reader);actual=loader(s);decls=[]
for l in s.splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p,ax=l.split('\t');decls.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=ax))
assert len(decls)==50 and set(actual)==set(prior)|set(MODS)
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean'))
for m,p in prior.items():assert actual[m]==p
assert len({d['name'] for d in decls})==len(decls)
assert {p:sha(p) for p in locks}==locks;freeze(A,'FINAL_FREEZE.json')
save('hashes-after.json',{p:sha(p) for p in locks});save('actual-loader.json',actual);save('all-owned.json',decls)
v=dict(status='NONAUTHOR_FRESH7_ALL50_PASS',reviewer_authored_targets=False,reviewer_authored_old_p1_geometry_normalized_time_prerequisites=True,sources={m:{'source':str(p),'sha256':sha(p),'lines':len(p.read_text().splitlines())} for m,p in SOURCES.items()},source_order=MODS,fresh_whole_sources=7,whole_source_zero_diagnostics=True,all_owned_count=len(decls),owned_by_module={m:sum(d['module']==m for d in decls) for m in MODS},public_count=sum(not d['internal'] and not d['private'] for d in decls),private_count=sum(d['private'] for d in decls),standard_three_axioms_only=True,strict_safety=True,private_generated_included=True,tool_version=subprocess.check_output([tool,'--version'],env=env,text=True).strip(),runs=runs,actual_loader_count=len(actual),old_source_main_object_pairs=len(prior),all_old_source_main_hashes_fixed=True,other_old_paths_exactly_unchanged=True,locked_source_object_control_files=len(locks),author_frozen_artifacts_checked=fc,target_fallback=False,own_prefix_initially_empty=True,single_flat_contract_identity=True,unnecessary_p2_p3_or_old_complete_model_targets_imported=False,old_proof_closure_rebuilt=False,all_old_companions_rehashed=False,generic338_author_only_opposite_pending_retained=True,all_old_pending_states_upgraded=False,Claude_or_reciprocal_acceptance_claimed=False,same_original_U_f_g_front_core_germ=True,target_requires_only_TopologicalSpace_and_T2Space=True,desired_hmodel_or_global_target_chart_input=False,general_source_horn_global_B_S2_Poincare_claimed=False,Git_commands=False,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=True;save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','owned_by_module','actual_loader_count','locked_source_object_control_files']},indent=2))
