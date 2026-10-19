"""Nonauthor independent fresh2 for actual ordinary-double-face horn pasting."""
from pathlib import Path
import json,hashlib,os,re,subprocess,time,datetime
W=Path(__file__).resolve().parent;A=W.parent/'regular_horn_face_pasting'
MODS=['HornFaceCoordinates','RegularHornFacePasting'];SOURCES={m:A/(m+'.lean') for m in MODS}
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
locks={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert h is None or v==h,(str(p),v,h)
 assert str(p) not in locks or locks[str(p)]==v
 locks[str(p)]=v;return v
def freeze(d,n,h=None):
 p=d/n;pin(p,h);f=read(p)
 for k,r in f['files'].items():
  q=Path(k);pin(q if q.is_absolute() else d/q,r['sha256'] if isinstance(r,dict) else r)
 return len(f['files'])
fc={'author':freeze(A,'FINAL_FREEZE.json','cf026080941b0a75ee059fb599a664c6013764cd0857dc9d6ccd202f427bc954')}
sf=read(A/'SOURCE_FREEZE.json')
for m,p in SOURCES.items():pin(p,sf['sources'][m]['sha256'])
PA=W.parent/'simplex_horn_pair_peer';FP=W.parent/'finite_parameter_family_pasting_peer'
fc['simplex_horn_pair_peer']=freeze(PA,'FINAL_REVIEW_FREEZE.json');fc['finite_parameter_family_pasting_peer']=freeze(FP,'FINAL_REVIEW_FREEZE.json')
assert read(PA/'evidence/verification.json')['pass'];assert read(FP/'verification.json')['owned_declarations']==21
pairs=read(A/'evidence/inherited-source-object-pairs.json');extra=read(A/'preparation/new-reference-boundary.json');bankpath=W.parent/'horn_handle_transport_peer/evidence/inherited-source-object-pairs.json';pin(bankpath);bank=read(bankpath)
assert len(pairs)==5909 and len(extra)==3
for m,r in pairs.items():
 assert m not in MODS
 pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['object_sha256'])
 assert str(Path(r['selected_object']).resolve())==r['physical_object']
 if m in extra:
  assert m not in bank
  assert r['provenance']['status']=='EXISTING_REFERENCE_BUILD_SOURCE_MAIN_SNAPSHOT_NOT_PRIOR_PEER_BANK'
 else:
  b=bank[m]
  assert b['source']==r['source'] and b['source_sha256']==r['source_sha256']
  assert b['physical_object']==r['physical_object'] and b['object_sha256']==r['object_sha256']
assert len(pairs)-len(extra)==5906
EV=W/'evidence';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir()
cfg=read(A/'evidence/environment.json');paths=[Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A)]
for p in paths:
 assert p.is_dir()
 for m in MODS:assert not (p/(m+'.olean')).exists(),(p,m)
cfg.update(cwd=str(W),LEAN_PATH=':'.join(map(str,[OBJ,*paths])),scope='NONAUTHOR fresh2 actual regular horn standard-face pasting; exact historical bank5906 plus3 source/main-only reference snapshots; old library not rebuilt',own_prefix_initially_empty=True,author_or_development_target_fallback=False,all_prerequisites_newly_peer_accepted=False)
def save(n,x):(EV/n).write_text(json.dumps(x,indent=2)+'\n')
save('environment.json',cfg);save('inherited-source-object-pairs.json',pairs);save('additional-reference-boundary.json',extra)
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ']};env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];pin(tool);runs=[]
def run(n,p,o=None):
 argv=[tool,'-DautoImplicit=false','-DmaxHeartbeats=8000000'];argv+=['--root='+str(A),str(p),'-o',str(o)] if o else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if o else p.read_text(),capture_output=True,text=True,timeout=300);s=r.stdout+r.stderr;lp=EV/(n+'.log');lp.write_text(s)
 runs.append(dict(label=n,argv=argv,exit_code=r.returncode,seconds=time.monotonic()-t,input_sha256=sha(p),log_sha256=sha(lp),output_bytes=len(s.encode()),object_sha256=sha(o) if o and o.exists() else None));save('runs.json',runs);print(n,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-15000:]
 if o:assert not s
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
imports=list(dict.fromkeys(m for p in SOURCES.values() for m in re.findall(r'^import (\S+)',p.read_text(),re.M) if m not in MODS))
prior=EV/'PriorLoader.input';prior.write_text(''.join('import '+m+'\n' for m in imports)+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (←getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{←findOLean m}"
''')
old=loader(run('prior-loader',prior));assert set(old)==set(pairs)
for m,r in pairs.items():assert old[m]==r['selected_object'] and str(Path(old[m]).resolve())==r['physical_object']
assert old['CubeSimplex']==str(PA/'evidence/objects/CubeSimplex.olean')
assert old['FiniteParameterFamilyPasting']==str(FP/'objects/FiniteParameterFamilyPasting.olean')
assert 'LashofHandleContract' in old and not any(m.endswith('.LashofHandleContract') for m in old)
audit=EV/'AllOwned.input';audit.write_text(''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (←getEnv).setExporting false
 let targets : Array Name := #[`HornFaceCoordinates,`RegularHornFacePasting]
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{←findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let m := env.header.moduleNames[i.toNat]!
   if targets.contains m then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ←collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofRegularHornFacePasting.exists_regular_horn_of_double_faces
#check @LashofRegularHornFacePasting.face_overlap_of_double_faces
#check @LashofRegularHornFacePasting.exists_identity_horn_from_standard_faces
example : ∃ F : LashofHandleContract.RegularFamily (LashofSimplexHornPair.horn 0 (0 : Fin 2)) ℝ ℝ,
    ∀ (p : LashofSimplexHornPair.horn 0 (0 : Fin 2)) (x : ℝ), F.eval (p,x) = x :=
  LashofRegularHornFacePasting.exists_identity_horn_from_standard_faces 0 0
''')
for p in [prior,audit,Path(__file__),W/'REVIEW_TARGET.md',EV/'environment.json']:pin(p)
save('hashes-before.json',locks)
for m,p in SOURCES.items():run(m,p,OBJ/(m+'.olean'))
s=run('native-all-owned',audit);actual=loader(s);assert set(actual)==set(pairs)|set(MODS)
for m,p in old.items():assert actual[m]==p
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean'))
d=[]
for l in s.splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p,ax=l.split('\t');d.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=ax))
assert len({x['name'] for x in d})==len(d) and {x['module'] for x in d}==set(MODS)
after={p:sha(p) for p in locks};assert after==locks
save('hashes-after.json',after);save('actual-loader.json',actual);save('all-owned.json',d)
v=dict(status='NONAUTHOR_INDEPENDENT_FRESH2_ALL_OWNED_PASS',source_order=MODS,sources={m:dict(source=str(p),sha256=sha(p),lines=len(p.read_text().splitlines())) for m,p in SOURCES.items()},fresh_whole_sources=2,whole_source_zero_diagnostics=True,all_owned_count=len(d),owned_by_module={m:sum(x['module']==m for x in d) for m in MODS},ordinary_public=sum(not x['internal'] and not x['private'] for x in d),private_count=sum(x['private'] for x in d),internal_including_private=sum(x['internal'] for x in d),private_generated_included=True,standard_three_axioms_only=True,strict_safety=True,actual_loader_count=len(actual),read_only_old_source_main_pairs=len(pairs),exact_historical_bank_pairs=5906,additional_reference_build_modules=extra,additional_reference_status='source/main hashes bound; used coordinate APIs source-read; not fresh/reviewed whole3',tracked_hashes=len(locks),all_hashes_fixed=True,prior_freeze_counts=fc,own_prefix_initially_empty=True,target_author_fallback=False,single_flat_contract_identity=True,same_entire_spatial_M=True,whole_overlap_from_ordinary_double_face_compatibility=True,total_RegularFamily_not_merely_continuity=True,m_zero_and_identity_nonvacuity_checked=True,target2_authored_by_reviewer=False,prior_CubeSimplex_and_old_base_change_closed_cover_authorship_disclosed=True,old_library_freshly_rebuilt_or_acceptance_upgraded=False,Claude_cross_agent_acceptance_claimed=False,full_Kan_germ_quotient_B_S2_Poincare_claimed=False,Git_writes=False,tool_version=subprocess.check_output([tool,'--version'],env=env,text=True).strip(),runs=runs,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());v['pass']=True;save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','owned_by_module','actual_loader_count','tracked_hashes']},indent=2))
