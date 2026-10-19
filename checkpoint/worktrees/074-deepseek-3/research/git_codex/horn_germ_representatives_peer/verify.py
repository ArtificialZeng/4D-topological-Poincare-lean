"""Independent nonauthor fresh1/allowned; fixed original quotient and rawface peers."""
from pathlib import Path
import json,hashlib,os,re,subprocess,time,datetime
W=Path(__file__).resolve().parent;B=W.parent;A=B/'horn_germ_representatives';MOD='HornGermRepresentatives';SOURCE=A/(MOD+'.lean')
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();locks={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or v==h,(str(p),v,h);assert str(p) not in locks or locks[str(p)]==v;locks[str(p)]=v

def freeze(d,n,h=None):
 p=d/n;pin(p,h);f=read(p)
 for k,r in f['files'].items():
  q=Path(k);pin(q if q.is_absolute() else d/q,r['sha256'] if isinstance(r,dict) else r)
 return len(f['files'])
fc={'author':freeze(A,'FINAL_FREEZE.json','ff0a2701fa511f846143150f098fd9d4a9f8752c49ed15d03e6007ae8daee265')}
PEERS=[B/'regular_family_germs_peer',B/'regular_horn_face_pasting_peer']
for p in PEERS:fc[p.name]=freeze(p,'FINAL_REVIEW_FREEZE.json')
sf=read(A/'SOURCE_FREEZE.json');pin(SOURCE,sf['sources'][MOD]['sha256']);assert sha(SOURCE)=='1035eac6b5a88d657ddbb7b6b1f290fe9b441b8e3575b0c0e9290560b3d22b99'
pin(A/'evidence/verification.json','0697e4ea721bfb25beca97ca13f368d452e3269e67ecc4407960c6b19005f4a7')
pairs=read(A/'evidence/inherited-source-object-pairs.json');bankpaths=[p/'evidence/inherited-source-object-pairs.json' for p in PEERS];banks=[]
for p in bankpaths:pin(p);banks.append(read(p))
DIRECT={m:(p/'evidence/objects'/(m+'.olean')) for p,ms in [(PEERS[0],['RegularFamilyGerms']),(PEERS[1],['HornFaceCoordinates','RegularHornFacePasting'])] for m in ms}
for m,r in pairs.items():
 assert m!=MOD;pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['object_sha256']);assert str(Path(r['selected_object']).resolve())==r['physical_object']
 if m in DIRECT:
  assert Path(r['selected_object'])==DIRECT[m]
 else:
  matches=[b[m] for b in banks if m in b and b[m].get('source_sha256')==r['source_sha256'] and b[m].get('object_sha256')==r['object_sha256'] and b[m].get('physical_object')==r['physical_object']]
  assert matches,('No exact peer binding',m,r)
EV=W/'evidence';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir()
cfg=read(A/'evidence/environment.json');paths=[Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A)]
for p in paths:assert p.is_dir() and not (p/(MOD+'.olean')).exists(),p
cfg.update(cwd=str(W),LEAN_PATH=':'.join(map(str,[OBJ,*paths])),scope='NONAUTHOR fresh1 actual compatible ordinary-face germ representative selection and wholehorn regular pasting; exact frozen peers and old source/main snapshot only',own_prefix_initially_empty=True,target_author_development_fallback=False,all_prior_statuses_upgraded=False)
def save(n,x):(EV/n).write_text(json.dumps(x,indent=2)+'\n')
save('environment.json',cfg);save('inherited-source-object-pairs.json',pairs)
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ']};env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];pin(tool);runs=[]
def run(n,p,o=None):
 argv=[tool,'-DautoImplicit=false','-DmaxHeartbeats=8000000'];argv+=['--root='+str(A),str(p),'-o',str(o)] if o else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if o else p.read_text(),capture_output=True,text=True,timeout=300);s=r.stdout+r.stderr;lp=EV/(n+'.log');lp.write_text(s)
 runs.append(dict(label=n,argv=argv,exit_code=r.returncode,seconds=time.monotonic()-t,input_sha256=sha(p),log_sha256=sha(lp),output_bytes=len(s.encode()),object_sha256=sha(o) if o and o.exists() else None));save('runs.json',runs);print(n,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-16000:]
 if o:assert not s
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
prior=EV/'PriorLoader.input';prior.write_text('''import RegularFamilyGerms
import RegularHornFacePasting
import Lean
open Lean Elab Command in
run_cmd do
 for m in (←getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{←findOLean m}"
''')
old=loader(run('prior-loader',prior));assert set(old)==set(pairs)
assert 'LashofHandleContract' in old and not any(m.endswith('.LashofHandleContract') for m in old)
for m,r in pairs.items():assert old[m]==r['selected_object'] and str(Path(old[m]).resolve())==r['physical_object']
for m,p in DIRECT.items():assert old[m]==str(p)
audit=EV/'AllOwned.input';audit.write_text('''import HornGermRepresentatives
import Lean
open Lean Elab Command in
run_cmd do
 let env := (←getEnv).setExporting false
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{←findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let m := env.header.moduleNames[i.toNat]!
   if m == `HornGermRepresentatives then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ←collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofHornGermRepresentatives.exists_representative_horn_of_double_faces
#check @LashofHornGermRepresentatives.exists_horn_germ_of_double_faces
#check @LashofHornGermRepresentatives.exists_inclusion_horn_germ
example : ∃ G : LashofRegularGerms.Germ
    (LashofSimplexHornPair.horn 0 (0 : Fin 2)) ℝ ℝ ({0} : Set ℝ),
    ∀ j : {j : Fin 2 // j ≠ (0 : Fin 2)},
      LashofRegularGerms.reparam G
        (LashofHornFaceCoordinates.faceInHorn j.val j.property) =
      LashofRegularGerms.germ
        (LashofRegularGerms.inclusion (P := LashofHornFaceCoordinates.Face 0)
          (⊤ : TopologicalSpace.Opens ℝ) (fun _ _ => trivial)) :=
  LashofHornGermRepresentatives.exists_inclusion_horn_germ 0 0 ⊤ (fun _ _ => trivial)
''')
for p in [prior,audit,W/'REVIEW_TARGET.md',Path(__file__),EV/'environment.json']:pin(p)
save('hashes-before.json',locks)
run(MOD,SOURCE,OBJ/(MOD+'.olean'));s=run('all-owned',audit);actual=loader(s);assert set(actual)==set(old)|{MOD}
assert actual[MOD]==str(OBJ/(MOD+'.olean'))
for m,p in old.items():assert actual[m]==p
d=[]
for l in s.splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p,ax=l.split('\t');d.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=ax))
assert len(d)==10 and len({x['name'] for x in d})==len(d)
after={p:sha(p) for p in locks};assert after==locks
save('hashes-after.json',after);save('actual-loader.json',actual);save('all-owned.json',d)
v=dict(status='NONAUTHOR_FRESH1_ALL_OWNED_PASS',source_order=[MOD],sources=sf['sources'],fresh_whole_sources=1,whole_source_zero_diagnostics=True,all_owned_count=len(d),ordinary_public=sum(not x['internal'] and not x['private'] for x in d),private_count=sum(x['private'] for x in d),internal_including_private=sum(x['internal'] for x in d),all_private_generated_included=True,standard_three_axioms_only=True,strict_safety=True,tool_version=subprocess.check_output([tool,'--version'],env=env,text=True).strip(),actual_loader_count=len(actual),exact_old_source_main_pairs=len(pairs),tracked_hashes=len(locks),all_hashes_fixed=True,prior_freeze_counts=fc,own_prefix_initially_empty=True,target_author_fallback=False,single_flat_Contract_and_existing_quotient_identity=True,representative_and_uniform_equality_witness_sources_actually_intersected=True,wholehorn_RegularFamily_produced_not_input=True,same_each_given_face_germ=True,m_zero_nonempty_real_inclusion_checked=True,reviewer_authored_target=False,reviewer_previously_peer_reviewed_raw_face2=True,reviewer_authored_old_CubeSimplex_basechange_closedcover_prerequisites=True,old_three_additional_reference_source_main_only_status_retained=True,old_library_rebuild_or_acceptance_upgraded=False,Claude_cross_agent_acceptance_claimed=False,full_Kan_B_S2_Poincare_claimed=False,Git_writes=False,runs=runs,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());v['pass']=True;save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','actual_loader_count','tracked_hashes']},indent=2))
