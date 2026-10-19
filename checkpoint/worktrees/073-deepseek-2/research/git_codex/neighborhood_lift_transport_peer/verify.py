"""NONAUTHOR independent fresh1 generic neighbourhood transport; exact inherited bindings."""
from pathlib import Path
import json,hashlib,os,re,subprocess,time,datetime
W=Path(__file__).resolve().parent;A=W.parent/'neighborhood_lift_transport';P=W.parent/'generic_index_one_handle_peer';MOD='NeighborhoodLiftTransport';SOURCE=A/(MOD+'.lean')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
locks={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or v==h,(str(p),v,h);assert str(p) not in locks or locks[str(p)]==v;locks[str(p)]=v
af=A/'FINAL_FREEZE.json';pin(af,'36c45db1b5a8e5e6c5b6f32e9b689828bcb05a90620a567c498ad74709d7ab35')
for k,r in read(af)['files'].items():
 q=Path(k);pin(q if q.is_absolute() else A/q,r['sha256'] if isinstance(r,dict) else r)
fp=P/'FINAL_REVIEW_FREEZE.json';pin(fp,'64af1cfdbb672583a6edfe05ce7fe8853a8c93979ba7cab417e01c1ff8810f89');pf=read(fp)
for k,r in pf['files'].items():
 q=Path(k);pin(q if q.is_absolute() else P/q,r['sha256'] if isinstance(r,dict) else r)
sf=read(W/'SOURCE_FREEZE.json');pin(SOURCE,sf['sources'][MOD]['sha256']);pin(W/'SOURCE_FREEZE.json');pin(W/'SEMANTIC_REVIEW.md')
bankpath=P/'evidence/inherited-source-object-pairs.json';pin(bankpath);bank=read(bankpath)
EV=W/'evidence';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir()
cfg=read(A/'evidence/environment.json');paths=[Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W) and not Path(p).is_relative_to(A)]
for p in paths:
 assert p.is_dir() and not (p/(MOD+'.olean')).exists(),p
cfg.update(cwd=str(W),LEAN_PATH=':'.join(map(str,[OBJ,*paths])),scope='NONAUTHOR independent fresh1 generic neighbourhood transport; explicit hc+actual compression; exact accepted/prior bank source-main read only; old author/reviewer roles disclosed; not Claude reciprocal',own_prefix_initially_empty=True,target_fallback=False,all_geometric_compressions_proved_here=False)
def save(n,x):(EV/n).write_text(json.dumps(x,indent=2)+'\n')
save('environment.json',cfg)
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ']};env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];pin(tool);runs=[]
def run(n,p,o=None):
 argv=[tool,'-DautoImplicit=false','-DmaxHeartbeats=3000000'];argv+=['--root='+str(A),str(p),'-o',str(o)] if o else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if o else p.read_text(),capture_output=True,text=True,timeout=300);s=r.stdout+r.stderr;lp=EV/(n+'.log');lp.write_text(s)
 runs.append(dict(label=n,argv=argv,exit_code=r.returncode,seconds=time.monotonic()-t,input_sha256=sha(p),log_sha256=sha(lp),output_bytes=len(s.encode()),object_sha256=sha(o) if o and o.exists() else None));save('runs.json',runs);print(n,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-14000:]
 if o:assert not s
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
prior=EV/'PriorLoader.input';prior.write_text('''import FlatSourceOpenTransport
import Lean
open Lean Elab Command in
run_cmd do
 for m in (←getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{←findOLean m}"
''')
old=loader(run('prior-loader',prior));assert MOD not in old
assert 'LashofHandleContract' in old and not any(m.endswith('.LashofHandleContract') for m in old)
pairs={}
for m,p in old.items():
 r=bank[m];assert p==r['selected_object'] and str(Path(p).resolve())==r['physical_object'],(m,p,r)
 pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['object_sha256']);pairs[m]=r
author_pairs_path=A/'evidence/inherited-source-object-pairs.json';pin(author_pairs_path);assert pairs==read(author_pairs_path)
save('inherited-source-object-pairs.json',pairs)
audit=EV/'AllOwned.input';audit.write_text('''import NeighborhoodLiftTransport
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
   if m == `NeighborhoodLiftTransport then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ←collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofNeighborhoodLiftTransport.CubicalLiftOn
#check @LashofNeighborhoodLiftTransport.NeighborhoodLiftOn
#check @LashofNeighborhoodLiftTransport.of_compression
#print LashofNeighborhoodLiftTransport.of_compression
''')
for p in [prior,audit,W/'SOURCE_FREEZE.json',W/'SEMANTIC_REVIEW.md',Path(__file__),EV/'environment.json']:pin(p)
save('hashes-before.json',locks)
run(MOD,SOURCE,OBJ/(MOD+'.olean'));s=run('all-owned',audit);actual=loader(s)
assert set(actual)==set(old)|{MOD}
assert actual[MOD]==str(OBJ/(MOD+'.olean'))
for m,p in old.items():assert actual[m]==p
decls=[]
for l in s.splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p,ax=l.split('\t');decls.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=ax))
after={p:sha(p) for p in locks};assert after==locks
save('hashes-after.json',after);save('actual-loader.json',actual);save('all-owned.json',decls)
v=dict(status='NONAUTHOR_INDEPENDENT_FRESH1_ALL_OWNED_PASS',sources=sf['sources'],fresh_whole_sources=1,whole_source_zero_diagnostics=True,all_owned_count=len(decls),ordinary_public=sum(not d['internal'] and not d['private'] for d in decls),private_count=sum(d['private'] for d in decls),internal_including_private=sum(d['internal'] for d in decls),private_generated_included=True,standard_three_axioms_only=True,strict_safety=True,tool_version=subprocess.check_output([tool,'--version'],env=env,text=True).strip(),actual_loader_count=len(actual),old_read_only_source_main_pairs=len(old),exact_prior_bank='generic_index_one_handle_peer/evidence/inherited-source-object-pairs.json',prior_freeze_count=len(pf['files']),tracked_hashes=len(locks),all_hashes_fixed=True,own_prefix_initially_empty=True,target_fallback=False,single_flat_Contract_identity=True,generic_M_Q_only_TopologicalSpace=True,real_compression_hypothesis_explicit=True,model_hc_explicit=True,U_subset_E_or_outer_hypotheses=False,onto_E_assumed=False,original_f_whole_front_and_same_original_g_germ_restored=True,only_actual_source_open_embedding_preserves_total_regularity=True,geometric_compression_or_all_lifting_inputs_claimed_proved=False,old_library_rebuilt_or_prior_status_upgraded=False,target_authored_by_reviewer=False,older_prerequisite_author_peer_roles_disclosed=True,internal_Codex_nonauthor_review=True,Claude_reciprocal_acceptance_claimed=False,full_B_S2_Poincare_claimed=False,Git_writes=False,runs=runs,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());v['pass']=True;save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','actual_loader_count','tracked_hashes']},indent=2))
