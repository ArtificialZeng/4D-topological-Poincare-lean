"""Exact candidate snapshot + new necessary-condition source; no author object fallback."""
from pathlib import Path
import json,os,subprocess,time,hashlib,re,datetime
W=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
locks={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert h is None or v==h,(str(p),v,h)
 assert str(p) not in locks or locks[str(p)]==v
 locks[str(p)]=v;return v
sf=read(W/'SOURCE_FREEZE.json');MODS=list(sf['sources']);SOURCES={m:Path(r['source']) for m,r in sf['sources'].items()}
for m,p in SOURCES.items():pin(p,sf['sources'][m]['sha256'])
for p in [W/'snapshots/eb24fd83.lean',W/'snapshots/0fc9f7a4.lean',W/'snapshots/candidate.diff',W/'CANDIDATE_SNAPSHOTS.json',W/'SOURCE_FREEZE.json',W/'TARGET.md',Path(__file__)]:pin(p)
EV=W/'evidence';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir()
cfg=read(W/'development/environment.json');paths=cfg['LEAN_PATH'].split(':')[1:]
for p in paths:
 assert Path(p).is_dir(),p
 for m in MODS:assert not (Path(p)/(m+'.olean')).exists(),(p,m)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='Fresh frozen actual CL005 candidate snapshot plus source-marking necessary conditions; snapshot nonauthor, new review theorem author',target_fallback=False,own_prefix_initially_empty=True,old_cache_reused_read_only=True)
(EV/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ']};env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];pin(tool);runs=[]
def save(n,x):(EV/n).write_text(json.dumps(x,indent=2)+'\n')
def run(n,p,o=None):
 argv=[tool,'-DautoImplicit=false','-DmaxHeartbeats=3000000']
 argv+=['--root='+str(p.parent),str(p),'-o',str(o)] if o else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if o else p.read_text(),capture_output=True,text=True,timeout=300);s=r.stdout+r.stderr
 lp=EV/(n+'.log');lp.write_text(s);runs.append(dict(label=n,argv=argv,exit_code=r.returncode,seconds=time.monotonic()-t,input_sha256=sha(p),log_sha256=sha(lp),output_bytes=len(s.encode()),object_sha256=sha(o) if o and o.exists() else None));save('runs.json',runs)
 print(n,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-14000:]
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
old=loader(run('prior-loader',prior));assert not any(m in old for m in MODS)
legacy=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
root_candidates=[(legacy/'toolchains/lean-4.35.0-darwin_aarch64/lib/lean',legacy/'toolchains/lean-4.35.0-darwin_aarch64/src/lean'),(legacy/'stable435/formal/.lake/build/lib/lean',legacy/'stable435/formal'),(legacy/'stable435/differential-geometry/.lake/build/lib/lean',legacy/'stable435/differential-geometry')]
for p in sorted((legacy/'stable435/formal/.lake/packages').iterdir()):
 if (p/'.lake/build/lib/lean').is_dir():root_candidates.append((p/'.lake/build/lib/lean',p))
pairs={}
for m,p in old.items():
 pth=Path(p);source=None;kind=None
 for op,sp in root_candidates:
  if pth.is_relative_to(op):
   q=(sp/'lake' if m=='Lake' or m.startswith('Lake.') else sp)/Path(*m.split('.')).with_suffix('.lean')
   assert q.is_file(),('Missing actual selected source',m,p,str(q))
   source=q;kind='official toolchain' if 'toolchains' in str(op) else 'canonical formal' if sp==legacy/'stable435/formal' else 'vendored reference' if sp==legacy/'stable435/differential-geometry' else 'fixed package'
   break
 assert source is not None,('Unapproved selected old prefix',m,p)
 oh=pin(p);sh=pin(source)
 pairs[m]=dict(selected_object=str(pth),physical_object=str(pth.resolve()),object_sha256=oh,source=str(source),source_sha256=sh,provenance=kind,status='read-only inherited source/main cache; not rebuilt or re-reviewed in this gate')
save('old-source-object-lock.json',pairs)
# Explicit canonical source identity comparison with the owning worktree.
canonical_compare={}
for m in ['Poincare4D.FiniteKinkCoreFibers','Poincare4D.FiniteKinkCore','Poincare4D.FiniteKinkPorts']:
 r=pairs[m];q=W.parents[2]/'stable435/formal'/Path(*m.split('.')).with_suffix('.lean');pin(q,r['source_sha256']);canonical_compare[m]=dict(selected_source=r['source'],own_worktree_source=str(q),sha256=r['source_sha256'],byte_identical=True)
save('canonical-identity.json',canonical_compare)
audit=EV/'AllOwned.input';audit.write_text(''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (←getEnv).setExporting false
 let targets : Array Name := #[`TowerConsumer,`K0SourceMarking]
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{←findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let m := env.header.moduleNames[i.toNat]!
   if targets.contains m then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected unsafe/custom-axiom/partial/implementedBy declaration {n}"
    let axs ←collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @Poincare4D.Consumers.K0Statement
#check @K0SourceMarkingReview.canonical_pair_of_fixed_source_marking
#check @K0SourceMarkingReview.rescaled_pair_of_fixed_source_marking
#check @K0SourceMarkingReview.K0Statement_doublePoints_on_real_axis
#check @K0SourceMarkingReview.K0Statement_no_third_source
#check @K0SourceMarkingReview.offAxisPolynomial_no_fixed_source_marking
''')
for p in [prior,audit,EV/'environment.json']:pin(p)
save('hashes-before.json',locks)
for m,p in SOURCES.items():run(m,p,OBJ/(m+'.olean'))
s=run('all-owned',audit);actual=loader(s);assert set(actual)==set(old)|set(MODS)
for m,p in old.items():assert actual[m]==p,(m,p,actual[m])
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean'))
d=[]
for line in s.splitlines():
 if line.startswith('DECL\t'):
  _,m,n,i,p,ax=line.split('\t');d.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=ax))
assert {r['module'] for r in d}==set(MODS)
after={p:sha(p) for p in locks};assert after==locks
save('hashes-after.json',after);save('actual-loader.json',actual);save('all-owned.json',d)
v=dict(status='EXACT_CANDIDATE_FRESH2_ALL_OWNED_PASS_SPECIFICATION_RESTRICTION_PROVED',sources=sf['sources'],source_order=MODS,fresh_whole_sources=2,whole_source_zero_diagnostics=True,all_owned_count=len(d),owned_by_module={m:sum(x['module']==m for x in d) for m in MODS},public_by_module={m:sum(x['module']==m and not x['internal'] and not x['private'] for x in d) for m in MODS},private_generated_included=True,standard_three_axioms_only=True,strict_safety=True,tool_version=subprocess.check_output([tool,'--version'],env=env,text=True).strip(),runs=runs,actual_loader_count=len(actual),old_source_main_pairs=len(old),locked_source_object_control_files=len(locks),all_hashes_fixed=True,own_prefix_initially_empty=True,target_fallback=False,old_library_rebuilt=False,old_companions_rehashed=False,candidate_source_non_author_review=True,new_necessary_condition_source_authored_by_reviewer=True,prior_Claude_author_gate_upgraded_to_acceptance=False,actual_candidate_definition_consumed=True,eb_and_new_K0_sections_byte_identical=True,full_KinkyImmersion_counterexample_constructed=False,K0Statement_negation_proved=False,polynomial_algebraic_obstruction_proved=True,full_original_Poincare_claimed=False,Git_writes=False,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());v['pass']=True;save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','owned_by_module','actual_loader_count','locked_source_object_control_files']},indent=2))
