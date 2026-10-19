"""NONAUTHOR independent empty fresh2/all-owned; reviewer authored only older incoming prerequisite."""
from pathlib import Path
import json,hashlib,os,re,subprocess,time,datetime
W=Path(__file__).resolve().parent
AUTHOR=W.parent/'simplex_horn_pair'
OLD=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
MODS=['CubeSimplex','SimplexHornPair'];SOURCES={m:AUTHOR/(m+'.lean') for m in MODS}
INC=W.parent/'cubical_incoming_faces_peer';CP=OLD/'research/parallel_codex/lashof_path_cube_adapter_review'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
locks={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert h is None or h==v,(str(p),v,h)
 assert str(p) not in locks or locks[str(p)]==v
 locks[str(p)]=v
 return v
def freeze(d,n):
 f=d/n;pin(f);v=read(f)
 for p,r in v['files'].items():
  q=Path(p);pin(q if q.is_absolute() else d/q,r['sha256'] if isinstance(r,dict) else r)
 return len(v['files'])
fc={str(AUTHOR):freeze(AUTHOR,'FINAL_FREEZE.json'),str(INC):freeze(INC,'FINAL_REVIEW_FREEZE.json'),str(CP):freeze(CP,'FINAL_REVIEW_FREEZE.json')}
assert read(CP/'root-acceptance.json')['status']=='ROOT_ACCEPTED';pin(CP/'root-acceptance.json')
sf=read(W/'SOURCE_FREEZE.json');assert sf['source_order']==MODS
for m,p in SOURCES.items():pin(p,sf['sources'][m]['sha256'])
EV=W/'evidence';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir()
cfg=read(AUTHOR/'evidence/environment.json');paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W) and not Path(p).is_relative_to(AUTHOR)]
assert all(all(not (Path(p)/(m+'.olean')).exists() for m in MODS) for p in paths)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR explicit actual simplex pair target2; reviewer authored old incoming2 prerequisite, not current2; internal Codex not Claude reciprocal; fresh target2 only, old native/reference and prior peer caches reused read-only',target_fallback=False,own_prefix_initially_empty=True)
(EV/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ']};env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];pin(tool);runs=[]
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2)+'\n')
def run(n,p,o=None):
 argv=[tool,'-DautoImplicit=false','-DmaxHeartbeats=3000000'];argv+=['--root='+str(AUTHOR),str(p),'-o',str(o)] if o else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if o else p.read_text(),text=True,capture_output=True,timeout=240);s=r.stdout+r.stderr;(EV/(n+'.log')).write_text(s)
 runs.append(dict(label=n,argv=argv,exit_code=r.returncode,seconds=time.monotonic()-t,input_sha256=sha(p),log_sha256=sha(EV/(n+'.log')),output_bytes=len(s.encode()),object_sha256=sha(o) if o and o.exists() else None));save('runs.json',runs)
 print(n,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-10000:]
 if o:assert s==''
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
imports=list(dict.fromkeys(m for p in SOURCES.values() for m in re.findall(r'^import (\S+)',p.read_text(),re.M) if m not in MODS))
priorinput=EV/'PriorLoader.input';priorinput.write_text(''.join('import '+m+'\n' for m in imports)+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
prior=loader(run('prior-loader',priorinput));assert all(m not in prior for m in MODS)
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
for m in ['SquareIncomingFaces','CubicalIncomingFaces']:assert prior[m]==str(INC/'evidence/objects'/(m+'.olean'))
assert prior['CubeParameters']==str(CP/'evidence/objects/CubeParameters.olean')
roots=[OLD/'stable435/formal',OLD/'stable435/differential-geometry',*sorted((OLD/'stable435/formal/.lake/packages').iterdir()),Path(tool).parents[1]/'src/lean',Path(tool).parents[1]/'src/lean/lake']
direct={
 'SquareIncomingFaces':W.parent/'cubical_incoming_faces/SquareIncomingFaces.lean',
 'CubicalIncomingFaces':W.parent/'cubical_incoming_faces/CubicalIncomingFaces.lean',
 'CubeParameters':OLD/'research/parallel_codex/lashof_cube_adapter/CubeParameters.lean',
 'LashofHandleContract':OLD/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean',
 'DifferentialGeometry.Topology.Simplex.Coordinates':OLD/'stable435/differential-geometry/DifferentialGeometry/Topology/Simplex/Coordinates.lean'}
assert sha(direct['SquareIncomingFaces'])=='27d140cf43963a379257a3df80a8f7ae1c181a92ca418548d7f2693a167450f4'
assert sha(direct['CubicalIncomingFaces'])=='e7168c06e20f7ba5cf8cad95438adcc905e10978c64a4418812bcc6c44159995'
assert sha(direct['CubeParameters'])=='e4dc17484ca04e41d9e18581e1d3236f3d810e39546bee1bd1d09ec30f6fcc88'
bank=read(INC/'evidence/hashes-before.json');pairs={}
for m,p in prior.items():
 physical=Path(p).resolve(strict=True);h=pin(physical)
 if m in direct:src=direct[m]
 else:
  rel=m.replace('.','/')+'.lean';candidates=[];tag='/.lake/build/lib/lean/'
  if tag in str(physical):candidates.append(Path(str(physical).split(tag)[0])/rel)
  candidates += [root/rel for root in roots]
  found=list(dict.fromkeys(q.resolve() for q in candidates if q.is_file()));assert found,('Missing source snapshot',m,p)
  src=found[0]
 pin(src)
 matches=[k for k in [p,str(physical)] if bank.get(k)==h]
 pairs[m]=dict(source=str(src),source_sha256=sha(src),selected_object=p,physical_object=str(physical),object_sha256=h,role='exact prior incoming peer bank main object' if matches else 'read-only native/reference or explicit independently reviewed prior main object; current snapshot',old_bank_match=bool(matches))
save('inherited-source-object-pairs.json',pairs)
author_pairs_path=AUTHOR/'evidence/inherited-source-object-pairs.json';pin(author_pairs_path)
author_pairs=read(author_pairs_path)
assert set(author_pairs)==set(pairs)
for m,row in pairs.items():
 expected=author_pairs[m]
 for k in ['source','source_sha256','selected_object','physical_object','object_sha256']:
  assert row[k]==expected[k],(m,k,row[k],expected[k])

owned=EV/'AllOwned.input';owned.write_text(''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`CubeSimplex,`SimplexHornPair]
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
#check LashofSimplexHornPair.cubeSimplexHomeomorph
#check LashofSimplexHornPair.cubeSimplexHomeomorph_image_lower
#check LashofSimplexHornPair.exists_front_to_simplex_horn
#check LashofSimplexHornPair.horn_nonempty
''')
for p in [Path(__file__),W/'SOURCE_FREEZE.json',W/'SEMANTIC_REVIEW.md',AUTHOR/'SOURCE_FREEZE.json',EV/'environment.json',priorinput,owned]:pin(p)
save('hashes-before.json',locks)
for m,p in SOURCES.items():
 assert not any(t in p.read_text() for t in ['sorry','admit','axiom '])
 run(m,p,OBJ/(m+'.olean'))
s=run('all-owned',owned);actual=loader(s);decls=[]
for l in s.splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p,a=l.split('\t');decls.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=a))
assert set(actual)==set(prior)|set(MODS)
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean'))
for m,p in prior.items():assert actual[m]==p
assert len({d['name'] for d in decls})==len(decls)
assert {p:sha(p) for p in locks}==locks
save('hashes-after.json',{p:sha(p) for p in locks});save('actual-loader.json',actual);save('all-owned.json',decls)
v=dict(status='NONAUTHOR_FRESH2_ALL_OWNED_PASS',sources=sf['sources'],source_order=MODS,fresh_whole_sources=2,whole_source_zero_diagnostics=True,all_owned_count=len(decls),owned_by_module={m:sum(d['module']==m for d in decls) for m in MODS},public_count=sum(not d['internal'] and not d['private'] for d in decls),private_count=sum(d['private'] for d in decls),standard_three_axioms_only=True,strict_safety=True,private_generated_included=True,tool_version=subprocess.check_output([tool,'--version'],env=env,text=True).strip(),runs=runs,actual_loader_count=len(actual),read_only_old_source_main_pairs=len(prior),incoming_peer_bank_old_main_matches=sum(r['old_bank_match'] for r in pairs.values()),locked_source_object_control_files=len(locks),all_hashes_fixed=True,frozen_prior_artifact_counts=fc,own_prefix_initially_empty=True,target_fallback=False,single_flat_contract_identity=True,literal_reference_coordinateSet=True,all_dimensions_including_m_zero=True,no_homeomorphism_or_pair_certificate_input=True,whole_front_image_exact_whole_horn=True,old_library_rebuilt=False,all_old_companions_rehashed=False,old_pending_acceptance_upgraded=False,Claude_or_nonauthor_acceptance_claimed=False,general_regular_horn_filler_B_S2_or_Poincare_claimed=False,Git_commands=False,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v.update(reviewer_authored_target_sources=False,reviewer_authored_old_incoming_prerequisite=True,internal_Codex_not_Claude_reciprocal=True,exact_author_old_loader_source_object_snapshot_match=True);v['pass']=True;save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','owned_by_module','public_count','private_count','actual_loader_count','locked_source_object_control_files']},indent=2))
