"""NONAUTHOR joint fresh3 with compression using this fresh Geometry object."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
G=W.parent/'three_handle_geometry';C=W.parent/'three_handle_compression'
LEGACY=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
VERT=LEGACY/'research/parallel_codex/lashof_vertical_displacement/independent-review'
SOURCES={'ThreeHandleGeometry':G/'ThreeHandleGeometry.lean','ThreeHandleCollarDisplacement':G/'ThreeHandleCollarDisplacement.lean','ThreeHandleCollarCompression':C/'ThreeHandleCollarCompression.lean'}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text());controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);actual=sha(p);assert h is None or actual==h,('drift',str(p));assert str(p) not in controls or controls[str(p)]==actual;controls[str(p)]=actual
def freezecheck(folder):
 manifest=folder/'FINAL_FREEZE.json';pin(manifest);d=read(manifest)
 for name,row in d['files'].items():
  p=Path(name);p=p if p.is_absolute() else folder/p;pin(p,row['sha256'] if isinstance(row,dict) else row)
 return d
GF=freezecheck(G);CF=freezecheck(C)
for m,row in read(W/'SOURCE_FREEZE.json')['targets'].items():pin(row['source'],row['sha256'])
receipt=read(VERT/'root-acceptance.json');assert receipt['status']=='ROOT_ACCEPTED'
pin(VERT/'root-acceptance.json');pin(VERT/'verification.json',receipt['verification_sha256']);pin(VERT/'REPORT.md',receipt['report_sha256'])
vf=read(VERT/'FINAL_REVIEW_FREEZE.json');pin(VERT/'FINAL_REVIEW_FREEZE.json')
for name,h in vf['files'].items():pin(VERT/name,h)
for name,h in vf['fresh_compiler_artifacts'].items():pin(name,h)
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
cfg=read(C/'evidence/environment.json');paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(G) and not Path(p).is_relative_to(C)]
for p in paths:
 for m in SOURCES:assert not (Path(p)/(m+'.olean')).exists(),('author target fallback',p,m)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR joint empty fresh3 actual Side3×Free1 geometry/displacement/compression. Compression consumes same-run independent Geometry; no fullp3.',reviewer_authored_target3=False,reviewer_authored_generic_vertical_dependency=True)
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
TOOL=Path(cfg['tool']);env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env.update(LEAN_PATH=cfg['LEAN_PATH'],PYTHONDONTWRITEBYTECODE='1');runs=[]
def run(label,body=None,source=None,target=None):
 argv=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=4000000'];argv+=['--root='+str(source.parent),str(source),'-o',str(target)] if source else ['--stdin'];t=time.monotonic();start=datetime.now(timezone.utc).isoformat()
 p=subprocess.run(argv,cwd=W,env=env,input=body,text=True,capture_output=True,timeout=300);log=OUT/(label+'.log');log.write_text(p.stdout+p.stderr)
 runs.append(dict(argv=argv,started_utc=start,seconds=time.monotonic()-t,exit_code=p.returncode,log=str(log),log_sha256=sha(log)));(OUT/'runs.json').write_text(json.dumps(runs,indent=2)+'\n')
 assert p.returncode==0,(label,p.returncode,(p.stdout+p.stderr)[-3000:])
 if source:assert p.stdout+p.stderr=='',('source diagnostics',label)
 return p.stdout
reader='''import LashofHandleContract
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic
import VerticalDisplacement
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
loads=lambda s:dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
(OUT/'PriorLoader.input').write_text(reader);prior=loads(run('prior-loader',reader));assert not set(SOURCES).intersection(prior)
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
assert not any(m.startswith('TwoHandle') or m in ['SampleCollarRegions','NormalizedHandleExtension','FiniteGridHandleAssembly'] for m in prior)
for m in ['VerticalDisplacement','CompactTranslationEscape']:assert Path(prior[m]).resolve()==(VERT/'evidence/objects'/(m+'.olean')).resolve()
expected={}
for m,row in read(G/'evidence/old-object-lock.json').items():expected[m]=dict(physical_object=row['physical_object'],object_sha256=row['sha256_before'],manifest=str(G/'evidence/old-object-lock.json'))
pairsC=read(C/'evidence/inherited-source-object-pairs.json')
for m,row in pairsC.items():
 if m in SOURCES:continue
 if m in expected:assert expected[m]['object_sha256']==row['object_sha256'],('prior bank difference',m)
 expected[m]=dict(row,manifest=str(C/'evidence/inherited-source-object-pairs.json'))
direct=read(G/'evidence/direct-source-object-provenance.json');direct.update(read(C/'evidence/direct-source-object-provenance.json'))
old={};toolroot=TOOL.parent.parent
for m,p in prior.items():
 row=expected[m];physical=Path(p).resolve(strict=True);assert physical==Path(row['physical_object']).resolve() and sha(physical)==row['object_sha256'],('old selection/hash differs',m)
 source=Path(row['source']) if 'source' in row else (Path(direct[m]['source']) if m in direct and 'source' in direct[m] else None)
 if source is None:
  rel=m.replace('.','/')+'.lean';candidates=[];tag='/.lake/build/lib/lean/'
  if tag in str(physical):candidates.append(Path(str(physical).split(tag)[0])/rel)
  if physical.is_relative_to(toolroot/'lib/lean'):candidates += [toolroot/'src/lean'/rel,toolroot/'src/lean/lake'/rel]
  source=next((q for q in candidates if q.is_file()),None)
 assert source is not None,('missing native source snapshot',m,p)
 expected_source=row.get('source_sha256',direct.get(m,{}).get('source_sha256'));pin(source,expected_source);pin(physical,row['object_sha256'])
 old[m]=dict(source=str(source),source_sha256=sha(source),selected_object=p,physical_object=str(physical),object_sha256_before=sha(physical),provenance=row['manifest'],source_role='exact prior source/cache snapshot; not a new complete semantic audit')
(OUT/'old-source-object-lock.json').write_text(json.dumps(old,indent=2)+'\n')
for p in [TOOL,W/'SOURCE_FREEZE.json',W/'SEMANTIC_REVIEW.md',W/'verify.py',OUT/'environment.json']:pin(p)
(OUT/'hashes-before.json').write_text(json.dumps(controls,indent=2)+'\n')
for m,source in SOURCES.items():
 if m=='ThreeHandleCollarCompression':
  check='''import ThreeHandleGeometry
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
  deps=loads(run('pre-compression-loader',check));assert deps['ThreeHandleGeometry']==str(OBJ/'ThreeHandleGeometry.olean');assert not any(m.startswith('TwoHandle') for m in deps)
  (OUT/'pre-compression-loader.json').write_text(json.dumps(deps,indent=2)+'\n')
 run(m,source=source,target=OBJ/(m+'.olean'))
audit=''.join('import '+m+'\n' for m in SOURCES)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ThreeHandleGeometry, `ThreeHandleCollarDisplacement, `ThreeHandleCollarCompression]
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
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check LashofThreeHandleGeometry.finrank_space
#check LashofThreeHandleGeometry.collarCoordinates
#check LashofThreeHandleGeometry.axisPolar
#check LashofThreeHandleGeometry.fiberChart
#check LashofThreeHandleGeometry.exists_collar_displacement
#check LashofThreeHandleCompression.exists_collar_compression
#check LashofThreeHandleCompression.collar_compression_nonvacuity
'''
(OUT/'AllOwned.input').write_text(audit);output=run('all-owned',audit);actual=loads(output);rows=[l.split('\t')[1:] for l in output.splitlines() if l.startswith('DECL\t')]
assert set(actual)==set(prior)|set(SOURCES)
for m in SOURCES:assert actual[m]==str(OBJ/(m+'.olean')) and any(row[0]==m for row in rows),('target loader',m)
for m,row in old.items():
 assert actual[m]==row['selected_object'];assert sha(row['physical_object'])==row['object_sha256_before'];assert sha(row['source'])==row['source_sha256'];row['object_sha256_after']=sha(row['physical_object'])
for path,digest in controls.items():assert sha(path)==digest,('source/cache/control drift',path)
freezecheck(G);freezecheck(C)
(OUT/'old-source-object-lock.json').write_text(json.dumps(old,indent=2)+'\n');(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in controls},indent=2)+'\n');(OUT/'actual-loader.json').write_text(json.dumps(actual,indent=2)+'\n');(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n')
v=dict(status='NONAUTHOR_JOINT_FRESH3_ALL_OWNED_PASS',pass_=True,reviewer_authored_targets=False,reviewer_authored_generic_vertical_prerequisite=True,
 sources={m:dict(source=str(p),sha256=sha(p),lines=len(p.read_text().splitlines())) for m,p in SOURCES.items()},fresh_whole_sources=3,whole_source_zero_diagnostics=True,
 all_owned_count=len(rows),all_owned_by_module={m:sum(r[0]==m for r in rows) for m in SOURCES},public_count=sum(r[2]=='false' and r[3]=='false' for r in rows),private_count=sum(r[3]=='true' for r in rows),
 standard_three_axioms_only=True,strict_safety=True,private_generated_included=True,tool_version=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),
 actual_loader_count=len(actual),old_source_main_object_pairs=len(old),locked_source_object_control_files=len(controls),all_hashes_fixed=True,compression_loads_current_fresh_peer_geometry=True,
 author_target_fallback=False,old_dependency_closure_rebuilt=False,all_old_companions_rehashed=False,p2_target_objects_loaded=False,opposite_claude_acceptance_claimed=False,
 full_p3_B_S2_Poincare_claimed=False,git_operations=False,finished_utc=datetime.now(timezone.utc).isoformat())
v['pass']=v.pop('pass_');(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','pass','all_owned_count','all_owned_by_module','public_count','private_count','actual_loader_count','locked_source_object_control_files']},indent=2))
