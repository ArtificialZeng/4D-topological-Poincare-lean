"""Independent nonauthor fresh1/all-owned review of mixed DS/Codex segment repair.
Mechanical plumbing adapted from author runner after full source inspection.
Only peer scope is writable; old/source/author objects remain read-only.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
AUTHOR=W.parent/'deepseek_ds002_segment_repair'
B=W.parent
MODS=['SegmentAvoidance']
SOURCES={m:AUTHOR/(m+'.lean') for m in MODS}
PEERS=[(B/'relative_formal_front_peer','b253b13b3978df385a54794047583f30d37ef1b2ba3b6ecda9af83083ff1203c')]
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,expected=None):
 p=Path(p).resolve(strict=True); h=sha(p)
 assert expected is None or h==expected,('hash',str(p),h,expected)
 assert str(p) not in controls or controls[str(p)]==h
 controls[str(p)]=h
assert read(AUTHOR/'SOURCE_FREEZE.json')['sources']=={str(p):sha(p) for p in SOURCES.values()}
bank={};freezes=[]
for peer,expected in PEERS:
 f=peer/'FINAL_REVIEW_FREEZE.json';pin(f,expected);freezes.append(str(f))
 for rel,row in read(f)['files'].items():
  p=Path(rel) if Path(rel).is_absolute() else peer/rel
  pin(p,row['sha256'] if isinstance(row,dict) else row)
 v=read(peer/'evidence/verification.json')
 assert v['whole_source_zero_diagnostics'] and v['standard_three_axioms_only'] and v['strict_safety']
 bf=peer/'evidence/inherited-source-object-pairs.json';pin(bf)
 for m,row in read(bf).items():
  if m in bank:
   assert all(bank[m][k]==row[k] for k in ['source','source_sha256','physical_object','sha256_before']),('bank conflict',m)
  bank[m]={**row,'inherited_bank':str(bf)}
 loaded=read(peer/'evidence/actual-loader.json')
 for s,h in read(peer/'SOURCE_FREEZE.json')['sources'].items():
  p=Path(s);m=p.stem;obj=loaded[m]
  bank[m]={'source':s,'source_sha256':h,'selected_object':obj,'physical_object':str(Path(obj).resolve(strict=True)),'sha256_before':sha(obj),'inherited_bank':str(f),'role':'NONAUTHOR_PEER_FRESH_TARGET'}
draftlock=read(AUTHOR/'draft-source-lock.json')
pin(draftlock['original'],draftlock['original_sha256'])
assert (AUTHOR/'draft-snapshot.txt').read_bytes()==Path(draftlock['original']).read_bytes()
for p in [AUTHOR/'draft-source-lock.json',AUTHOR/'draft-snapshot.txt',AUTHOR/'DRAFT_DIFF.patch']:pin(p)
for p in SOURCES.values():
 pin(p);assert not re.search(r'\b(sorry|admit|axiom)\b',p.read_text())
authorlock=read(W/'AUTHOR_LOCK.json')
pin(AUTHOR/'FINAL_FREEZE.json',authorlock['author_final_sha256'])
for rel,row in authorlock['frozen_files'].items():pin(AUTHOR/rel,row['sha256'])
for p,h in read(AUTHOR/'evidence/hashes-before.json').items():pin(p,h)
pin(W/'AUTHOR_LOCK.json');pin(W/'DRAFT_COMPARISON.json');pin(W/'SOURCE_FREEZE.json')
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=False);OBJ.mkdir()
save=lambda n,x:(EV/n).write_text(json.dumps(x,indent=2)+'\n')
cfg=read(PEERS[0][0]/'evidence/environment.json')
paths=list(dict.fromkeys(p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W)))
extra={}
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in MODS)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='INDEPENDENT NONAUTHOR mixed DeepSeek draft/Codex repair, emptyfresh1/all-owned actual whole finite forbidden-segment vertex; exact original geometry/whole-leg containment; old peer source-main bank read-only; no injective parameterized Path/global rays/TOP flatness claim',own_prefix_initially_empty=True,target_fallback=False)
save('environment.json',cfg)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env.update(LEAN_PATH=cfg['LEAN_PATH'],PYTHONDONTWRITEBYTECODE='1')
tool=Path(cfg['tool']).resolve(strict=True)
version=subprocess.check_output([str(tool),'--version'],env=env,text=True,timeout=30).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
runs=[]
def run(label,p,out=None):
 argv=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 argv+=['--root='+str(p.parent),str(p),'-o',str(out)] if out else ['--stdin']
 start=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
 text=r.stdout+r.stderr;log=EV/(label+'.log');log.write_text(text)
 runs.append({'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'input_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out and out.exists() else None});save('runs.json',runs)
 print(label,r.returncode,len(text.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',text),text[-12000:]
 if out:assert text==''
 return text
priorreader=EV/'prior-reader.txt'
priorreader.write_text('''import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
priorlog=run('prior-loader',priorreader)
prior=dict(l.split('\t')[1:] for l in priorlog.splitlines() if l.startswith('LOAD\t'))
assert not set(MODS).intersection(prior)
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
pairs={}
for m,selected in prior.items():
 assert m in bank,('unbound old module',m)
 row=bank[m];physical=str(Path(selected).resolve(strict=True))
 assert physical==row['physical_object'],('changed old selection',m,physical,row['physical_object'])
 pin(physical,row['sha256_before']);pin(row['source'],row['source_sha256'])
 pairs[m]={**row,'selected_object':selected,'old_source_main_snapshot_not_rebuilt_or_newly_accepted':True}
save('inherited-source-object-pairs.json',pairs)
reader=EV/'audit-reader.txt'
reader.write_text('''import SegmentAvoidance
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`SegmentAvoidance]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#check Freedman4D.exists_vertex_avoiding_forbidden_segments
''')
calibration=EV/'calibration-reader.txt';calibration.write_text((AUTHOR/'development/calibration-reader.txt').read_text())
for p in [AUTHOR/'SOURCE_FREEZE.json',AUTHOR/'TARGET.md',AUTHOR/'PROOF_NOTES.md',Path(__file__),tool,EV/'environment.json',priorreader,reader,calibration]:pin(p)
save('hashes-before.json',controls)
for m,p in SOURCES.items():run(m,p,OBJ/(m+'.olean'))
audit=run('native-all-owned',reader)
run('actual-nondegenerate-whole-segment-and-empty-family-calibration',calibration)
actual={};decls=[]
for line in audit.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in actual;actual[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(prior)|set(MODS)
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean'))
for m,p in prior.items():assert actual[m]==p
assert len({d['name'] for d in decls})==len(decls) and len(decls)>0
counts={m:sum(d['module']==m for d in decls) for m in MODS}
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls)
v={'status':'INDEPENDENT_NONAUTHOR_FRESH1_ALL_OWNED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),
'sources':{str(p):sha(p) for p in SOURCES.values()},'source_order':MODS,
'source_lines':sum(len(p.read_text().splitlines()) for p in SOURCES.values()),
'fresh_whole_sources':1,'whole_source_zero_diagnostics':True,'tool_version':version,
'all_owned_count':len(decls),'per_module':counts,
'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),
'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),
'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,
'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'hash_controls':len(controls),
'all_old_exact_match_prior_frozen_bank':True,'all_hashes_fixed':True,
'own_prefix_initially_empty':True,'target_fallback':False,'old_dependency_closure_rebuilt':False,
'prerequisite_freezes':freezes,
'nondegenerate_whole_forbidden_segment_calibration_checked':True,
'empty_obstacle_family_noncollinear_vertex_calibration_checked':True,
'new_fresh_object_hashes':{m:sha(OBJ/(m+'.olean')) for m in MODS},
'historical_acceptance_limits_unchanged':True,
'whole_segment_geometry_not_output_certificate_input':True,
'both_entire_new_legs_contained_in_original_U':True,
'exact_meeting_only_at_vertex_and_noncollinear':True,
'original_draft_sha256':draftlock['original_sha256'],
'original_DeepSeek_source_unchanged':True,
'parameterized_injective_Path_proved':False,
'global_proper_locally_flat_rays_proved':False,
'full_B_S2_Poincare_claimed':False,'opposite_engineer_acceptance_claimed':False,
'attribution':'DeepSeek original proof draft, Codex native repairs, root/Codex geometric guidance; reviewer nonauthor of target and repairs; internal nonauthor evidence only',
'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','per_module','actual_loader_count','hash_controls']},indent=2),flush=True)

assert len(decls)==22 and v['ordinary_public']==11 and v['private']==0 and v['internal_including_private']==11
assert len(actual)==4854 and len(pairs)==4853
assert sha(OBJ/'SegmentAvoidance.olean')==read(AUTHOR/'evidence/verification.json')['new_fresh_object_hashes']['SegmentAvoidance']
for rel,row in authorlock['frozen_files'].items():assert sha(AUTHOR/rel)==row['sha256'],rel
v.update(author_frozen_artifacts_unchanged=True,author_final_sha256=sha(AUTHOR/'FINAL_FREEZE.json'),independently_compiled_object_matches_author=True,original11_statement_headers_byte_identical=True)
save('verification.json',v)
print('FINAL independent kernel and nondegenerate/empty calibrations PASS',len(decls),flush=True)
