"""NONAUTHOR DS002 exact byte-identical local theorem fresh1/all-owned audit.
No global ray/local-flatness/DeepSeek task completion is claimed.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
B=W.parent
MODS=['ProperRayGeometry']
SOURCES={m:W/(m+'.lean') for m in MODS}
PEERS=[(B/'relative_formal_front_peer','b253b13b3978df385a54794047583f30d37ef1b2ba3b6ecda9af83083ff1203c')]
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,expected=None):
 p=Path(p).resolve(strict=True); h=sha(p)
 assert expected is None or h==expected,('hash',str(p),h,expected)
 assert str(p) not in controls or controls[str(p)]==h
 controls[str(p)]=h
assert read(W/'SOURCE_FREEZE.json')['sources']=={str(p):sha(p) for p in SOURCES.values()}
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
author=Path('/Users/zeng/Lean4D-worktrees/deepseek-2')
authordir=author/'research/git_deepseek/DS-002-proper-ray-geometry'
receipt=author/'coord/milestones/DS-002-PROPER-RAY-GEOMETRY/20261018T115647Z'
for n in ['ProperRayGeometry.lean','TARGET.md','REPORT.md']:pin(authordir/n)
for p in receipt.iterdir():
 if p.is_file():pin(p)
assert sha(authordir/'ProperRayGeometry.lean')=='3404e541d8b999562eeafe038616805837d6e0868de72c963b5c19159f220005'
assert (authordir/'ProperRayGeometry.lean').read_bytes()==SOURCES['ProperRayGeometry'].read_bytes()
assert read(receipt/'verification.json')['all_owned_count']==9
for p in SOURCES.values():
 pin(p);assert not re.search(r'\b(sorry|admit|axiom)\b',p.read_text())
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=False);OBJ.mkdir()
save=lambda n,x:(EV/n).write_text(json.dumps(x,indent=2)+'\n')
cfg=read(PEERS[0][0]/'evidence/environment.json')
paths=list(dict.fromkeys(p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W)))
legacy=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
idx=legacy/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
for n in ['root-acceptance.json','canonical-verification.json','canonical-actual-loader.json','canonical-unchanged-inputs.json']:pin(idx/n)
canonloader=read(idx/'canonical-actual-loader.json');canonhash=read(idx/'canonical-unchanged-inputs.json')
extra={} 
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in MODS)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR DS002 fresh1/all-owned exact finite-point path avoidance only; byte-identical snapshot; selected old peer/native source-main locks; known3 warnings retained; global embedded proper locally-flat rays not supplied',own_prefix_initially_empty=True,target_fallback=False)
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
 assert r.returncode==0 and not re.search(r'error:|sorryAx',text),text[-12000:]
 if out:
  assert len(re.findall(r':\d+:\d+: warning:',text))==3,text
  assert text.count('has been deprecated')==2 and text.count('not explicitly referenced')==1,text
 else:assert 'warning:' not in text,text
 return text
priorreader=EV/'prior-reader.txt'
priorreader.write_text('''import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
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
 if m not in bank:
  assert m.startswith('Mathlib.') and m in canonloader,('unbound extra module',m)
  src=legacy/'stable435/formal/.lake/packages/mathlib'/Path(*m.split('.')).with_suffix('.lean')
  crow=canonloader[m]
  hsrc=canonhash[str(src)]
  if isinstance(hsrc,dict):hsrc=hsrc['sha256']
  pin(src,hsrc);pin(crow['physical_object'],crow['sha256'])
  bank[m]={'source':str(src),'source_sha256':hsrc,'physical_object':crow['physical_object'],'sha256_before':crow['sha256'],'inherited_bank':str(idx/'canonical-actual-loader.json'),'role':'EXTRA_ACCEPTED860_NATIVE_SOURCE_MAIN_NOT_FRESH'}
  extra[m]=bank[m] 
 row=bank[m];physical=str(Path(selected).resolve(strict=True))
 assert physical==row['physical_object'],('changed old selection',m,physical,row['physical_object'])
 pin(physical,row['sha256_before']);pin(row['source'],row['source_sha256'])
 pairs[m]={**row,'selected_object':selected,'old_source_main_snapshot_not_rebuilt_or_newly_accepted':True}
save('inherited-source-object-pairs.json',pairs)
save('extra-accepted860-source-object-pairs.json',extra)
reader=EV/'audit-reader.txt'
reader.write_text('''import ProperRayGeometry
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ProperRayGeometry]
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
#check Freedman4D.exists_joinedIn_convex_compl_finset
#check Freedman4D.exists_path_mem_convex_avoiding_finset
#check Freedman4D.exists_path_mem_ball_avoiding_finset
''')
calibration=EV/'calibration-reader.txt';calibration.write_text((W/'calibration-reader.txt').read_text())
for p in [W/'SOURCE_FREEZE.json',W/'PRE_REVIEW.md',Path(__file__),tool,EV/'environment.json',priorreader,reader,calibration]:pin(p)
save('hashes-before.json',controls)
for m,p in SOURCES.items():run(m,p,OBJ/(m+'.olean'))
audit=run('native-all-owned',reader)
run('nonempty-finite-obstacle-calibration',calibration)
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
v={'status':'NONAUTHOR_LOCAL_THEOREM_AND_KERNEL_PASS_GLOBAL_GEOMETRY_NOT_SUPPLIED',
'finished_utc':datetime.now(timezone.utc).isoformat(),'sources':{str(p):sha(p) for p in SOURCES.values()},
'author_source':str(authordir/'ProperRayGeometry.lean'),
'author_source_sha256':sha(authordir/'ProperRayGeometry.lean'),
'source_order':MODS,'source_lines':sum(len(p.read_text().splitlines()) for p in SOURCES.values()),
'fresh_whole_sources':1,'whole_source_exit_zero':True,'whole_source_zero_diagnostics':False,
'whole_source_warning_count':3,'warnings_accepted_without_modifying_frozen_source':['2 mem_setOf_eq deprecation warnings','1 unused hρ hypothesis warning'],
'audit_readers_zero_warnings':True,'tool_version':version,'all_owned_count':len(decls),'per_module':counts,
'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),
'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),
'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,
'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'hash_controls':len(controls),
'all_old_exact_match_prior_frozen_bank_or_selected_accepted860_native':True,'all_hashes_fixed':True,
'own_prefix_initially_empty':True,'author_target_fallback':False,
'old_dependency_closure_rebuilt':False,'prerequisite_freezes':freezes,
'extra_accepted860_native_modules':list(extra),'extra_native_module_count':len(extra),
'nonempty_finite_obstacle_distinct_endpoint_calibration_checked':True,
'fresh_object_hashes':{m:sha(OBJ/(m+'.olean')) for m in MODS},
'historical_acceptance_limits_unchanged':True,
'reviewer_role':'Codex internal nonauthor of every DS002 theorem; exact immutable copied snapshot; not DeepSeek author driver or Claude peer',
'whole_old_ray_avoidance_proved':False,'path_injectivity_or_local_flatness_proved':False,
'full_DS002_or_S2_or_Poincare_claimed':False,'opposite_engineer_acceptance_claimed':False,
'local_flatness_prose_needs_equality_and_partial_chart_correction':True,
'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','actual_loader_count','extra_native_module_count','hash_controls']},indent=2),flush=True)
