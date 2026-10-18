"""Independent NONAUTHOR fresh1/all-owned polygonal corner review.
Inspected mechanical plumbing adapted from frozen author verifier.
All output stays in this peer scope; immutable source and old bank read-only.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
AUTHOR=W.parent/'polygonal_corner_straightening'
B=W.parent
MODS=['PolygonalCorner']
SOURCES={m:AUTHOR/(m+'.lean') for m in MODS}
PEER=B/'relative_formal_front_peer'
PEER_FINAL='b253b13b3978df385a54794047583f30d37ef1b2ba3b6ecda9af83083ff1203c'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,expected=None):
 p=Path(p).resolve(strict=True);h=sha(p)
 assert expected is None or h==expected,('hash',str(p),h,expected)
 assert str(p) not in controls or controls[str(p)]==h
 controls[str(p)]=h
sf=read(AUTHOR/'SOURCE_FREEZE.json')
assert sf['sources']=={str(p):sha(p) for p in SOURCES.values()}
pf=PEER/'FINAL_REVIEW_FREEZE.json';pin(pf,PEER_FINAL)
for rel,row in read(pf)['files'].items():
 p=Path(rel) if Path(rel).is_absolute() else PEER/rel
 pin(p,row['sha256'] if isinstance(row,dict) else row)
pv=read(PEER/'evidence/verification.json')
assert pv['whole_source_zero_diagnostics'] and pv['standard_three_axioms_only'] and pv['strict_safety']
bankfile=PEER/'evidence/inherited-source-object-pairs.json';pin(bankfile)
bank=read(bankfile)
for p in SOURCES.values():
 pin(p);assert not re.search(r'\b(sorry|admit|axiom)\b',p.read_text())
authorlock=read(W/'AUTHOR_LOCK.json')
pin(AUTHOR/'FINAL_FREEZE.json',authorlock['author_final_sha256'])
for rel,row in authorlock['files'].items():pin(AUTHOR/rel,row['sha256'] if isinstance(row,dict) else row)
for p,h in read(AUTHOR/'evidence/hashes-before.json').items():pin(p,h)
pin(W/'AUTHOR_LOCK.json');pin(W/'SOURCE_FREEZE.json')
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=False);OBJ.mkdir()
save=lambda n,x:(EV/n).write_text(json.dumps(x,indent=2)+'\n')
cfg=read(PEER/'evidence/environment.json')
paths=list(dict.fromkeys(p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W)))
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in MODS)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='INDEPENDENT NONAUTHOR exact arbitrary-pair ambient corner and original finite-arc pair; emptyfresh1/all-owned; old native source-main bank reused read-only; no global ray/tube or existing-frame matching claim',own_prefix_initially_empty=True,target_fallback=False,research_proof_prerequisites_used=[],old_native_dependencies_reused_read_only=True)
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
 txt=r.stdout+r.stderr;log=EV/(label+'.log');log.write_text(txt)
 runs.append({'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'input_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out and out.exists() else None});save('runs.json',runs)
 print(label,r.returncode,len(txt.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',txt),txt[-12000:]
 if out:assert txt==''
 return txt
imports='\n'.join(l for p in SOURCES.values() for l in p.read_text().splitlines() if l.startswith('import '))
priorreader=EV/'prior-reader.txt'
priorreader.write_text(imports+'''\nimport Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
priorlog=run('prior-loader',priorreader)
prior=dict(l.split('\t')[1:] for l in priorlog.splitlines() if l.startswith('LOAD\t'))
assert not set(MODS).intersection(prior)
# This producer imports no flat/canonical research contract or actual-family proof.
assert not any(m=='LashofHandleContract' or m.endswith('.LashofHandleContract') or m.startswith('Poincare4D.') for m in prior)
pairs={}
for m,selected in prior.items():
 assert m in bank,('unbound old module',m)
 row=bank[m];physical=str(Path(selected).resolve(strict=True))
 assert physical==row['physical_object'],('changed old selection',m,physical,row['physical_object'])
 pin(physical,row['sha256_before']);pin(row['source'],row['source_sha256'])
 pairs[m]={**row,'selected_object':selected,'old_source_main_snapshot_not_rebuilt_or_newly_accepted':True,'used_bank':str(bankfile)}
save('inherited-source-object-pairs.json',pairs)
reader=EV/'audit-reader.txt'
reader.write_text('''import PolygonalCorner
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`PolygonalCorner]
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
#check LashofPolygonalCorner.exists_corner_straightening
#check LashofPolygonalCorner.exists_translated_corner
#check LashofPolygonalCorner.exists_corner_arc_chart
''')
calibration=EV/'calibration-reader.txt';calibration.write_text((AUTHOR/'development/calibration-reader.txt').read_text())
for p in [AUTHOR/'SOURCE_FREEZE.json',AUTHOR/'TARGET.md',AUTHOR/'PROOF_NOTES.md',Path(__file__),tool,EV/'environment.json',priorreader,reader,calibration]:pin(p)
save('hashes-before.json',controls)
for m,p in SOURCES.items():run(m,p,OBJ/(m+'.olean'))
audit=run('native-all-owned',reader)
run('nonidentity-independent-corner-and-original-translated-arc-calibration',calibration)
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
save('fresh-source-object-pairs.json',{m:{'source':str(p),'source_sha256':sha(p),'selected_object':actual[m],'physical_object':str(Path(actual[m]).resolve()),'object_sha256':sha(actual[m]),'role':'INDEPENDENT_NONAUTHOR_EMPTY_FRESH_TARGET'} for m,p in SOURCES.items()})
v={'status':'INDEPENDENT_NONAUTHOR_FRESH1_ALL_OWNED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),
'sources':{str(p):sha(p) for p in SOURCES.values()},'source_order':MODS,'source_lines':sum(len(p.read_text().splitlines()) for p in SOURCES.values()),
'fresh_whole_sources':1,'whole_source_zero_diagnostics':True,'tool_version':version,
'all_owned_count':len(decls),'per_module':counts,
'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),
'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,
'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'hash_controls':len(controls),'all_old_exact_match_prior_frozen_bank':True,'all_hashes_fixed':True,
'own_prefix_initially_empty':True,'target_fallback':False,'old_dependency_closure_rebuilt':False,
'old_native_cache_bank':str(bankfile),'old_native_cache_bank_frozen_by':str(pf),'research_proof_prerequisites_used':[],
'nonidentity_standard_independent_corner_calibration_checked':True,'nonzero_original_vertex_finite_arc_calibration_checked':True,
'new_fresh_object_hashes':{m:sha(OBJ/(m+'.olean')) for m in MODS},
'historical_acceptance_limits_unchanged':True,'arbitrary_independent_pair_linear_extension_constructed':True,
'exact_whole_ray_union_and_original_closed_arc_pair':True,'relative_selected_B_negative_halfspace_only':True,
'concurrent_DS_elementary_shear_overlap_acknowledged_not_counted_as_distinct_sequence':True,
'arbitrary_existing_incoming_frame_matching_proved':False,'prescribed_compact_support_or_corridor_proved':False,
'global_proper_locally_flat_ray_or_normal_tube_proved':False,'full_B_S2_Poincare_claimed':False,
'opposite_engineer_or_root_acceptance_claimed':False,'reviewer_role':'Internal Codex nonauthor of target; native bank read-only, earlier derivative reviewer role disclosed; no old acceptance upgrade',
'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','ordinary_public','internal_including_private','actual_loader_count','hash_controls']},indent=2),flush=True)

assert len(decls)==26 and v['ordinary_public']==18 and v['private']==0 and v['internal_including_private']==8
assert len(actual)==4847 and len(pairs)==4846
assert any(d['name']=='Homeomorph.mk.congr_simp' for d in decls)
assert sha(OBJ/'PolygonalCorner.olean')==read(AUTHOR/'evidence/verification.json')['new_fresh_object_hashes']['PolygonalCorner']
for rel,row in authorlock['files'].items():assert sha(AUTHOR/rel)==(row['sha256'] if isinstance(row,dict) else row),rel
v.update(author33_unchanged=True,author_final_sha256=sha(AUTHOR/'FINAL_FREEZE.json'),independently_compiled_object_matches_author=True,whole_original_arc_and_translated_pair_semantically_reviewed=True)
save('verification.json',v)
print('FINAL independent kernel/translated and nonidentity calibrations PASS',len(decls),flush=True)
