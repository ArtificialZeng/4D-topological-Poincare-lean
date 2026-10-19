"""NONAUTHOR empty-fresh1/all-owned audit; exact independent prerequisite banks reused.
Independent kernel audit; scoped semantic review is recorded separately.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
B=W.parent
MODS=['DerivedCellProtectedAdjoining']
AUTHOR=B/'derived_cell_protected_adjoining'
SOURCES={m:AUTHOR/(m+'.lean') for m in MODS}
PEERS=[(B/'lashof_norm_chart_bridge_peer','ed7c434aee01583156652924ab2706a140bb3b056cef6746509db915a191bdc7'),(B/'open_chart_handle_transfer_peer','46cb0f71087aef60c2001cc22fc3b2370fcac6b0dc916f7d5ce6383296949086')]
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,expected=None):
 p=Path(p).resolve(strict=True); h=sha(p)
 assert expected is None or h==expected,('hash',str(p),h,expected)
 assert str(p) not in controls or controls[str(p)]==h
 controls[str(p)]=h
af=AUTHOR/'FINAL_FREEZE.json';pin(af,'2b07e8f9a695477401f96d1f4eb9663078c836973f4792f14482f9c6ead0741f')
for rel,row in read(af)['files'].items():
 p=Path(rel) if Path(rel).is_absolute() else AUTHOR/rel
 pin(p,row['sha256'] if isinstance(row,dict) else row)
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
for p in SOURCES.values():
 pin(p);assert not re.search(r'\b(sorry|admit|axiom)\b',p.read_text())
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=False);OBJ.mkdir()
save=lambda n,x:(EV/n).write_text(json.dumps(x,indent=2)+'\n')
cfg=read(W/'development/environment.json')
paths=list(dict.fromkeys(p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W)))
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in MODS)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR fresh1 all-owned actual derived-cell original ambient protected/horn producer; exact norm3/openchart2 independent prior objects; original global actual horn front explicit, not S2/formal-front realization',own_prefix_initially_empty=True,target_fallback=False)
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
priorreader.write_text('''import DerivedChartNormBridge
import ChartProtectedHornAdjoining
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
reader.write_text('''import DerivedCellProtectedAdjoining
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`DerivedCellProtectedAdjoining]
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
#print LashofDerivedCellAdjoining.exists_chart_and_lifts
#print LashofDerivedCellAdjoining.exists_original_horn_extension
#print LashofDerivedCellAdjoining.index_three
''')
calibration=EV/'nonvacuity-reader.txt';calibration.write_text((W/'development/nonvacuity-reader.txt').read_text())
for p in [W/'SOURCE_FREEZE.json',W/'TARGET.md',W/'PROOF_NOTES.md',Path(__file__),tool,EV/'environment.json',priorreader,reader,calibration]:pin(p)
save('hashes-before.json',controls)
for m,p in SOURCES.items():run(m,p,OBJ/(m+'.olean'))
audit=run('native-all-owned',reader)
run('actual-identity-nonempty-calibration',calibration)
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
v={'status':'NONAUTHOR_FRESH1_ALL_OWNED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':{str(p):sha(p) for p in SOURCES.values()},'source_order':MODS,'source_lines':sum(len(p.read_text().splitlines()) for p in SOURCES.values()),'fresh_whole_sources':1,'whole_source_zero_diagnostics':True,'tool_version':version,'all_owned_count':len(decls),'per_module':counts,'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'hash_controls':len(controls),'all_old_exact_match_prior_frozen_bank':True,'all_hashes_fixed':True,'own_prefix_initially_empty':True,'target_fallback':False,'old_dependency_closure_rebuilt':False,'prerequisite_freezes':freezes,'norm3_openchart2_from_nonauthor_peer_objects':True,'actual_original_identity_families_nonempty_domain_calibration_checked':True,'calibration_geometric_selection_premises_still_explicit':True,'new_fresh_object_hashes':{m:sha(OBJ/(m+'.olean')) for m in MODS},'historical_acceptance_limits_unchanged':True,'global_actual_front_is_explicit_input_not_formal_seed_output':True,'full_B_S2_Poincare_claimed':False,'opposite_engineer_acceptance_claimed':False,'reviewer_role':'root nonauthor of new derived-cell source; contributor to earlier dependencies; exact independent prior source/main pairs reused; not reciprocal external acceptance','runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','per_module','actual_loader_count','hash_controls']},indent=2),flush=True)
