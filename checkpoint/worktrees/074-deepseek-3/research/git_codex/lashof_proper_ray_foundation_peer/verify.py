from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
A=W.parent/'lashof_proper_ray_foundation'
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
B=L/'stable435/formal/.lake/packages/mathlib'
D=L/'stable435/differential-geometry'
T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
M='ProperRay';SRC=A/(M+'.lean');EV=W/'evidence';O=EV/'objects';S=EV/'support-objects'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
assert not EV.exists(),'Never overwrite a formal gate attempt'
freeze=read(W/'SOURCE_FREEZE.json');assert freeze['sources']=={str(SRC):sha(SRC)}
support=freeze['unmodified_support_recompiled_explicitly'];fresh=[*support,M]
EV.mkdir();O.mkdir();S.mkdir();assert not list(O.iterdir())
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert h is None or v==h,('Drift',str(p),v,h)
 assert str(p) not in controls or controls[str(p)]==v
 controls[str(p)]=v
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2)+'\n')
pin(W/'SOURCE_FREEZE.json');pin(W/'SEMANTIC_REVIEW.md')
af=A/'FINAL_FREEZE.json';pin(af,freeze['author_final_sha256'])
for k,r in read(af)['files'].items():
 p=Path(k);pin(p if p.is_absolute() else A/p,r['sha256'] if isinstance(r,dict) else r)
paths=[T.parent.parent/'lib/lean',*sorted((L/'stable435/formal/.lake/packages').glob('*/.lake/build/lib/lean')),D/'.lake/build/lib/lean']
assert all(not (p/(M+'.olean')).exists() for p in paths)
# Open just the three fresh Mathlib module paths while retaining read-only cache aliases.
# Lean resolves a namespace from its first directory, so an incomplete Mathlib directory
# must not silently mask all unaffected imported native objects.
roots=[Path(*m.split('.')[1:]) for m in support if m.startswith('Mathlib.')]
def overlay(src,dst,rel=Path()):
 dst.mkdir(parents=True,exist_ok=True)
 for q in src.iterdir():
  r=rel/q.name;to=dst/q.name
  if q.is_dir() and any(str(x).startswith(str(r)+'/') for x in roots):overlay(q,to,r)
  elif not to.exists() and not to.is_symlink():to.symlink_to(q,target_is_directory=q.is_dir())
overlay(B/'.lake/build/lib/lean/Mathlib',S/'Mathlib')
for m,r in support.items():
 p=Path(r['source']);pin(p,r['source_sha256'])
 out=(S/Path(*m.split('.'))).with_suffix('.olean')
 out.parent.mkdir(parents=True,exist_ok=True)
 assert not out.exists() and not out.is_symlink(),('Fresh support fallback',m)
cfg={'tool':str(T),'cwd':str(W),'LEAN_PATH':':'.join(map(str,[O,S,*paths])),
 'scope':'NONAUTHOR independent fresh ProperRay + four verbatim support sources; native/reference source-main snapshots only; twenty-one historical build provenance NOT_RECONFIRMED; not Claude reciprocal',
 'own_prefix_initially_empty':True,'target_fallback':False,'fresh_support_objects_initially_absent':True,
 'no_flat_or_canonical_contract_import':True,'historical_closure_rebuilt':False,'new_root_or_opposite_acceptance_claimed':False}
save('environment.json',cfg)
baseenv={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
baseenv['PYTHONDONTWRITEBYTECODE']='1'
env=dict(baseenv,LEAN_PATH=cfg['LEAN_PATH'])
version=subprocess.check_output([str(T),'--version'],env=env,text=True,timeout=30).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs=[]
def run(label,p,out=None,root=None,runenv=None,zero=False):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 cmd+=['--root='+str(root or W),str(p),'-o',str(out)] if out else ['--stdin']
 t=time.monotonic();r=subprocess.run(cmd,cwd=root or W,env=runenv or env,
   input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
 text=r.stdout+r.stderr;log=EV/(label+'.log');log.write_text(text)
 runs.append({'label':label,'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t,
  'input_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out and out.exists() else None})
 save('runs.json',runs);print(label,r.returncode,len(text.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',text),text[-12000:]
 if zero:assert not text
 return text
# Use the frozen author's loader as a metadata inventory only, without importing
# any author/development target object; final native loader proves actual selection.
recorded_loader=A/'evidence/actual-loader.json';pin(recorded_loader)
discovered=read(recorded_loader)
assert all(m in discovered for m in fresh)
bankfile=W.parent/'horn_handle_transport_peer/evidence/inherited-source-object-pairs.json';pin(bankfile)
bank=read(bankfile);pairs={};matches=0
for m,p in discovered.items():
 if m in fresh:continue
 physical=Path(p).resolve(strict=True)
 if m in bank:
  r=bank[m];src=Path(r['source'])
  same=(sha(src)==r['source_sha256'] and str(physical)==r['physical_object'] and sha(physical)==r['object_sha256'])
  prov='EXACT_PRIOR_NATIVE_SOURCE_MAIN_SNAPSHOT_MATCH' if same else 'PRIOR_RECORD_NOT_RECONFIRMED_CURRENT_SOURCE_MAIN_LOCKED'
  matches+=same
 else:
  assert '/.lake/build/lib/lean/' in str(physical),('Unknown native source locator',m,str(physical))
  pkg,rel=str(physical).split('/.lake/build/lib/lean/',1)
  src=Path(pkg)/Path(rel).with_suffix('.lean')
  prov='CURRENT_EXISTING_NATIVE_SOURCE_MAIN_SNAPSHOT_ONLY_NOT_PRIOR_ACCEPTANCE'
 pin(src);pin(physical)
 pairs[m]={'source':str(src.resolve()),'source_sha256':sha(src),'selected_discovery_object':p,
   'physical_object':str(physical),'object_sha256':sha(physical),'provenance':prov,
   'prior_bank':str(bankfile) if m in bank else None,'recompiled_in_this_gate':False}
ap=A/'evidence/inherited-source-object-pairs.json';pin(ap);author_pairs=read(ap)
assert set(pairs)==set(author_pairs)
for m,r in pairs.items():
 for k in ['source','source_sha256','physical_object','object_sha256','provenance','prior_bank','recompiled_in_this_gate']:
  assert r[k]==author_pairs[m][k],(m,k)
assert matches==5506 and len(pairs)-matches==21
save('inherited-source-object-pairs.json',pairs)
reader=EV/'AllOwned.input';reader.write_text('''import ProperRay
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let owners : Array Name := #[`ProperRay, `Mathlib.Topology.Category.TopCat.Limits.Konig,
  `Mathlib.CategoryTheory.CofilteredSystem, `Mathlib.Combinatorics.SimpleGraph.Ends.Defs,
  `DifferentialGeometry.Topology.PathConcatenation]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owners.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected fresh declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#print LashofProperRay.exists_proper_ray
#print axioms LashofProperRay.exists_proper_ray
#check LashofProperRay.real_example
''')
for p in [SRC,W/'SOURCE_FREEZE.json',W/'SEMANTIC_REVIEW.md',Path(__file__),T,reader,EV/'environment.json']:pin(p)
save('hashes-before.json',controls)
objects={}
for m,r in support.items():
 out=(S/Path(*m.split('.'))).with_suffix('.olean')
 run('fresh-'+m,Path(r['source']),out=out,root=Path(r['root']),zero=True)
 objects[m]={'path':str(out),'sha256':sha(out),'source':r['source'],'source_sha256':r['source_sha256'],'role':'FRESH_VERBATIM_LIBRARY_SUPPORT_NOT_NEW_AUTHORED_MATH'}
run('fresh-ProperRay',SRC,out=O/(M+'.olean'),root=A,zero=True)
objects[M]={'path':str(O/(M+'.olean')),'sha256':sha(O/(M+'.olean')),'source':str(SRC),'source_sha256':sha(SRC),'role':'NONAUTHOR_FRESH_NEW_TARGET_SOURCE'}
audit=run('native-all-owned-five-modules',reader)
actual={};decls=[]
for line in audit.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in actual;actual[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(discovered)
for m,r in objects.items():assert actual[m]==r['path'] and Path(actual[m]).resolve()==Path(r['path'])
for m,r in pairs.items():assert str(Path(actual[m]).resolve(strict=True))==r['physical_object']
assert decls and len({d['name'] for d in decls})==len(decls)
counts={m:sum(d['module']==m for d in decls) for m in fresh};assert all(counts.values())
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls)
save('namespace-aliases.json',{str(p.relative_to(S)):str(p.resolve()) for p in S.rglob('*') if p.is_symlink()})
v={'status':'NONAUTHOR_INDEPENDENT_FRESH_PROPER_RAY_PLUS4_VERBATIM_SUPPORT_ALL_OWNED_PASS','pass':True,'at':datetime.now(timezone.utc).isoformat(),
 'sources':freeze['sources'],'source_lines':219,'source_order':[M],'tool_version':version,
 'fresh_authored_sources':1,'fresh_verbatim_library_support':4,'fresh_source_diagnostics':0,
 'all_owned_new_source':counts[M],'all_owned_per_module':counts,'all_owned_five_modules':len(decls),
 'public_new_source':sum(d['module']==M and not d['internal'] and not d['private'] for d in decls),
 'private_new_source':sum(d['module']==M and d['private'] for d in decls),
 'internal_including_private_new_source':sum(d['module']==M and d['internal'] for d in decls),
 'std3_only':True,'strict_safety':True,'all_private_generated_included':True,
 'own_prefix_initially_empty':True,'fresh_support_objects_initially_absent':True,'target_fallback':False,
 'author_loader_inventory_read_for_metadata_only':True,'author_or_development_target_object_imported':False,'formal_loader_all_fresh_objects_exact':True,
 'objects':objects,'actual_loader_count':len(actual),'inherited_source_main_pairs':len(pairs),
 'inherited_exact_prior_snapshot_matches':matches,'current_native_pairs_without_exact_prior_match':len(pairs)-matches,
 'inherited_cache_acceptance':'EXACT_SNAPSHOT_MATCH_WHERE_RECORDED; REMAINING_CURRENT_NATIVE_SOURCE_MAIN_LOCK_ONLY_NOT_NEW_ACCEPTANCE',
 'hash_controls':len(controls),'all_hashes_fixed':True,'no_flat_or_canonical_contract_import':True,
 'curve_injectivity_or_local_flatness_or_tubes_claimed':False,'general_B_Lees_S2_claimed':False,
 'old_closure_rebuilt_or_newly_accepted':False,'target_authored_by_reviewer':False,'library_support_verbatim_original_authorship_retained':True,'Codex_internal_nonauthor_review':True,'Claude_or_root_or_opposite_acceptance_claimed':False,
 'Git_operations':False,'runs':runs}
save('verification.json',v);(W/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','all_owned_per_module','actual_loader_count','inherited_source_main_pairs','inherited_exact_prior_snapshot_matches','current_native_pairs_without_exact_prior_match','hash_controls']},indent=2),flush=True)
