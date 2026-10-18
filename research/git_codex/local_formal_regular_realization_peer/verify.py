"""Independent nonauthor fresh2; exact fixed-fibre and actual original-puncture targets only.
Old source/main pairs and compiler companions reused read-only, not rebuilt or newly accepted.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent;B=W.parent
A=B/'local_formal_regular_realization'
P=B/'parametric_manifold_embedding_peer'
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
C=L/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
MODS=['LocalFormalRegularRealization','ActualPunctureLocalRegular']
SOURCES={m:A/(m+'.lean') for m in MODS}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert h is None or v==h,('hash drift',str(p))
 assert str(p) not in controls or controls[str(p)]==v
 controls[str(p)]=v

def freeze(p,expected):
 pin(p,expected)
 for rel,row in read(p)['files'].items():pin(p.parent/rel,row['sha256'] if isinstance(row,dict) else row)

freeze(P/'FINAL_REVIEW_FREEZE.json','d847faa3e7d264df1c200182930f8733e17ac8e111832fe99dd66400a352a1c4')
freeze(A/'FINAL_FREEZE.json','cb43420454678338e2886a34da6a20d7b65cb2ebc0d0a21a43553810b3429df0')
assert len(read(A/'FINAL_FREEZE.json')['files'])==46
pin(A/'evidence/verification.json','4907c0d9b1ac257b81978e16dd023742c4562c0a8a1eb52c56a67a6df8087a3c')
receipt=read(C/'root-acceptance.json');assert receipt['status']=='ROOT_ACCEPTED'
pin(C/'root-acceptance.json');pin(C/'canonical-verification.json',receipt['canonical_verification_sha256'])
for n in ['canonical-actual-loader.json','canonical-unchanged-inputs.json']:pin(C/n)
canonical=read(C/'canonical-actual-loader.json');frozenhashes=read(C/'canonical-unchanged-inputs.json')
bank=read(P/'evidence/inherited-source-object-pairs.json')
for src,digest in read(P/'SOURCE_FREEZE.json')['sources'].items():
 m=Path(src).stem;obj=Path(read(P/'evidence/actual-loader.json')[m]).resolve()
 bank[m]={'source':src,'source_sha256':digest,'physical_object':str(obj),'sha256_before':sha(obj),'role':'DISTINCT_NONAUTHOR_PARAMETRIC_PEER_TARGET'}
prepared=read(A/'evidence/accepted-import-source-main-bank.json')
assert not set(prepared).intersection(MODS)
accepted={};added={}
for m,r in prepared.items():
 if m in bank:
  old=bank[m]
  for k in ['source','source_sha256','physical_object','sha256_before']:assert r[k]==old[k],(m,k)
  role='EXACT_DISTINCT_PEER_SOURCE_MAIN_BANK'
 else:
  assert m in canonical,m
  old=canonical[m]
  assert r['physical_object']==old['physical_object'] and r['sha256_before']==old['sha256'],m
  assert frozenhashes[r['source']]==r['source_sha256'],m
  role='REUSED_ACCEPTED860_CANONICAL_SOURCE_MAIN_NOT_FRESH'
  added[m]=r
 pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['sha256_before'])
 accepted[m]={**r,'role':role}
assert read(A/'SOURCE_FREEZE.json')['sources']=={str(p):sha(p) for p in SOURCES.values()}
for p in SOURCES.values():
 pin(p);assert not re.search(r'\b(sorry|admit|axiom)\b',p.read_text())
EV=W/'evidence';OBJ=EV/'objects';OVER=A/'evidence/accepted-objects'
EV.mkdir(exist_ok=False);OBJ.mkdir();assert OVER.is_dir()
assert all(not (OVER/(m+'.olean')).exists() for m in MODS)
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2)+'\n')
links=read(A/'evidence/namespace-overlay.json')
assert len(links)==39276
for rel,r in links.items():
 link=A/rel
 assert link.is_symlink() and str(link.resolve(strict=True))==r['target'],rel
 pin(r['target'],r['sha256'])
for m,r in accepted.items():
 dst=OVER/Path(m.replace('.','/')).with_suffix('.olean')
 assert dst.is_symlink() and str(dst.resolve(strict=True))==r['physical_object'],m
 r['selected_object']=str(dst)
save('namespace-overlay.json',{'read_only_overlay':str(OVER),'manifest':str(A/'evidence/namespace-overlay.json'),'manifest_sha256':sha(A/'evidence/namespace-overlay.json'),'namespace_link_count':len(links),'new_links_created':0,'author_target_objects_excluded':True})
save('accepted-import-source-main-bank.json',accepted)
save('additional-canonical-source-main-pairs.json',added)
cfg=read(P/'evidence/environment.json')
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),str(OVER)]),
 scope='INDEPENDENT NONAUTHOR fresh2 actual fixed-fibre and original-puncture local TOTAL RF; reuse exact old source/main and companion snapshots; no moving-base/relative/global realization or old closure reacceptance',
 own_prefix_initially_empty=True,target_fallback=False)
save('environment.json',cfg)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=cfg['LEAN_PATH'];env['PYTHONDONTWRITEBYTECODE']='1'
tool=Path(cfg['tool']).resolve();pin(tool)
version=subprocess.check_output([str(tool),'--version'],env=env,text=True,timeout=30).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs=[]
def run(label,p,out=None):
 argv=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 argv+=['--root='+str(A),str(p),'-o',str(out)] if out else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
 s=r.stdout+r.stderr;log=EV/(label+'.log');log.write_text(s)
 runs.append({'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-t,'input_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out and out.exists() else None})
 save('runs.json',runs);print(label,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-12000:]
 if out:assert s==''
 return s
prior=EV/'prior-reader.txt'
prior.write_text('''import Poincare4D.Freedman.Smoothing.OpenImmersion.ActualLocalImmersion
import ParametricManifoldEmbedding
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
plog=run('prior-loader',prior)
old=dict(l.split('\t')[1:] for l in plog.splitlines() if l.startswith('LOAD\t'))
assert not set(old).intersection(MODS)
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in old)
for m,selected in old.items():
 assert m in accepted,m
 assert selected==accepted[m]['selected_object'],m
 assert str(Path(selected).resolve())==accepted[m]['physical_object'],m
save('inherited-source-object-pairs.json',{m:accepted[m] for m in old})
reader=EV/'audit-reader.txt'
reader.write_text(''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`LocalFormalRegularRealization,`ActualPunctureLocalRegular]
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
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
#print LocalFormalRegularRealization.exists_uniform_local_regular_family
#print LocalFormalRegularRealization.exists_uniform_local_regular_of_formal_germ
#print LocalFormalRegularRealization.exists_actual_puncture_local_regular
#print axioms LocalFormalRegularRealization.exists_actual_puncture_local_regular
''')
for p in [A/'SOURCE_FREEZE.json',A/'TARGET.md',A/'PROOF_NOTES.md',W/'SOURCE_FREEZE.json',W/'SEMANTIC_REVIEW.md',Path(__file__),EV/'environment.json',EV/'namespace-overlay.json',EV/'accepted-import-source-main-bank.json',EV/'additional-canonical-source-main-pairs.json',prior,reader]:pin(p)
save('hashes-before.json',controls)
for m,p in SOURCES.items():run(m,p,OBJ/(m+'.olean'))
out=run('native-all-owned',reader);actual={};decls=[]
for line in out.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in actual;actual[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(old)|set(MODS)
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean'))
for m,p in old.items():assert actual[m]==p
assert len({r['name'] for r in decls})==len(decls)
counts={m:sum(r['module']==m for r in decls) for m in MODS};assert all(counts.values())
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
for relative,r in links.items():
 p=A/relative;assert p.is_symlink() and str(p.resolve())==r['target'] and sha(p)==r['sha256']
save('actual-loader.json',actual);save('all-owned.json',decls)
v={'status':'INDEPENDENT_NONAUTHOR_FRESH2_ALL_OWNED_PASS','target_author_role':False,'author_final_sha256':sha(A/'FINAL_FREEZE.json'),'author_verification_sha256':sha(A/'evidence/verification.json'),'author_frozen_regular_artifacts_checked':46,'root_acceptance':False,'finished_utc':datetime.now(timezone.utc).isoformat(),'tool_version':version,
 'sources':{str(p):sha(p) for p in SOURCES.values()},'source_order':MODS,'source_lines':sum(len(p.read_text().splitlines()) for p in SOURCES.values()),
 'fresh_whole_sources':2,'whole_source_zero_diagnostics':True,'all_owned_count':len(decls),'per_module':counts,
 'ordinary_public':sum(not r['internal'] and not r['private'] for r in decls),'private':sum(r['private'] for r in decls),'internal_including_private':sum(r['internal'] for r in decls),
 'all_private_generated_included':True,'standard_three_axioms_only':True,'strict_safety':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(old),
 'prior_distinct_peer_source_main_pairs_used':sum(m in bank for m in old),'additional_accepted860_pairs_used':sum(m in added for m in old),
 'source_import_closure_extra_candidate_count':len(added),'source_import_closed_overlay_main_count':len(accepted),'namespace_link_count':len(links),
 'hash_controls':len(controls),'all_hashes_fixed':True,'all_namespace_links_fixed':True,'own_prefix_initially_empty':True,'target_fallback':False,
 'old_library_sources_rebuilt':False,'old_all_owned_census_repeated':False,'old_companions_historical_snapshot_status_not_upgraded':True,
 'single_flat_contract_identity':True,'same_original_formal_source_and_values':True,'actual_puncture_formal_representative_produced':True,
 'global_actual_RF_front_input':False,'relative_old_family_agreement_produced':False,'full_varying_base_formal_germ_realized':False,'full_TheoremA_B_S2_claimed':False,
 'historical_sample_flat_opposite_acceptance_limits_unchanged':True,'opposite_engineer_acceptance_claimed':False,'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','per_module','actual_loader_count','hash_controls','additional_accepted860_pairs_used','namespace_link_count']},indent=2),flush=True)
