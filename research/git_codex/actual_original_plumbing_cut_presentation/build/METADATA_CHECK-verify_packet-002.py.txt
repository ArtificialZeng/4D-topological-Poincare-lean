#!/usr/bin/env python3
import datetime,hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent;work=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
e=read(root/'environment/environment.json');lean=pathlib.Path(e['lean'])
assert sha(lean)=='d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
version=subprocess.check_output([str(lean),'--version'],text=True).strip();assert '4.35.0' in version and 'Release' in version
oldscope=work/'research/git_codex/actual_plumbing_collision_classification';old=read(oldscope/'ARTIFACTS.json')
for d in old['files']:assert sha(work/d['path'])==d['sha256'],d['path']
f=read(root/'TARGET_FREEZE.json');fr=pathlib.Path(f['target_receipt']);fd=read(fr)
assert fd['exit_code']==0 and sha(fr)==f['target_receipt_sha256']
assert sha(pathlib.Path(f['source']))==f['source_sha256']==fd['source_sha256']
assert fd['finished_at']<f['frozen_at'] and f['desired_success_inputs']==[]
success={};attempts=[];fails=[]
for p in sorted((root/'build').glob('*.json')):
 d=read(p)
 if 'command' not in d:continue
 assert d['command'][0]==str(lean) and '-DautoImplicit=false' in d['command'] and '-DmaxHeartbeats=8000000' in d['command']
 assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(pathlib.Path(d['source_snapshot']))
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256'] and sha(root/'environment/environment.json')==d['environment_sha256']
 assert pathlib.Path(d['command'][4])==root/'source'/(d['module']+'.lean') and pathlib.Path(d['command'][-1])==root/'objects'/(d['module']+'.olean')
 if d['module'] not in ['OriginalCutDefinitions','OriginalCutTarget']:assert d['started_at']>f['frozen_at']
 attempts.append(str(p))
 if d['exit_code']:fails.append(str(p));continue
 if sha(root/'source'/(d['module']+'.lean'))==d['source_sha256']:
  assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']
  assert d['timeout_seconds']==240 and d['rss_bound_verified'] and d['peak_rss_bytes']<=d['rss_bound_bytes']==6*1024**3
  success[d['module']]={'receipt':str(p),'receipt_sha256':sha(p),'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256']}
mods={p.stem for p in (root/'source').glob('*.lean')};assert mods==set(success),mods-set(success)
log=pathlib.Path(read(pathlib.Path(success['OriginalCutAudit']['receipt']))['log_path']).read_text()
counts={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)};assert set(counts)==mods and all(counts.values())
total=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1));assert total==sum(counts.values())
records=[line.split('\t') for line in log.splitlines() if line.startswith(('AUDIT\t','AUDIT_CURRENT\t'))];assert len(records)==total
required=['actual_finite_confinement','actual_original_cut_checkpoint','expanded_original_raw_cut_checkpoint','isClosedEmbedding_local_port','isClosedEmbedding_outside_port','cut_to_global_boundary','compact_actual_adjunction']
for n in required:assert any('Poincare4D.ActualPlumbingCutPresentation.'+n+'\t' in line for line in log.splitlines()),n
for marker in ['ORIGINAL_CUT_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','ORIGINAL_CUT_ACTUAL_CONFINEMENT_PORT_GEOMETRY_AND_SURJECTION_PASS','ORIGINAL_CUT_EXACT_FULL_HOMEOMORPHISM_TARGET_OPEN']:assert marker in log
assert 'sorryAx' not in log
source='\n'.join(p.read_text() for p in (root/'source').glob('*.lean'))
assert 'actualOriginalCutPresentationTarget_holds' not in source
assert source.count('ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds X d hd S hS hr hi P hcenters')==1
api=[(work/'research/git_codex/actual_global_plumbing_pasting','PlumbingPastingUniform'),(work/'research/git_codex/actual_global_plumbing_pasting','PlumbingPastingBumps'),(work/'research/git_codex/actual_global_plumbing_compatibility','GlobalPlumbingTarget'),(oldscope,'PlumbingCollisionTarget'),(oldscope,'PlumbingCollisionQuotientTarget')]
bindings=[]
for supplier,m in api:
 sp=supplier/'source'/(m+'.lean');obj=next(pathlib.Path(b)/(m+'.olean') for b in e['LEAN_PATH'].split(':') if (pathlib.Path(b)/(m+'.olean')).is_file())
 matches=[]
 for p in sorted((supplier/'build').glob(m+'-*.json')):
  d=read(p)
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(sp):
   if d.get('olean_sha256'):assert sha(obj)==d['olean_sha256']
   matches.append({'path':str(p),'sha256':sha(p)})
 assert matches,m
 bindings.append({'module':m,'source':{'path':str(sp),'sha256':sha(sp)},'selected_object':{'path':str(obj),'sha256':sha(obj)},'matching_success_receipts':matches})
v={'status':'PASS','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'verifier_sha256':sha(pathlib.Path(__file__)),'official_compiler':{'path':str(lean),'sha256':sha(lean),'version':version},'current_successful_receipts':success,'compiler_attempts_checked':len(attempts),'failure_receipts':fails,'owned_module_count':len(mods),'owned_declaration_count':total,'module_counts':counts,'private_declaration_count':sum(x[-3]=='true' for x in records),'internal_detail_declaration_count':sum(x[-2]=='true' for x in records),'predecessor_entries_preserved':len(old['files']),'predecessor_manifest_sha256':sha(oldscope/'ARTIFACTS.json'),'named_API_bindings':bindings,'max_peak_rss_bytes':max(read(pathlib.Path(x['receipt']))['peak_rss_bytes'] for x in success.values()),'rss_bound_bytes':6*1024**3,'live_rss_cap_enforced':False,'resource_limitation':'Reused working post-exit Darwin getrusage RSS check <=6GiB and enforced 240s timeout; live RSS limit unavailable, no settings or permissions changed','proved':['finite actual operator bound and strict a/2 confinement','literal outside/local/trace definitions and original source membership','finite closed cover and compact local/outside/adjunction spaces','both actual port closed embeddings and pairwise disjointness','actual same-source-point port coherence','canonical continuous surjection to SAME prescribed quotient with both generator laws and ENTIRE original frontier marking','raw original d/S/P checkpoint consumer with G producer once'],'full_frozen_target':'OPEN','remaining_gap_for_frozen_target':'Prove cutToGlobal injective / global-to-local equivalence class decomposition, then a genuine inverse-continuity/homeomorphism proof retaining all existing generator and marking equations','remaining_DAG':['global EqvGen class decomposition across actual local pieces and outside overlaps','injectivity of the actual canonical cutToGlobal','inverse continuity and full adjunction homeomorphism at frozen target','standard signed/port/source/outer-marked model comparison','orientation compatibility, relative port straightening','framing-zero, embedded/framed Whitney disk/DET, move/cancellation, proper product and original theorem'],'desired_success_inputs':[],'no_git_used':True,'no_new_models':True,'no_foreign_writes':True,'new_commit_sha':None}
(root/'build/VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','compiler_attempts_checked','owned_module_count','owned_declaration_count','max_peak_rss_bytes','full_frozen_target','remaining_gap_for_frozen_target']},indent=2))
