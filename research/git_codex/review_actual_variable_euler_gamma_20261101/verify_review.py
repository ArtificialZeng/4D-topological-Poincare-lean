#!/usr/bin/env python3
"""Read-only independent bounded review bindings; writes only this review scope."""
from pathlib import Path
import hashlib,json,re,subprocess,datetime
review=Path(__file__).resolve().parent
base=review.parent
repo=base.parents[1]
h=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
sha=lambda b:hashlib.sha256(b).hexdigest()
packages=[
 ('actual_same_g_variable_push_off_collisions','76c4ea2761a2bc7b9e7ec84dda3b8b89cbc015fe',6),
 ('actual_same_g_variable_field_euler','7a55ec8823384e8d4db6d3843203943a028d45fa',7),
 ('actual_boundary_integer_degree_bridge','283eb6632a0a7ac8e0b8591c18a3c7bf3f05b5b6',4),
 ('actual_prescribed_gamma_complement_homotopy','f9348f9f58e6564ea37a7b433a282fc923b521a2',4),
 ('actual_relative_finite_normal_regularization','818c3231085fed1e19709e2bafe544844d2fa629',6)]
official='/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
rows=[];providers=[];caches=[];legacy=[];all_source_rows=[];checked_receipts=set()
def first_obj(env,module):
 frag=module.replace('.','/')+'.olean'
 return next((Path(d)/frag for d in env['LEAN_PATH'].split(':') if (Path(d)/frag).exists()),None)
def check_provider(entry,env,pkg):
 obj=Path(entry['effective_object']);m=entry['module'];src=Path(entry['source'])
 assert h(src)==entry['source_sha256'],('provider source',pkg,m)
 assert h(obj)==entry['object_sha256'],('provider object',pkg,m)
 assert first_obj(env,m)==obj,('effective provider',pkg,m)
 out=dict(package=pkg,module=m,source=str(src),source_sha256=h(src),effective_object=str(obj),object_sha256=h(obj),independent_semantic_acceptance=False)
 if entry.get('receipt'):
  rp=Path(entry['receipt']);d=json.loads(rp.read_text());assert d['exit_code']==0,(pkg,m)
  assert h(src)==d['source_sha256']==d['source_sha256_after']==h(d['source_snapshot'])==d['source_snapshot_sha256'],('provider source receipt',pkg,m)
  assert h(d['log_path'])==d['log_sha256'],('provider log',pkg,m)
  assert h(obj)==d['olean_sha256']==h(d['olean_path']),('provider receipt object',pkg,m)
  out.update(receipt=str(rp),receipt_sha256=h(rp),scope='EXISTING_SOURCE_BOUND_DEPENDENCY_ONLY')
 else:out['scope']='OFFICIAL_PREBUILT_SOURCE_AND_OBJECT_PIN_ONLY_NO_NEW_COMPILE_RECEIPT'
 return out
for scope,commit,nfinal in packages:
 root=base/scope;v=json.loads((root/'VERIFICATION.json').read_text());envp=root/'environment/environment.json';env=json.loads(envp.read_text());paths=env['LEAN_PATH'].split(':')
 assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
 assert env['lean']==official
 accepted=[]
 assert len(v['final_modules'])==nfinal
 for entry in v['final_modules']:
  m=entry['module'];s=root/'source'/(m+'.lean');rp=Path(entry['receipt']);d=json.loads(rp.read_text());obj=first_obj(env,m);log=Path(d['log_path']).read_text()
  assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out'),(scope,m)
  assert h(s)==entry['source_sha256']==d['source_sha256']==d['source_sha256_after']==h(d['source_snapshot'])==d['source_snapshot_sha256'],(scope,m,'source binding')
  assert h(d['log_path'])==d['log_sha256']==entry['log_sha256'],(scope,m,'log')
  assert h(envp)==d['environment_sha256']==d['environment_sha256_after']==h(d['environment_snapshot']),(scope,m,'environment')
  assert h(root/'environment/build.py')==d['wrapper_sha256'],(scope,m,'wrapper')
  assert obj and h(obj)==d['olean_sha256']==entry['object_sha256']==h(d['olean_path']),(scope,m,'effective object')
  assert d['command'][0]==official and '-DmaxHeartbeats=8000000' in d['command']
  assert not re.search(r'warning:|error:|sorryAx',log),(scope,m,'not ZERO')
  golden=subprocess.check_output(['git','show',commit+':'+str(s.relative_to(repo))],cwd=repo)
  assert golden==s.read_bytes(),(scope,m,'proof Git bytes')
  accepted.append(dict(module=m,source=str(s),source_sha256=h(s),lines=len(s.read_text().splitlines()),proof_commit=commit,git_bytes_match=True,receipt=str(rp),receipt_sha256=h(rp),log=d['log_path'],log_sha256=h(d['log_path']),effective_object=str(obj),object_sha256=h(obj),environment_sha256=h(envp),wrapper_sha256=h(root/'environment/build.py'),zero_warnings=True,exit_code=0))
  all_source_rows.append(dict(package=scope,module=m,path=str(s),sha256=h(s),line_count=len(s.read_text().splitlines())))
 raw=v['raw_freeze'];target=next(x for x in accepted if 'Target' in x['module']);sp=Path(target['source'])
 assert subprocess.check_output(['git','show',raw+':'+str(sp.relative_to(repo))],cwd=repo)==sp.read_bytes(),('raw Git bytes',scope)
 gate=accepted[-1];gl=Path(gate['log']).read_text();match=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+)',gl);assert match,scope
 nums=list(map(int,match.groups()));assert nums[:3]==[v['owned'],v['private'],v['generated']]
 assert nums[3]==v.get('actual_closure',v.get('actual_dependency_closure'))
 supplied=re.findall(r'^SUPPLIED (.+)$',gl,re.M);uses=re.findall(r'^USES (.+)$',gl,re.M)
 nraw=v.get('exact_raw_supplier_count',v.get('raw_target_count',v.get('exact_raw_count')))
 assert len(supplied)==nraw and len(uses)==len(set(uses)),scope
 audit=(root/'source'/(gate['module']+'.lean')).read_text()
 for phrase in ['collectAxioms','ci.isAxiom','ci.isUnsafe','ci.isPartial','getImplementedBy?','ci.type == mkConst','getUsedConstants']:
  assert phrase in audit,(scope,phrase)
 assert ('Unknown closure constant' in audit or 'Missing closure constant' in audit),scope
 rows.append(dict(scope=scope,proof_commit=commit,raw_freeze=raw,final_modules=accepted,gate=dict(owned=nums[0],private=nums[1],generated=nums[2],actual_closure=nums[3],required_actual_suppliers=len(uses),exact_targets=len(supplied),uses=uses,supplied=supplied),source_math_read=True,independent_acceptance='PENDING_FINAL_REVIEW_REPORT'))
 pp=root/'environment/explicit_providers.json'
 if pp.exists():
  for entry in json.loads(pp.read_text()):providers.append(check_provider(entry,env,scope))
 cp=root/'environment/inherited_library_providers.json'
 if cp.exists():
  for e in json.loads(cp.read_text()):
   assert h(e['effective_object'])==e['object_sha256']
   assert first_obj(env,e['module'])==Path(e['effective_object'])
   assert h(e['current_source_inspected'])==e['current_source_sha256']
   assert h(e['archived_manifest'])==e['archived_manifest_sha256']
   caches.append(dict(package=scope,**e,review_limitation='PINNED_INHERITED_CACHE_NO_FRESH_SOURCE_TO_OBJECT_REBUILD'))
 lp=root/'environment/preserved_legacy_alias.json'
 if lp.exists():
  e=json.loads(lp.read_text());assert h(e['source'])==e['source_sha256'];assert h(e['effective_object'])==e['object_sha256'];assert first_obj(env,e['module'])==Path(e['effective_object'])
  d=json.loads(Path(e['historical_receipt']).read_text());assert d['exit_code']==0 and d['source_sha256']==e['source_sha256'];legacy.append(dict(package=scope,**e,review_limitation='LEGACY_SUCCESS_SOURCE_HASH_ONLY_NOT_FRESH_POST_SOURCE_SNAPSHOT_OBJECT_RECEIPT'))
assert sum(len(x['final_modules']) for x in rows)==27
# Exact inherited cache/legacy alias resolution throughout these environments.
cache_resolution=[]
cache_reference=json.loads((base/'actual_boundary_integer_degree_bridge/environment/inherited_library_providers.json').read_text())
legacy_reference=json.loads((base/'actual_same_g_variable_field_euler/environment/preserved_legacy_alias.json').read_text())
for scope,_,_ in packages:
 env=json.loads((base/scope/'environment/environment.json').read_text())
 for ref in cache_reference:
  obj=first_obj(env,ref['module'])
  assert obj==Path(ref['effective_object']) and h(obj)==ref['object_sha256'],('inherited cache resolution',scope,ref['module'])
  cache_resolution.append(dict(package=scope,module=ref['module'],effective_object=str(obj),object_sha256=h(obj),fresh_source_compile_receipt=False))
 obj=first_obj(env,legacy_reference['module'])
 assert obj==Path(legacy_reference['effective_object']) and h(obj)==legacy_reference['object_sha256'],('legacy alias resolution',scope)
 cache_resolution.append(dict(package=scope,module=legacy_reference['module'],effective_object=str(obj),object_sha256=h(obj),fresh_source_compile_receipt=False))
own=[dict(scope='actual_same_g_variable_push_off_diagonal',proof_commit='29cdf3b70a4e3cc8ded68e9626da4b5c3f7fdedb',modules=5,independent_acceptance=False,reason='REVIEWER_AUTHORED_DEPENDENCY_BOUNDARY_ONLY'),dict(scope='actual_unit_boundary_polar_room',proof_commit='432d768e7a90c5303e510baf3346a01b15f80e78',modules=7,independent_acceptance=False,reason='REVIEWER_AUTHORED_NOT_IN_REQUESTED27')]
result=dict(status='PASS_INDEPENDENT_BINDINGS_27_FINAL_NO_RECOMPILE',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),review='CX-REVIEW-ACTUAL-VARIABLE-EULER-GAMMA-20261101',packages=rows,total_final_modules=27,provider_entries_checked=len(providers),provider_unique_modules=len({e['module'] for e in providers}),dependency_provider_bindings=providers,inherited_degree_cache_limitations=caches,legacy_native_chart_limitations=legacy,all_five_environments_inherited_cache_resolution=cache_resolution,reviewer_own_dependencies_excluded=own,previous31_not_re_reviewed=True,proof_or_provider_mutations=False,whole_library_recompile=False,original_h0_beta_gluing_accepted=False,zero_or_ambient_factor_elimination_accepted=False,full_original_theorem_accepted=False)
(review/'BINDINGS.json').write_text(json.dumps(result,indent=2)+'\n');(review/'SOURCE_PINS.json').write_text(json.dumps(all_source_rows,indent=2)+'\n')
print(json.dumps(dict(status=result['status'],final_modules=27,packages=[dict(scope=x['scope'],**{k:v for k,v in x['gate'].items() if k not in ['uses','supplied']}) for x in rows],provider_entries_checked=len(providers),provider_unique_modules=result['provider_unique_modules'],inherited_degree_cache_rows=len(caches),legacy_rows=len(legacy)),indent=2))
