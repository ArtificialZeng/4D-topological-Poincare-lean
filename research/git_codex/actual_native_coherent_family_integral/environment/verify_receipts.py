#!/usr/bin/env python3
"""Source-bound own receipts and actual first-provider pins; no Git/model/network/build operations."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
cfg=json.loads((r/'environment/verification_config.json').read_text())
env=json.loads((r/'environment/environment.json').read_text())
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
parent_path=pathlib.Path(env['immediate_parent_environment'])
parent=json.loads((r/'environment/parent_environment.json').read_text())
assert sha(parent_path)==sha(r/'environment/parent_environment.json')==cfg['parent_environment_sha256']
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')+cfg['explicit_after_parent_paths']
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/environment.json')==cfg['environment_sha256']
for m,d in cfg['raw_source_sha256'].items():assert sha(r/'source'/(m+'.lean'))==d
paths=[pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
def first(m):
 f=m.replace('.','/')+'.olean'
 return next(p/f for p in paths if (p/f).is_file())
def receipt_matches(m,s,o,own=False):
 scope=s.parent.parent if s.parent.name=='source' else s.parent
 found=[]
 for p in (scope/'build').glob(m+'-*.json'):
  d=json.loads(p.read_text())
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s) and d.get('source_sha256_after',sha(s))==sha(s):
   oh=d.get('olean_sha256') or d.get('object_sha256')
   if oh==sha(o):found.append((p,d,True))
   elif oh is None and not own:found.append((p,d,False))
 if not found:return None
 p,d,exact=max(found,key=lambda z:(z[2],z[0].name))
 assert not d.get('watchdog_reason') and not d.get('timed_out')
 snap=pathlib.Path(d.get('source_snapshot',str(p.with_suffix('.source.lean.txt'))))
 if snap.is_file():assert sha(snap)==sha(s)==d.get('source_snapshot_sha256',sha(snap))
 log=pathlib.Path(d.get('log_path',str(p.with_suffix('.log'))))
 if not log.is_file() and p.with_suffix('.txt').is_file():log=p.with_suffix('.txt')
 if own:assert log.is_file() and snap.is_file() and d.get('environment_snapshot') and pathlib.Path(d['environment_snapshot']).is_file()
 if not log.is_file():log=None
 if log is not None and d.get('log_sha256'):assert sha(log)==d['log_sha256']
 txt=log.read_text() if log is not None else ''
 assert not re.search('error:|sorryAx',txt)
 warnings=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',txt)) if log is not None else None
 limits=[]
 if not own and log is not None and not d.get('log_sha256'):limits.append('legacy receipt has no historical compiler-log digest; current retained adjacent log pinned independently, no historical log/source binding claimed')
 if not own and 'source_sha256_after' not in d:limits.append('legacy receipt has no post-build source digest; current source equals its recorded sourceSHA, not a fresh before/after rebuild')
 if log is None:limits.append('legacy receipt has no preserved compiler-log path; exit0/sourceSHA recorded only; no historical warning-free claim')
 if not snap.is_file():limits.append('legacy receipt has no preserved source snapshot; current source equals recorded sourceSHA')
 if not exact:limits.append('legacy source-stable successful receipt has no historical object digest; current actual inherited first object pinned; no fresh equality claimed')
 if not d.get('wrapper_sha256'):limits.append('legacy receipt has no exact historical driver hash')
 elif not own:
  driver=scope/'environment/build.py'
  if driver.is_file() and sha(driver)==d['wrapper_sha256']:pass
  elif d.get('wrapper_snapshot') and sha(d['wrapper_snapshot'])==d['wrapper_sha256']:pass
  else:limits.append('historical driver digest retained but matching current or immutable archived driver bytes unavailable; no current exact driver-byte claim')
 if d.get('environment_snapshot'):
  assert sha(d['environment_snapshot'])==d['environment_sha256']
 else:limits.append('legacy receipt has no immutable environment snapshot field')
 if own:
  assert exact and warnings==0 and d['raw_exit_code']==0
  assert d['wrapper_sha256']==sha(r/'environment/build.py')
  assert d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
  assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
  assert sha(d['olean_path'])==sha(o) and o==r/'objects'/(m+'.olean')
  assert '-DmaxHeartbeats=8000000' in d['command']
 return {'module':m,'source':str(s),'source_sha256':sha(s),'first_object':str(o),'object_sha256':sha(o),'receipt':str(p),'receipt_sha256':sha(p),'source_snapshot':str(snap) if snap.is_file() else None,'log':str(log) if log is not None else None,'log_sha256':sha(log) if log is not None else None,'environment_snapshot':d.get('environment_snapshot'),'environment_sha256':d.get('environment_sha256'),'wrapper_sha256':d.get('wrapper_sha256'),'warnings':warnings,'exact_historical_source_object_digest':exact,'legacy_limits':limits}
owned=[]
for m in cfg['owned']:
 s=r/'source'/(m+'.lean');o=first(m)
 assert not any((p/(m+'.olean')).exists() for p in paths[2:]),('own module shadows parent',m)
 row=receipt_matches(m,s,o,True);assert row,('missing own bound receipt',m)
 owned.append(row)
gate=next(x for x in owned if x['module']==cfg['gate']);log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert cfg['boundary_marker'] in log and cfg['intrinsic_marker'] in log
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])
selected=sorted((set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(cfg['owned']))|set(cfg['extra_providers']))
oldspec=json.loads(pathlib.Path(cfg['source_spec']).read_text())
oldpins={pathlib.Path(x['path']).stem:x for x in oldspec['sources']}
providers=[];libraries=[]
pcfg=cfg
overlay=pathlib.Path(pcfg['inherited_overlay_map']);assert sha(overlay)==pcfg['inherited_overlay_map_sha256']
ov=json.loads(overlay.read_text())
for m in selected:
 o=first(m)
 if m.startswith(('DifferentialGeometry.','Mathlib.')):
  libroot=pathlib.Path(pcfg['differential_geometry_source'] if m.startswith('DifferentialGeometry.') else pcfg['mathlib_source'])
  src=libroot/(m.replace('.','/')+'.lean');assert src.is_file()
  row={'module':m,'primary_source':str(src),'source_sha256':sha(src),'first_object':str(o),'object_sha256':sha(o),'fresh_source_object_rebuild':False}
  if m.startswith('DifferentialGeometry.'):
   frag=m.replace('.','/')+'.olean';matches=[]
   for old in ov['suppliers']:
    oo=pathlib.Path(old['root'])/frag
    if frag in old.get('paths',[]) and oo.is_file() and sha(oo)==sha(o):matches.append(str(oo))
   assert matches,('lost inherited overlay',m);row['preserved_overlay_object_matches']=matches
   row['overlay_map']=str(overlay);row['overlay_map_sha256']=sha(overlay)
  pin=oldpins.get(src.stem)
  if pin and pin['sha256']==sha(src):row['prior_verified_lastsourceGit']=pin['lastsourceGit']
  row['limitation']='Primary current library source and actual inherited object pinned independently; no fresh library build or historical source/object identity claim.'
  libraries.append(row);continue
 candidates=[]
 if m in oldpins:candidates.append(pathlib.Path(oldpins[m]['path']))
 scope=o.resolve().parent.parent
 candidates += [scope/'source'/(m+'.lean'),scope/(m+'.lean'),o.parent.parent/'source'/(m+'.lean'),o.parent.parent/(m+'.lean')]
 row=None
 for src in dict.fromkeys(candidates):
  if src.is_file():
   row=receipt_matches(m,src,o)
   if row:break
 assert row,('no source-stable first-provider receipt',m,str(o))
 row['provider_not_rebuilt']=True
 pin=oldpins.get(m)
 if pin and pin['sha256']==row['source_sha256']:row['prior_verified_lastsourceGit']=pin['lastsourceGit']
 elif m in cfg.get('published_provider_commits',{}):row['root_reported_published_provider_commit']=cfg['published_provider_commits'][m]
 else:row['lastsourceGit_limit']='No new Git operation authorized; source/object/receipt bound now; root may add commit pin.'
 providers.append(row)
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=json.loads(p.read_text());assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
 attempts.append({'receipt':str(p),'sha256':sha(p),'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'source_changed_during_build':d['source_sha256']!=d['source_sha256_after'],'accepted_current':any(x['receipt']==str(p) for x in owned)})
aliases=[{'module':m,'first_object':str(first(m)),'object_sha256':sha(first(m)),'boundary':'Unchanged inherited compatibility/alias object; no fresh provider rebuild claimed'} for m in ['NativeInteriorCharts','CapPairingCompletionCharts']]
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':owned,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'selected_providers':providers,'selected_library_pins':libraries,'alias_pins':aliases,'raw_freeze_commit_root_reported_prefix':cfg['raw_freeze_commit_root_reported_prefix'],'raw_source_sha256':cfg['raw_source_sha256'],'parent_environment_sha256':sha(parent_path),'environment_sha256':sha(r/'environment/environment.json'),'lean_binary':env['lean'],'lean_binary_sha256':sha(env['lean']),'watchdog':env['watchdog'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'Git_operations_invoked':False,'new_providers':[],'whole_library_rebuilt':False,'independent_review_claimed':False,'own_supplier_commit_status':'Root final Git publication pending; current own source/object/log/snapshot/environment/driver receipts verified without Git operations','original_theorem_complete':False}
assert v['exact_targets']==v['literal_consumers']==len(cfg['accepted_targets'])==2
assert len(re.findall(r'^SUPPLIED ',log,re.M))==len(re.findall(r'^LITERAL ',log,re.M))==2
assert len(re.findall(r'^FORGET ',log,re.M))==3
normalize=lambda t:re.sub(r'\s+','',t)
bodies={}
for kind,producer in [('Integral','actual_native_coherent_family_integral'),('ColumnSum','actual_native_coherent_family_column_sum')]:
 name='nativeCoherentFamily'+kind+'Target'
 raw=(r/'source'/('NativeCoherentFamily'+kind+'Target.lean')).read_text()
 body=raw.split('def '+name+' : Prop :=\n',1)[1].split('\n\nend ',1)[0].strip()
 main=(r/'source'/('NativeCoherentFamily'+kind+'Main.lean')).read_text()
 literal=main.split('theorem '+producer+'_literal :\n',1)[1].split(' :=\n  '+producer,1)[0].strip()
 assert normalize(body)==normalize(literal)
 assert body.index('∃ (rowUnit')<body.index('∀ (Y : Type)')
 assert '(I J : Type)' in body
 assert not any(x in body for x in ['Nonempty I','Nonempty J','Fintype I','Fintype J','Finite I','Finite J'])
 bodies[kind]=body
oldscope=r.parent/'actual_native_coherent_family_signs'
oldraw=(oldscope/'source/NativeCoherentFamilyDegreeTarget.lean').read_text()
oldbody=oldraw.split('def nativeCoherentFamilyDegreeTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0].strip()
retainedDegree,readtail=bodies['Integral'].split(') ∧\n      ∀ (Y : Type)',1)
mark='      (∀ (i : I) (j : J) (a : NormalBall (r i)) (b : NormalBall (s j)),'
assert retainedDegree.count(mark)==1
retainedDegree=retainedDegree.replace(mark,mark.replace('(∀','∀',1),1)
assert normalize(retainedDegree)==normalize(oldbody)
retainedIntegral,sumtail=bodies['ColumnSum'].split(' ) ∧\n      ∀ (Y : Type)',1)
retainedIntegral=retainedIntegral.replace('      (∀ (Y : Type)','      ∀ (Y : Type)',1)
assert normalize(retainedIntegral)==normalize(bodies['Integral'])
assert '(x : J →₀ ℤ)' in sumtail and 'x.support' in sumtail
assert '.Finite' not in sumtail and 'MeetTransverseAt' not in sumtail
v['raw_preservation']={'both_full_literals_whitespace_only_match':True,'entire_old_degree_local_global_body_retained_after_one_parenthesis_wrapper_removal':True,'entire_first_integral_body_retained_in_column_sum_after_one_parenthesis_wrapper_removal':True,'three_exact_Kernel_forget_arrows':True,'same_units_before_all_targets_normals_finite_support_combinations':True,'actual_primitivity_is_output_not_success_input':True,'arbitrary_empty_or_infinite_index_types_and_empty_support_included':True}
v['inherited_core_implementation_mappings']=re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+) (\S+)$',log,re.M)
legitimate={('Lean.Name.anonymous','Lean.Name.anonymous._override'),('Lean.Name.str','Lean.Name.str._override'),('Nat.repr','Nat.reprFast'),('List.attachWith','_private.Init.Data.List.Attach.0.List.attachWithImpl'),('Array.foldlM','Array.foldlMUnsafe')}
assert all(m.startswith(('Init.','Lean.')) and (n,impl) in legitimate for m,n,impl in v['inherited_core_implementation_mappings'])
prepath=r/'environment/SIGNED_READ_PROVIDER_PREFLIGHT.json';pre=json.loads(prepath.read_text())
assert pre['parent_environment_sha256']==sha(r/'environment/parent_environment.json')
assert pre['appended_after_entire_parent']==cfg['explicit_after_parent_paths']==[] and pre['already_selected_in_parent']
for a in pre['modules']:
 assert first(a['module'])==pathlib.Path(a['actual_first_object'])
 for pk,hk in [('source','source_sha256'),('actual_first_object','object_sha256'),('matching_receipt','receipt_sha256')]:
  assert sha(a[pk])==a[hk]
v['signed_read_preflight']={'path':str(prepath),'sha256':sha(prepath),'evidence':pre,'boundary':'Already-selected actual matching signed-read providers reused; no duplicated paths or new library compilation.'}
parent_v_path=parent_path.parent.parent/'VERIFICATION.json';parent_v=json.loads(parent_v_path.read_text())
assert parent_v['status']=='AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW'
assert parent_v['environment_sha256']==sha(r/'environment/parent_environment.json')
for a in parent_v['accepted']:
 assert sha(a['source'])==a['source_sha256'] and sha(a['first_object'])==a['object_sha256']
context_limits=[]
for a in parent_v['selected_providers']:
 assert sha(a['source'])==a['source_sha256'] and first(a['module'])==pathlib.Path(a['first_object']) and sha(a['first_object'])==a['object_sha256']
 if a['legacy_limits']:context_limits.append({'module':a['module'],'limits':a['legacy_limits']})
v['inherited_parent_verification']={'path':str(parent_v_path),'sha256':sha(parent_v_path),'legacy_context_limits':context_limits,'boundary':'Inherited coherent-family source/object context only; no fresh old-library or independent review claim, no prior counters merged.'}
v['unbound_successful_attempts']=[x for x in attempts if x['exit_code']==0 and x['source_changed_during_build']]
v['intermediate_warning_successes']=[{'receipt':str(p),'warning_count':len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',pathlib.Path(json.loads(p.read_text())['log_path']).read_text()))} for p in (r/'build').glob('*.json') if json.loads(p.read_text()).get('exit_code')==0 and re.search(r'(?m)^.*\.lean:\d+:\d+: warning:',pathlib.Path(json.loads(p.read_text())['log_path']).read_text())]
v['acceptance_scope']='Generic genuine coherent family integral class values and full Finsupp column combinations, with SAME old local/global facts and per-tube units before ANY target/normal. No original family/GEN matrix application, actual algebraic zero, Whitney frame, DET/Casson/cancellation/original theorem.'
v['proved_target_names']=cfg['accepted_targets']
v['verification_config_sha256']=sha(r/'environment/verification_config.json')
v['source_binder']={'file':str(pathlib.Path(__file__).resolve()),'sha256':sha(__file__),'operations':'Read-only source/object/receipt/snapshot/log/environment/driver binding, exact full literal/subtree/forget and signed-provider preflight checks; no Git/compiler/model/network.'}
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
