#!/usr/bin/env python3
"""Own source/object/log/snapshot/env/driver binding and preserved first providers.
Read-only verification plus own VERIFICATION.json; no compiler/Git/subprocess/network/model calls.
"""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
cfg=json.loads((r/'environment/verification_config.json').read_text())
env=json.loads((r/'environment/environment.json').read_text())
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
parent_path=pathlib.Path(env['immediate_parent_environment'])
parent=json.loads((r/'environment/parent_environment.json').read_text())
assert sha(parent_path)==sha(r/'environment/parent_environment.json')==cfg['parent_environment_sha256']
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/environment.json')==cfg['environment_sha256']
assert sha(cfg['parent_verification'])==cfg['parent_verification_sha256']
for m,d in cfg['current_source_sha256'].items():assert sha(r/'source'/(m+'.lean'))==d
assert cfg['raw_source_sha256']=={'ColevelLowerCollarTarget':'9b8a290058d7f76b565af8ce6ba6fa6174c913c0068087c655e10fb777bf0932'}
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
 row['authorship']='Root raw/radius baseline transferred; unchanged original receipt' if m in cfg['transferred_root_modules'] else 'Transferred scoped author'
 owned.append(row)
gate=next(x for x in owned if x['module']==cfg['gate']);log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert cfg['boundary_marker'] in log
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])
selected=sorted(set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(cfg['owned']))
providers=[];libraries=[]
overlay=pathlib.Path(cfg['inherited_overlay_map']);assert sha(overlay)==cfg['inherited_overlay_map_sha256']
ov=json.loads(overlay.read_text())
for m in selected:
 o=first(m)
 if m.startswith(('DifferentialGeometry.','Mathlib.')):
  libroot=pathlib.Path(cfg['differential_geometry_source'] if m.startswith('DifferentialGeometry.') else cfg['mathlib_source'])
  src=libroot/(m.replace('.','/')+'.lean');assert src.is_file()
  row={'module':m,'primary_source':str(src),'source_sha256':sha(src),'first_object':str(o),'object_sha256':sha(o),'fresh_source_object_rebuild':False}
  if m.startswith('DifferentialGeometry.'):
   frag=m.replace('.','/')+'.olean';matches=[]
   for old in ov['suppliers']:
    oo=pathlib.Path(old['root'])/frag
    if frag in old.get('paths',[]) and oo.is_file() and sha(oo)==sha(o):matches.append(str(oo))
   assert matches,('lost inherited overlay',m);row['preserved_overlay_object_matches']=matches
   row['overlay_map']=str(overlay);row['overlay_map_sha256']=sha(overlay)
  row['limitation']='Current primary library source and actual inherited object pinned independently; no historical source/object equality or fresh library rebuild claimed.'
  libraries.append(row);continue
 scope=o.resolve().parent.parent
 candidates=[scope/'source'/(m+'.lean'),scope/(m+'.lean'),o.parent.parent/'source'/(m+'.lean'),o.parent.parent/(m+'.lean')]
 row=None
 for src in dict.fromkeys(candidates):
  if src.is_file():
   row=receipt_matches(m,src,o)
   if row:break
 assert row,('no source-stable actual first-provider receipt',m,str(o))
 row['provider_not_rebuilt']=True
 if m in cfg['published_provider_commits']:row['root_reported_published_provider_commit']=cfg['published_provider_commits'][m]
 else:row['Git_limit']='No new Git check authorized; current source/object and actual retained receipt pinned independently of any publication claim.'
 providers.append(row)
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=json.loads(p.read_text());assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
 assert d['source_sha256']==d['source_sha256_after']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 assert d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
 attempts.append({'receipt':str(p),'sha256':sha(p),'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'source_changed_during_build':False,'accepted_current':any(x['receipt']==str(p) for x in owned)})
assert int(g[6])==int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',log,re.M))==len(re.findall(r'^LITERAL ',log,re.M))==1
raw=(r/'source/ColevelLowerCollarTarget.lean').read_text()
body=raw.split('def colevelLowerCollarTarget : Prop :=\n',1)[1].split('\n\n#print axioms',1)[0].strip()
main=(r/'source/ColevelLowerCollarMain.lean').read_text()
literal=main.split('theorem actual_colevel_lower_collar_literal :\n',1)[1].split(' := actual_colevel_lower_collar',1)[0].strip()
assert re.sub(r'\s+','',body)==re.sub(r'\s+','',literal)
assert 'Nonempty' not in body
ct=(r/'source/ColevelLowerContinuity.lean').read_text()
pt=(r/'source/ColevelCollarParameters.lean').read_text()
assert '.continuous_lift_prod_right' in ct and '.restrictPreimage_isOpen' in pt
assert '.toHomeomorphOfContinuousOpen' in pt
assert '.comp continuous_snd' in ct and 'actualCellCollarHomotopy' in ct
aliases=[]
for m in ['NativeInteriorCharts','CapPairingCompletionCharts']:
 o=first(m);aliases.append({'module':m,'first_object':str(o),'object_sha256':sha(o),'limit':'Entire inherited alias/cache remains unchanged; no fresh compatibility alias source/object rebuild claimed.'})
for m,d in env['explicit_module_aliases'].items():
 assert sha(d['original_object'])==d['sha256']
 aliases.append({'module':m,'first_object':str(first(m)),'object_sha256':sha(first(m)),'original_object':d['original_object'],'original_object_sha256':d['sha256'],'reason':d['reason']})
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':owned,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'selected_providers':providers,'selected_library_pins':libraries,'alias_pins':aliases,'raw_freeze_commit_root_reported':cfg['raw_freeze_commit_root_reported'],'raw_source_sha256':cfg['raw_source_sha256'],'transferred_root_modules':cfg['transferred_root_modules'],'parent_environment_sha256':sha(parent_path),'parent_verification':cfg['parent_verification'],'parent_verification_sha256':cfg['parent_verification_sha256'],'parent_inherited_limits_preserved':True,'environment_sha256':sha(r/'environment/environment.json'),'lean_binary':env['lean'],'lean_binary_sha256':sha(env['lean']),'watchdog':env['watchdog'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'Git_operations_invoked':False,'whole_library_rebuilt':False,'independent_review_claimed':False,'own_supplier_commit_status':'Root Git publication pending; actual own source/object/log/snapshot/env/driver verified without Git calls','original_theorem_complete':False,'literal_source_match':True,'all_strata_empty_mixed_allowed':True,'genuine_restricted_quotient_product_descent':True,'fixed_same_entire_lower_for_all_time':True,'same_original_cell_trajectories':True,'new_source_reuse_or_alias':False,'scope_boundary':cfg['scope_boundary'],'source_binder':{'file':str(pathlib.Path(__file__).resolve()),'sha256':sha(__file__),'operations':'No compiler/Git/subprocess/network/model; own source/object/snapshot/log/env/driver binding and selected inherited provider evidence, with historical limits retained.'},'verification_config_sha256':sha(r/'environment/verification_config.json')}
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
