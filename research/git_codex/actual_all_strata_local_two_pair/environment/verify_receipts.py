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
assert cfg['raw_source_sha256']=={'AllStrataLocalTwoPairTarget':'30d9225fec6bd1154f0021d434247a565bcbfc1194bd0f6801cdf430a6f96526','NormalizedDiskReadTarget':'abb2fd1c4e84e33c619d74bbfbd9226cd57e02219acc61b0c8918041e918fe2c'}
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
oldpins={x['module']:{'path':x['primary_source'],'sha256':x['source_sha256']} for x in oldspec['primary_and_object_evidence']}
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
  if pin and pin['sha256']==sha(src):row['prior_source_spec_pin']={'file':cfg['source_spec'],'sha256':sha(cfg['source_spec']),'source_sha256':pin['sha256'],'no_new_Git_check':True}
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
 if pin and pin['sha256']==row['source_sha256']:row['prior_source_spec_pin']={'file':cfg['source_spec'],'sha256':sha(cfg['source_spec']),'source_sha256':pin['sha256'],'no_new_Git_check':True}
 elif m in cfg.get('published_provider_commits',{}):row['root_reported_published_provider_commit']=cfg['published_provider_commits'][m]
 else:row['lastsourceGit_limit']='No new Git operation authorized; source/object/receipt bound now; root may add commit pin.'
 providers.append(row)
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=json.loads(p.read_text());assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
 attempts.append({'receipt':str(p),'sha256':sha(p),'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'source_changed_during_build':d['source_sha256']!=d['source_sha256_after'],'accepted_current':any(x['receipt']==str(p) for x in owned)})
aliases=[]  # No new alias: the entire actual parent alias declarations and ordered path are preserved above.

v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':owned,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'selected_providers':providers,'selected_library_pins':libraries,'alias_pins':aliases,'raw_freeze_commit_root_reported_prefix':cfg['raw_freeze_commit_root_reported_prefix'],'raw_source_sha256':cfg['raw_source_sha256'],'parent_environment_sha256':sha(parent_path),'environment_sha256':sha(r/'environment/environment.json'),'lean_binary':env['lean'],'lean_binary_sha256':sha(env['lean']),'watchdog':env['watchdog'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'Git_operations_invoked':False,'new_providers':[],'whole_library_rebuilt':False,'independent_review_claimed':False,'own_supplier_commit_status':'Root final Git publication pending; current own source/object/log/snapshot/environment/driver receipts verified without Git operations','original_theorem_complete':False}
assert v['exact_targets']==v['literal_consumers']==len(cfg['accepted_targets'])==2
assert len(re.findall(r'^SUPPLIED ',log,re.M))==2
assert len(re.findall(r'^LITERAL ',log,re.M))==2
normalize=lambda t:re.sub(r'\s+','',t)
for raw,theorem,producer,main in [
 ('allStrataLocalTwoPairTarget','actual_all_strata_local_two_pair_literal','actual_all_strata_local_two_pair','AllStrataLocalTwoPairMain'),
 ('normalizedClosedDiskReadTarget','actual_normalized_closed_disk_read_literal','actual_normalized_closed_disk_read','NormalizedDiskReadMain')]:
 module='AllStrataLocalTwoPairTarget' if raw.startswith('allStrata') else 'NormalizedDiskReadTarget'
 rawtext=(r/'source'/(module+'.lean')).read_text()
 rawbody=rawtext.split('def '+raw+' : Prop :=\n',1)[1].split('\n\n#print axioms',1)[0].strip()
 maintext=(r/'source'/(main+'.lean')).read_text()
 literal=maintext.split('theorem '+theorem+' :\n',1)[1].split(' := '+producer,1)[0].strip()
 assert normalize(rawbody)==normalize(literal)
 if raw.startswith('allStrata'):assert 'Nonempty' not in rawbody
geom=r/'source/NormalizedDiskReadGeometry.lean'
assert sha(geom)=='1079201eff8cae84d2396b15a5f52916a457158cd8f82ad2ef4f8843c6699078'
gt=geom.read_text()
assert 'MorseChart' not in gt and 'JointFamily' not in gt
assert 'integralRelativeHomologyMap 2 closedDiskReadMap closedDiskReadMap_boundary_maps' in gt
assert '(Homeomorph.prodUnique OpenCore PUnit).trans openCoreSourceHomeomorph' in gt
assert 'integralAbsoluteToRelative 2 targetPoint' in gt and 'targetSphereHomeomorph.symm' in gt
assert 'integralCanonicalSphereClass' in gt
mu=(r/'source/NormalizedDiskReadCore.lean').read_text().split('def normalizedSourceClass',1)[1].split('theorem normalizedSourceClass_primitive',1)[0]
assert 'sourceCanonicalLocalizerEquiv.symm (targetLocalization targetGenerator)' in mu
assert 'closedDiskRelativeRead' not in mu and 'normalizedPuncturedRead' not in mu
mg=re.search(r'MU_INDEPENDENT_READ_AND_ORIGINAL_D_CLOSURE (\d+)',log);assert mg
prov=r/'environment/RADIAL_GENERALIZATION_PROVENANCE.json';p=json.loads(prov.read_text())
assert sha(p['source'])==p['source_sha256'] and p['old_source_edited'] is False
v['radial_generalization_provenance']={'file':str(prov),'sha256':sha(prov),'data':p,'extra_owned_radial_generalization_audited':True,'no_shadowed_library_module':True}
v['literal_source_match']={'both_entire_frozen_raws_whitespace_only':True,'normalized_geometry_exact_second_freeze':True,'all_original_strata_and_empty_mixed_cases':True,'mu_defined_from_real_canonical_localizers_not_read':True,'mu_actual_closure_independence_checked':True}
v['independent_source_generator_actual_closure']=int(mg[1])
v['acceptance_scope']='FULL_R2_ALL_STRATA_LOCAL_H2_MODELS_AND_FIXED_NORMALIZED_CLOSED_DISK_READ_PRIMITIVE_VALUE_CALIBRATION'
v['normalized_closed_disk_read_calibration_supplied']=True
v['source_binder']={'file':str(pathlib.Path(__file__).resolve()),'sha256':sha(__file__),'operations':'No subprocess/Git/network/compiler; exact own source/object/snapshot/log/env/driver, two frozen raw/geometry pins, actual independence gate, selected inherited evidence with all historical limits.'}
v['scope_boundary']='Exact R2 only; no R1 colevel excision/global relative C2basis/integer matrix/algebraicvanishing/Whitney/DET/Casson/cancellation/original full theorem.'
v['verification_config_sha256']=sha(r/'environment/verification_config.json')
phase=r/'VERIFICATION_MODULE_A.json';v['earlier_module_a_record']={'file':str(phase),'sha256':sha(phase),'historical_phase_only_no_overwrite':True}
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
