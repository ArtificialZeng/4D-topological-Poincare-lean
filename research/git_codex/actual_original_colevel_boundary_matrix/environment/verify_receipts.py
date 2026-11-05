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
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')+cfg['exact_after_parent_supplements']
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/environment.json')==cfg['environment_sha256']
assert sha(cfg['parent_verification'])==cfg['parent_verification_sha256']
for m,d in cfg['current_source_sha256'].items():assert sha(r/'source'/(m+'.lean'))==d
assert cfg['raw_source_sha256']=={'OriginalColevelBoundaryMatrixTarget':'70a324b6715ba95cfb276a54e71f07f3d45c320bebd6872fc2ebed15eca1f4dc'}
for m,d in cfg['raw_source_sha256'].items():assert sha(r/'source'/(m+'.lean'))==d
assert sha(cfg['root_adjacent_raw_source'])==cfg['root_adjacent_raw_source_sha256']=='dd4c72e90e301437358a09adad12c3735a7c42d384d8a9b6f5d695138aec8c74'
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
 row['authorship']='Scoped mathematical author after exact Root raw freeze ACK'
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
provpath=r/'environment/RETAINED_BODY_PROVENANCE.json'
assert sha(provpath)==cfg['retained_body_provenance_sha256']
prov=json.loads(provpath.read_text())
for key in ['old_uniform_target','old_uniform_main','old_native_source']:
 assert sha(prov[key])==prov[key+'_sha256']
oldnative=pathlib.Path(prov['old_native_source']).read_text()
oldbody=oldnative.split('def nativeThreeWorkingReadProperty',1)[1].split(' : Prop :=\n',1)[1].split('\n/-- Entire first stage-pair',1)[0]
raw=(r/'source/OriginalColevelBoundaryMatrixTarget.lean').read_text()
newbody=raw.split('def nativeThreeMatrixReadProperty',1)[1].split(' : Prop :=\n',1)[1].split('\n/-- Entire old chosen uniform',1)[0]
assert newbody.rstrip().endswith(prov['exact_entry_append'])
restored=newbody.rstrip().removesuffix(prov['exact_entry_append'])+oldbody[len(oldbody.rstrip()):]
assert restored==oldbody
assert hashlib.sha256(oldbody.encode()).hexdigest()==prov['old_native_body_sha256']
oldt=pathlib.Path(prov['old_uniform_target']).read_text()
oldrows=oldt.split('def uniformChosenColevelRowsProperty',1)[1].split('\n/-- Entire original uniform native/radial target',1)[0]
newrows=raw.split('def uniformBoundaryMatrixRowsProperty',1)[1].split('\n/-- Entire original uniform chosen target',1)[0]
assert newrows.replace(prov['exact_new_matrix_segment'],prov['exact_old_matrix_anchor']).replace(prov['exact_new_native_call'],prov['exact_old_native_call'])==oldrows
oldouter=oldt.split('def uniformChosenColevelCoordinatesTarget : Prop :=\n',1)[1].split('\n\n#print',1)[0]
newouter=raw.split('def originalColevelBoundaryMatrixTarget : Prop :=\n',1)[1].split('\n\n/-- Complete original band',1)[0]
assert newouter.replace('uniformBoundaryMatrixRowsProperty','uniformChosenColevelRowsProperty')==oldouter
full=raw.split('def originalColevelBoundaryMatrixLiteral : Prop :=\n',1)[1].split('\n\n/-- Kernel check',1)[0]
assert hashlib.sha256(full.encode()).hexdigest()==prov['complete_inline_literal_body_sha256']
oldm=pathlib.Path(prov['old_uniform_main']).read_text()
oldliteral=oldm.split('theorem actual_uniform_chosen_colevel_coordinates_literal :\n',1)[1].split(' := actual_uniform_chosen_colevel_coordinates',1)[0]
assert full.replace(prov['exact_native_full_inline'],prov['exact_old_native_call']).replace(prov['exact_new_matrix_segment'],prov['exact_old_matrix_anchor'])==oldliteral
main=(r/'source/OriginalColevelBoundaryMatrixMain.lean').read_text()
literal=main.split('theorem actual_original_colevel_boundary_matrix_literal :\n',1)[1].split(' := actual_original_colevel_boundary_matrix',1)[0]
assert literal==full
assert 'FULL_NATIVE_SOURCE_NORMAL_TRAJECTORY_LES_READ_ENTRY_INLINE_SCHEMA_KERNEL_MATCH' in log
assert 'EXACT_ENTIRE_OLD_CHOSEN_TARGET_FORGET SAME_ORIGINAL_WITNESSES' in log
assert 'originalColevelBoundaryMatrixTarget ↔ originalColevelBoundaryMatrixLiteral := Iff.rfl' in raw
nat=(r/'source/OriginalMatrixReadNaturality.lean').read_text()
assert 'integralAbsoluteToRelative_natural 2 R₂' in nat
assert 'integralSingularHomologyMap_comp 2 f R₂' in nat
assert 'oldLowerHomeomorph_eq_actual F A a C₂.smooth.continuous H hH' in nat
entry=(r/'source/OriginalMatrixEntryValue.lean').read_text()
assert 'nativePacketClass_eq_basis_single F A a p h₃ K hK hKpoint' in entry
assert 'actual_adjacent_colevel_boundary P U g f₀ f₁ u v c₂ c ρ₂ ρ N F' in entry
core=(r/'source/OriginalColevelBoundaryMatrixCore.lean').read_text()
assert 'actual_uniform_chosen_colevel_coordinates P U g f₀ f₁ A₀ hg u v N F₀ hends i j hadj' in core
assert '(hrows p₂ hk₂).1.1 (hrows p₂ hk₂).2.1 hpacket' in core
assert 'Nonempty' not in newouter and 'nativeThreeWorkingReadProperty' not in newrows
aliases=[]
for m in ['NativeInteriorCharts','CapPairingCompletionCharts']:
 o=first(m);aliases.append({'module':m,'first_object':str(o),'object_sha256':sha(o),'limit':'Entire inherited alias/cache remains unchanged; no fresh compatibility alias source/object rebuild claimed.'})
for m,d in env['explicit_module_aliases'].items():
 assert sha(d['original_object'])==d['sha256']
 aliases.append({'module':m,'first_object':str(first(m)),'object_sha256':sha(first(m)),'original_object':d['original_object'],'original_object_sha256':d['sha256'],'reason':d['reason']})
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':owned,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'selected_providers':providers,'selected_library_pins':libraries,'alias_pins':aliases,'raw_freeze_commit_root_reported':cfg['raw_freeze_commit_root_reported'],'raw_source_sha256':cfg['raw_source_sha256'],'raw_freeze_ACK':cfg['raw_freeze_ACK'],'parent_environment_sha256':sha(parent_path),'parent_verification':cfg['parent_verification'],'parent_verification_sha256':cfg['parent_verification_sha256'],'parent_inherited_limits_preserved':True,'environment_sha256':sha(r/'environment/environment.json'),'lean_binary':env['lean'],'lean_binary_sha256':sha(env['lean']),'watchdog':env['watchdog'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'Git_operations_invoked':False,'whole_library_rebuilt':False,'independent_review_claimed':False,'own_supplier_commit_status':'Root Git publication pending; actual own source/object/log/snapshot/env/driver verified without Git calls','original_theorem_complete':False,'entire_original_native_rows_target_inverse_byte_match':True,'complete_native_inline_literal_inverse_byte_match':True,'pre_supplier_full_expansion_kernel_check':True,'exact_entire_old_chosen_target_forget_kernel_checked':True,'SAME_all_original_source_class_native_LES_read_witnesses':True,'actual_integer_entry_read_value':True,'entry_defined_by_geometric_boundary_not_wanted_read':True,'real_naturality_and_same_lower_function_composition':True,'existing_native3_class_identity_reused':True,'no_new_success_input':True,'empty_row_column_cases_retained':True,'retained_old_body_provenance':{'file':str(provpath),'sha256':sha(provpath)},'old_proof_bodies_not_overwritten':True,'new_alias':False,'scope_boundary':cfg['scope_boundary'],'source_binder':{'file':str(pathlib.Path(__file__).resolve()),'sha256':sha(__file__),'operations':'No compiler/Git/subprocess/network/model; own source/object/snapshot/log/env/driver binding and selected inherited provider evidence, with historical limits retained.'},'verification_config_sha256':sha(r/'environment/verification_config.json')}
oldvpath=pathlib.Path(cfg['old_uniform_verification'])
assert sha(oldvpath)==cfg['old_uniform_verification_sha256']
oldv=json.loads(oldvpath.read_text())
v['preserved_uniform_packet']={'verification':str(oldvpath),'verification_sha256':sha(oldvpath),'status':oldv['status'],'metadata_only_not_rebuilt':True,'selected_legacy_provider_limits':oldv.get('selected_legacy_provider_limits',[]),'preserved_prior_packet':oldv.get('preserved_prior_packet',{}),'nested_preserved_uniform_packet':oldv.get('preserved_uniform_packet',{}),'boundary':'Exact old uniform author record and its prior radial packet/history retained; no revalidation or fresh source/object rebuild of the entire historical chain is claimed.'}
ncvpath=pathlib.Path(cfg['native_column_verification'])
assert sha(ncvpath)==cfg['native_column_verification_sha256']
v['native_column_candidate_provenance']={'verification':str(ncvpath),'verification_sha256':sha(ncvpath),'public_Main_imported_and_actual_identity_used':True,'no_cast_or_source_generator_reproof':True}
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
