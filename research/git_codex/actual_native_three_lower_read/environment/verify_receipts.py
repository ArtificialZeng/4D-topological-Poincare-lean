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
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/environment.json')==cfg['environment_sha256']
for m,d in cfg['raw_source_sha256'].items():assert sha(r/'source'/(m+'.lean'))==d
paths=[pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
firstpins=r/'environment/FIRST_PROVIDER_PINS.json'
fp=json.loads(firstpins.read_text())
for p in fp['providers']:
 module=p['module'];frag=module+'.olean'
 actual=next(q/frag for q in paths if (q/frag).is_file())
 assert str(actual)==p['actual_first_object'] and sha(actual)==p['object_sha256']
 assert str(actual.resolve())==p['resolved_object']
 assert sha(p['source'])==p['source_sha256'] and sha(p['successful_receipt'])==p['successful_receipt_sha256']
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
 if own:assert log.is_file()
 if not log.is_file():log=None
 if log is not None and d.get('log_sha256'):assert sha(log)==d['log_sha256']
 txt=log.read_text() if log is not None else ''
 assert not re.search('error:|sorryAx',txt)
 warnings=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',txt)) if log is not None else None
 limits=[]
 if not own and 'source_sha256_after' not in d:limits.append('legacy receipt has no post-build source digest; current source equals its recorded sourceSHA, not a fresh before/after rebuild')
 if log is None:limits.append('legacy receipt has no preserved compiler-log path; exit0/sourceSHA recorded only; no historical warning-free claim')
 if not snap.is_file():limits.append('legacy receipt has no preserved source snapshot; current source equals recorded sourceSHA')
 if not exact:limits.append('legacy source-stable successful receipt has no historical object digest; current actual inherited first object pinned; no fresh equality claimed')
 if not d.get('wrapper_sha256'):limits.append('legacy receipt has no exact historical driver hash')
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
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':owned,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'selected_providers':providers,'selected_library_pins':libraries,'alias_pins':aliases,'raw_freeze_commit_root_reported_prefix':cfg['raw_freeze_commit_root_reported_prefix'],'raw_source_sha256':cfg['raw_source_sha256'],'parent_environment_sha256':sha(parent_path),'environment_sha256':sha(r/'environment/environment.json'),'lean_binary':env['lean'],'lean_binary_sha256':sha(env['lean']),'watchdog':env['watchdog'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'Git_operations_invoked':False,'new_providers':[],'exact_current_native_three_and_lower_homeomorph_first_provider_pins':{'file':str(firstpins),'sha256':sha(firstpins),'providers':fp['providers']},'whole_library_rebuilt':False,'independent_review_claimed':False,'own_supplier_commit_status':'Root final Git publication pending; current own source/object/log/snapshot/environment/driver receipts verified without Git operations','original_theorem_complete':False}
# Exact native property retention; only the two fixed specializations and
# specified inserted prefix/new tail are removed, then WHITESPACE ONLY ignored.
def property_body(text,name):
 start=text.index('def '+name)
 start=text.index(': Prop :=\n',start)+len(': Prop :=\n')
 end=text.index('\n/--',start)
 return text[start:end].rstrip()
base=pathlib.Path(cfg['baseline_native_source']);assert sha(base)==cfg['baseline_native_source_sha256']
newsrc=r/'source/NativeThreeLowerReadTarget.lean';newtext=newsrc.read_text()
newbody=property_body(newtext,'nativeThreeLowerReadProperty')
oldbody=property_body(base.read_text(),'nativeThreeBoundaryProperty')
start=newbody.index('  ∃Hlower : A.cut.lowerSet≃ₜtransportedCutLower F A.cut a,\n')
end=newbody.index('      oldLevel≤c-A.cut.δ ∧\n',start)
newprefix=newbody[start:end]
restored=newbody[:start]+newbody[end:]
marker='\n ∧\n                (∀z,bNative z=Hlower (n z)) ∧\n'
assert restored.count(marker)==1
restored,newtail=restored.split(marker,1);newtail=marker+newtail
specialized=re.sub(r'\bT\b','A.cut',oldbody)
specialized=re.sub(r'\bY\b','upperCarrier F A',specialized)
normalize=lambda text:re.sub(r'\s+','',text)
assert normalize(restored)==normalize(specialized),'Old native property field loss/reordering/change beyond declared specializations'
rawtype=newtext.split('def nativeThreeLowerReadTarget : Prop :=\n',1)[1].split('\n#print',1)[0].rstrip()
call='nativeThreeLowerReadProperty F A a hg p h₃ lo hi R hband B t ht Q'
assert rawtype.count(call)==1
fulltype=rawtype.replace(call,'(\n'+newbody+'\n    )')
audit=(r/'source/AuditNativeThreeLowerRead.lean').read_text()
full=audit.split('theorem checked_full_expanded_native_packet :\n',1)[1].split(' := actual_native_three_lower_read',1)[0].rstrip()
assert normalize(full)==normalize(fulltype),'Gate-local full property literal differs beyond whitespace'
assert 'nativeThreeLowerReadProperty' not in full
main=(r/'source/NativeThreeLowerReadMain.lean').read_text()
mainliteral=main.split('theorem actual_native_three_lower_read_literal',1)[1].split('#print axioms',1)[0]
assert 'nativeThreeLowerReadProperty' in mainliteral
retention={'status':'EXACT_SOURCE_SUBTREE_RESTORATION_PASS','baseline':{'module':'OriginalNativeThreeBoundaryTarget','source':str(base),'source_sha256':sha(base)},'new_source':str(newsrc),'new_source_sha256':sha(newsrc),'allowed_specializations':['word T -> A.cut','word Y -> upperCarrier F A'],'allowed_removed_prefix':newprefix,'allowed_removed_tail':newtail,'normalization':'Remove whitespace characters only; no token/field/proof/parenthesis/order normalization.','normalized_old_specialized_sha256':hashlib.sha256(normalize(specialized).encode()).hexdigest(),'normalized_restored_sha256':hashlib.sha256(normalize(restored).encode()).hexdigest(),'normalized_characters':len(normalize(restored)),'main_literal_boundary':'Expanded raw quantifier interface, retaining the named property.','gate_full_literal':'Poincare4D.ActualNativeThreeLowerRead.checked_full_expanded_native_packet','gate_full_literal_normalized_characters':len(normalize(full)),'gate_full_literal_source_matches_exact_raw_property_expansion':True}
retpath=r/'environment/NATIVE_SUBTREE_RETENTION.json';retpath.write_text(json.dumps(retention,indent=2)+'\n')
v['native_subtree_retention']={'file':str(retpath),'sha256':sha(retpath),**{k:retention[k] for k in ['status','normalization','normalized_old_specialized_sha256','normalized_restored_sha256','normalized_characters','main_literal_boundary','gate_full_literal','gate_full_literal_normalized_characters','gate_full_literal_source_matches_exact_raw_property_expansion']}}
v['delegated_gate_role']='Root authored and compiled Target/Core/Main; delegate only Audit/environment binding/reports. Not independent mathematical review.'

rootpins=r/'environment/ROOT_MATH_PINS.json'
for pin in json.loads(rootpins.read_text())['pins']:
 assert sha(pin['source'])==pin['source_sha256'] and sha(pin['object'])==pin['object_sha256'] and sha(pin['receipt'])==pin['receipt_sha256']
v['root_math_fixed_pins']={'file':str(rootpins),'sha256':sha(rootpins)}
v['source_binder']={'file':str(pathlib.Path(__file__).resolve()),'sha256':sha(__file__),'operations':'Read-only source/receipt/first-object/environment/evidence checks; writes own verification records only. No subprocess/Git/network/compiler.'}

(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
