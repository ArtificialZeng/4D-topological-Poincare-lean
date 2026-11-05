#!/usr/bin/env python3
"""Source-bound accepted Lean receipts and selected first-provider provenance; no library rebuild."""
import datetime,hashlib,json,pathlib,re,subprocess
r=pathlib.Path(__file__).resolve().parent.parent
repo=r.parents[2];B=repo/'research/git_codex'
cfg=json.loads((r/'environment/verification_config.json').read_text())
env=json.loads((r/'environment/environment.json').read_text())
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
paths=list(map(pathlib.Path,env['LEAN_PATH'].split(':')))
def first(m):
 frag=m.replace('.','/')+'.olean'
 return next(p/frag for p in paths if (p/frag).exists())
def git_pin(s,pin=None):
 gr=next(a for a in s.parents if (a/'.git').exists())
 rel=str(s.relative_to(gr))
 if pin is None:pin=subprocess.check_output(['git','-C',str(gr),'log','-1','--format=%H','--',rel],text=True).strip()
 assert pin,('uncommitted provider source',s)
 assert subprocess.check_output(['git','-C',str(gr),'show',pin+':'+rel])==s.read_bytes(),('Git/source mismatch',s,pin)
 return pin
source_index={}
for s in B.glob('*/source/*.lean'):source_index.setdefault(s.stem,[]).append(s)
limits=[]
def bind(m,scope=None,own=False):
 o=first(m);oh=sha(o)
 if m=='ActualMorseInputs':
  scope=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_countable_morse_supplier')
  source=scope/'ActualMorseInputs.lean';rp=scope/'build/ActualMorseInputs-003.json';d=json.loads(rp.read_text());lp=rp.with_suffix('.txt')
  assert d['exit_code']==0 and d['source_sha256']==sha(source)
  assert o==scope/'objects/ActualMorseInputs.olean'
  assert lp.is_file() and 'error:' not in lp.read_text() and 'sorryAx' not in lp.read_text()
  limitation='Legacy successful source-stable receipt has no historical object/log digests, post-source snapshot/hash, exact driver hash or immutable environment snapshot. Current primary source/Git and actual first object and retained adjacent log pinned independently; no historical source-object or log-source identity/fresh library compile claimed.'
  limits.append({'module':m,'receipt':str(rp),'limitation':limitation})
  return {'module':m,'source':str(source),'source_sha256':sha(source),'first_object':str(o),'object_sha256':oh,'receipt':str(rp),'receipt_sha256':sha(rp),'log':str(lp),'log_sha256':sha(lp),'provider_source_commit':git_pin(source),'provider_not_rebuilt':True,'legacy_limit':limitation}
 sources=[scope/'source'/(m+'.lean')] if scope else source_index.get(m,[])
 matches=[]
 for s in sources:
  if not s.exists():continue
  for p in (s.parent.parent/'build').glob(m+'-*.json'):
   d=json.loads(p.read_text())
   if d.get('exit_code')==0 and d.get('source_sha256')==sha(s) and d.get('olean_sha256')==oh:matches.append((p,d,s))
 assert matches,('no actual source/object receipt',m,str(o))
 p,d,s=max(matches,key=lambda v:v[0].name)
 assert sha(s)==d['source_sha256_after']==sha(d['source_snapshot'])==d['source_snapshot_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['olean_path'])==oh
 assert sha(d['environment_snapshot'])==d['environment_sha256']
 assert not d.get('watchdog_reason') and not d.get('timed_out')
 driver=s.parent.parent/'environment/build.py';wrapper=d.get('wrapper_sha256')
 if wrapper:
  if sha(driver)==wrapper:driver_provenance={'kind':'current exact driver','hash':wrapper}
  else:
   wp=d.get('wrapper_snapshot');assert wp and sha(wp)==wrapper,('historical driver missing',m)
   driver_provenance={'kind':'archived exact driver','hash':wrapper,'snapshot':wp}
 else:
  assert not own
  driver_provenance={'kind':'legacy receipt schema has no wrapper hash','limit':'source/object/snapshot/log/environment/Git verified, no exact historical driver-byte claim'}
  limits.append({'module':m,'receipt':str(p),'limitation':driver_provenance['limit']})
 log=pathlib.Path(d['log_path']).read_text();assert not re.search('error:|sorryAx',log)
 warnings=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',log))
 if own:
  assert warnings==(2 if m=='OriginalOrientationReuseConsumers' else 0) and d.get('raw_exit_code')==0
  assert o==scope/'objects'/(m+'.olean')
  assert sha(scope/'environment/environment.json')==d['environment_sha256']==d['environment_sha256_after']
  assert '-DmaxHeartbeats=8000000' in d['command']
  guard=json.loads((scope/'environment/environment.json').read_text())['watchdog']
  assert guard['timeout_seconds']==240 and guard['rss_limit_bytes']==8589934592
 row={'module':m,'source':str(s),'source_sha256':sha(s),'first_object':str(o),'object_sha256':oh,'receipt':str(p),'receipt_sha256':sha(p),'source_snapshot':d['source_snapshot'],'log':d['log_path'],'log_sha256':d['log_sha256'],'environment_snapshot':d['environment_snapshot'],'environment_sha256':d['environment_sha256'],'driver_provenance':driver_provenance,'warnings':warnings}
 if not own:row.update(provider_source_commit=git_pin(s),provider_not_rebuilt=True)
 return row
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

def bind_supplier(m):
 o=first(m);scope=o.resolve().parent.parent
 candidates=[*source_index.get(m,[]),scope/'source'/(m+'.lean'),scope/(m+'.lean')]
 for src in dict.fromkeys(candidates):
  if not src.is_file():continue
  row=receipt_matches(m,src,o)
  if row:
   row.update(provider_source_commit=git_pin(src),provider_not_rebuilt=True)
   limits.extend({'module':m,'receipt':row['receipt'],'limitation':v} for v in row['legacy_limits'])
   return row
 raise AssertionError(('no source-stable first-provider receipt',m,str(o)))

rows=[bind(m,B/scope,True) for scope,m in cfg['owned']]+[bind(m,r,True) for m in cfg['extra_no_declaration_modules']]
gate=next(v for v in rows if v['module']==cfg['gate']);log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert cfg['boundary_marker'] in log
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==len(set(uses))==int(g[5])
ownmods={m for _,m in cfg['owned']}
selected=set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-ownmods
selected.update(cfg.get('extra_providers',[]))
libraries=[];providers=[]
for m in sorted(selected):
 if m.startswith(('DifferentialGeometry.','Mathlib.')):
  root=pathlib.Path(cfg['differential_geometry_source'] if m.startswith('DifferentialGeometry.') else cfg['mathlib_source'])
  s=root/(m.replace('.','/')+'.lean');o=first(m);assert s.is_file()
  libraries.append({'module':m,'primary_source':str(s),'source_sha256':sha(s),'first_object':str(o),'object_sha256':sha(o),'limitation':'Actual current primary library source and inherited first object separately pinned; no historical source/object equivalence or fresh library rebuild claimed.'})
 else:providers.append(bind_supplier(m))
raw=[]
for rel,pin in cfg['raw_source_pins']:
 p=repo/rel;git_pin(p,pin);raw.append({'file':str(p),'sha256':sha(p),'raw_commit':pin})
attempts=[]
for scope in sorted({scope for scope,_ in cfg['owned']}):
 for p in sorted((B/scope/'build').glob('*.json')):
  if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
  d=json.loads(p.read_text());assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
  assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
  attempts.append({'receipt':str(p),'sha256':sha(p),'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'source_changed':d.get('source_sha256_after')!=d['source_sha256'],'historical_only':d['module'] not in ownmods or not any(x['receipt']==str(p) for x in rows)})
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
aliases=[]
for m in ['NativeInteriorCharts','CapPairingCompletionCharts']:
 o=first(m);aliases.append({'module':m,'first_object':str(o),'sha256':sha(o),'boundary':'Inherited exact compatibility/alias cache retained, no fresh source-to-object rebuild claimed'})
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':rows,'selected_providers':providers,'selected_library_pins':libraries,'frozen_raw_source_pins':raw,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'legacy_driver_provenance_limits':limits,'alias_pins':aliases,'environment_sha256':sha(r/'environment/environment.json'),'lean_binary':env['lean'],'lean_sha256':sha(env['lean']),'lean_version':subprocess.check_output([env['lean'],'--version'],text=True).strip(),'whole_library_rebuilt':False,'new_independent_review':'PENDING; author does not independently accept own proof','scope_boundary':cfg['scope_boundary'],'original_theorem_complete':False}

# Preserve the complete parent search path and only the enumerated absent providers.
parent=json.loads((r/'environment/parent_environment.json').read_text())
assert sha(r/'environment/parent_environment.json')==env['immediate_parent_environment_sha256']
assert paths[:2]==[r/'objects',r/'source']
assert paths[2:]==list(map(pathlib.Path,parent['LEAN_PATH'].split(':')))+list(map(pathlib.Path,env['new_current_scope_providers']))
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert sha(r/'environment/environment.json')=='0d617e9c21e8d5f898d4f4f774cd180fc0db681944c1eab7de68d21ced2207cf'
assert sha(r/'environment/build.py')=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
for a in attempts:
 d=json.loads(pathlib.Path(a['receipt']).read_text())
 assert d['source_sha256']==d['source_sha256_after']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 assert d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')

# The orientation repair preserves every original non-import byte. The two
# Consumers warnings are inherited, visible and accepted ONLY for that reused module.
manifestpath=r/'environment/orientation_reuse/MANIFEST.json'
assert sha(manifestpath)=='ca5fc55142dab2b06831e98877f4d23942af65529d5854bf97461c897738945b'
manifest=json.loads(manifestpath.read_text())
without_import=lambda s:''.join(line for line in s.splitlines(keepends=True) if not line.startswith('import '))
for node in manifest['nodes']:
 s=pathlib.Path(node['selected_source']);d=pathlib.Path(node['destination_source'])
 assert sha(s)==node['selected_source_sha256'] and sha(d)==node['destination_source_sha256']
 assert without_import(s.read_text())==without_import(d.read_text())
 expected=s.read_text()
 for old,new in node['exact_import_replacements'].items():
  expected=expected.replace('import '+old+'\n','import '+new+'\n')
 assert expected==d.read_text()
 assert sha(node['receipt'])==node['receipt_sha256']
 assert first(node['new_module'])==pathlib.Path(node['object'])
 assert sha(node['object'])==node['object_sha256']
 assert node['warnings']==(2 if node['new_module']=='OriginalOrientationReuseConsumers' else 0)
assert len(manifest['nodes'])==7
assert manifest['final_stats']['whole_source_lines']==942
assert manifest['delegated_counters']['official_calls']==9
assert 'PREFLIGHT_MODULE_PRESENT OriginalOrientationReusePreflight' in log
assert sum(row['warnings'] for row in rows)==2

# Complete old-stage subtree retention, followed by the entire owned literal.
norm=lambda s:re.sub(r'\s+','',s)
def body(text,name):
 return text.split('def '+name,1)[1].split(' : Prop :=',1)[1].split('\ndef ',1)[0].split('\n#print',1)[0].split('\n/--',1)[0].strip()
target=(r/'source/OriginalNativeReadZeroTarget.lean').read_text()
main=(r/'source/OriginalNativeReadZeroMain.lean').read_text()
old=(B/'actual_adjacent_radial_read_class/source/AdjacentRadialReadClassTarget.lean').read_text()
stage=body(target,'originalNativeReadZeroStageProperty')
needle=' ∧\n          ∃hOld₂ : σ₂∈Icc α β,\n            nativeOriginalReadZeroProperty F c₂ c₃ hg p₂ hk₂ p₃ hk₃ α β Rband hOld₂ hOld₃ α hα B t ht Rt'
assert needle in stage
assert norm(stage.replace(needle,''))==norm(body(old,'adjacentRadialNativeReadProperty'))
def sub(s,m):
 return re.sub(r'(?<![\w.])('+'|'.join(map(re.escape,sorted(m,key=len,reverse=True)))+r')(?!\w)',lambda a:m[a.group(0)],s)
native=body(target,'nativeOriginalReadZeroProperty')
needle2='nativeOriginalReadZeroProperty F c₂ c₃ hg p₂ hk₂ p₃ hk₃ α β Rband hOld₂ hOld₃ α hα B t ht Rt'
expanded=stage.replace(needle2,sub(native,{'lo':'α','hi':'β'}))
original=body(target,'originalNativeReadZeroTarget')
needle3='originalNativeReadZeroStageProperty F c₂ c₃ ((c₃-c₂)/8) R.data.smooth p₂ hk₂ p₃ hk₃'
assert needle3 in original
expanded=original.replace(needle3,sub(expanded,{'g':'R.function','hg':'R.data.smooth','f₀':'R.bottom_function','f₁':'R.top_function','η':'((c₃-c₂)/8)'}))
literal=main.split('theorem actual_original_native_read_zero_literal :',1)[1].split(' :=\n  actual_original_native_read_zero',1)[0]
assert norm(literal)==norm(expanded)
core=(r/'source/OriginalNativeReadZeroCore.lean').read_text()
for token in ['original_puncture_simply_connected U R','exists_actual_full_level_orientation_of_simply_connected U g hg hsub α hrI hrB hrT','actual_original_adjacent_radial_native_read P U','hclassworking CoreSphere f₃t 2','actual_native_three_inverse_source_identity','actual_radial_zero_source_identity','actual_small_native_belt_band_shell','B.self α hα','collapseHomotopy Q₃ d₃ e₃ K','tube_incidence_parallel Q₃ d₃ e₃ O₂ d₂ z₂ ν']:
 assert token in core,token
v.update(orientation_reuse={'manifest':str(manifestpath),'sha256':sha(manifestpath),'whole_primary_bodies_exact':True,'only_enumerated_import_changes':7,'reused_modules':7,'reused_source_lines':942,'inherited_warnings_retained':2,'not_new_mathematics':True,'delegated_counters_preserved':manifest['delegated_counters'],'old_provenance_limits':manifest['old_provenance_evidence']},new_math_final_modules=4,new_math_final_warnings=0,accepted_final_modules=len(rows),complete_old_stage_native3_and_radial_property_retention=True,entire_owned_new_property_literal=True,administrative_launcher_failure={'path':str(r/'build/LAUNCHER_FAILURE.json'),'sha256':sha(r/'build/LAUNCHER_FAILURE.json'),'not_official_compiler_call':True},source_binder={'path':str(pathlib.Path(__file__).resolve()),'sha256':sha(__file__)})
v['new_independent_review']='Separate independent OTHER-source semantics in progress; own orientation reuse and inherited own proofs excluded, no independent fresh compiler claimed.'
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','official_compiler_calls','failed_attempts','guard_hits','accepted_final_modules']},indent=2))
print('selected providers',len(providers),'library',len(libraries),'legacy limits',len(limits))

