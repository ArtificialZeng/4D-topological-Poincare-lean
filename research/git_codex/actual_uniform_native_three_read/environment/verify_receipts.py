#!/usr/bin/env python3
"""Source-bound accepted Lean receipts and selected first-provider provenance; no library rebuild."""
import datetime,hashlib,json,pathlib,re,subprocess
r=pathlib.Path(__file__).resolve().parent.parent
repo=r.parents[2];B=repo/'research/git_codex'
cfg=json.loads((r/'environment/verification_config.json').read_text())

env=json.loads((r/'environment/environment.json').read_text())
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()

paths=list(map(pathlib.Path,env['LEAN_PATH'].split(':')))
parent=json.loads((r/'environment/parent_environment.json').read_text())
supp=env['own_explicit_nonshadowing_supplement']
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')+supp
assert env['explicit_nonshadowing_supplement']==parent['explicit_nonshadowing_supplement']
parent_names={str(f.relative_to(pp)) for pp in map(pathlib.Path,parent['LEAN_PATH'].split(':')) if pp.is_dir() for f in pp.rglob('*.olean')}
for pp in map(pathlib.Path,supp):
 assert all(str(f.relative_to(pp)) not in parent_names for f in pp.rglob('*.olean')),('new choice suffix shadows parent',pp)
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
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
 sources=[scope/'source'/(m+'.lean')] if scope else [o.resolve().parent.parent/'source'/(m+'.lean'),o.resolve().parent.parent/(m+'.lean'),o.parent.parent/'source'/(m+'.lean'),o.parent.parent/(m+'.lean')]+source_index.get(m,[])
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
  assert warnings==0 and d.get('raw_exit_code')==0
  assert o==scope/'objects'/(m+'.olean')
  assert d['environment_sha256']==d['environment_sha256_after']
  snapenv=json.loads(pathlib.Path(d['environment_snapshot']).read_text())
  ss=snapenv.get('own_explicit_nonshadowing_supplement',[])
  assert ss in [[],supp],('unexpected historical own supplement',m,ss)
  assert snapenv['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')+ss
  assert snapenv['watchdog']==parent['watchdog'] and snapenv['explicit_module_aliases']==parent['explicit_module_aliases']
  assert snapenv['explicit_nonshadowing_supplement']==parent['explicit_nonshadowing_supplement']
  assert snapenv['lean']==env['lean']
  assert '-DmaxHeartbeats=8000000' in d['command']
  guard=json.loads((scope/'environment/environment.json').read_text())['watchdog']
  assert guard['timeout_seconds']==240 and guard['rss_limit_bytes']==8589934592
 row={'module':m,'source':str(s),'source_sha256':sha(s),'first_object':str(o),'object_sha256':oh,'receipt':str(p),'receipt_sha256':sha(p),'source_snapshot':d['source_snapshot'],'log':d['log_path'],'log_sha256':d['log_sha256'],'environment_snapshot':d['environment_snapshot'],'environment_sha256':d['environment_sha256'],'driver_provenance':driver_provenance,'warnings':warnings}
 if not own:row.update(provider_source_commit=git_pin(s),provider_not_rebuilt=True)
 return row
rows=[bind(m,B/scope,True) for scope,m in cfg['owned']]
gate=next(v for v in rows if v['module']==cfg['gate']);log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert cfg['boundary_marker'] in log
assert 'INTRINSIC_WHOLE_OLD_UNIFORM_ROW_NATIVE_K_HK_N_LES_AND_SAME_STAGE_RADIAL_ALL_ROWS_SAME_WITNESSES_EXACT_FORGET_TYPES' in log
core_implementation_mappings=re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+) (\S+)$',log,re.M)
assert all(m.startswith(('Init.','Lean.')) for m,_,_ in core_implementation_mappings)
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==len(set(uses))==int(g[5])
ownmods={m for _,m in cfg['owned']}
selected=set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-ownmods
selected.update(cfg.get('extra_providers',[]))
provider_legacy_limits=[]
def frozen_review_binding(m):
 """Bind a selected old provider by its actual frozen fresh-build evidence schema."""
 spec=cfg['frozen_review_providers'][m]
 root=pathlib.Path(spec['root']);review=root/spec['review_directory']
 freeze=review/'REVIEW_FREEZE.json'
 assert sha(freeze)==spec['freeze_sha256']
 git_pin(freeze,spec['freeze_commit'])
 frozen=json.loads(freeze.read_text())
 evidence={}
 for rel in ['evidence/runs.json','evidence/verification.json','evidence/fresh-object-hashes.json',
             'evidence/hashes-before.json','evidence/hashes-after.json','evidence/environment.json',
             'evidence/'+m+'.log','verify.py']:
  p=review/rel;key=str(p.relative_to(root))
  assert key in frozen and sha(p)==frozen[key],('changed frozen peer evidence',m,rel)
  evidence[rel]={'path':str(p),'sha256':sha(p)}
 verification=json.loads((review/'evidence/verification.json').read_text())
 assert verification['pass'] and verification['independent_review']
 assert verification['new_target_objects_rebuilt_from_absent'] and not verification['new_target_fallbacks']
 sr=verification['source_order'][m];src=root/sr;sh=sha(src)
 assert verification['sources'][sr]==sh
 before=json.loads((review/'evidence/hashes-before.json').read_text())
 after=json.loads((review/'evidence/hashes-after.json').read_text())
 assert before[sr]==after[sr]==sh
 obj=first(m);oh=sha(obj)
 fresh=json.loads((review/'evidence/fresh-object-hashes.json').read_text())
 assert fresh[str(obj.relative_to(root))]==oh
 runs=json.loads((review/'evidence/runs.json').read_text())
 run=next(x for x in runs if x['stage']==m)
 assert run['exit_code']==run['warnings']==run['diagnostic_bytes']==0
 cmd=run['command'];assert str(src) in cmd and cmd[cmd.index('-o')+1]==str(obj)
 assert cmd[0]==env['lean'] and not (review/('evidence/'+m+'.log')).read_bytes()
 current=pathlib.Path(spec['current_source'])
 assert sha(current)==sh
 return {'module':m,'source':str(current),'source_sha256':sh,'source_git_commit':git_pin(current),
  'historically_compiled_source':str(src),'historical_source_git_commit':git_pin(src),
  'first_object':str(obj),'object_sha256':oh,'provider_not_rebuilt':True,
  'binding_kind':'EXACT_FROZEN_INDEPENDENT_FRESH_BUILD_WITH_SOURCE_BEFORE_AFTER_AND_FRESH_OBJECT_HASH',
  'review_freeze':str(freeze),'review_freeze_sha256':sha(freeze),'review_freeze_commit':spec['freeze_commit'],
  'evidence':evidence,'historical_successful_command':cmd,
  'boundary':'Selected provider genuinely source/object/log bound by old independent review. This is not a fresh provider rebuild or an independent review of the present six-module candidate.'}
def periodic_frozen_binding(m):
 spec=cfg['frozen_periodic_review_providers'][m]
 root=pathlib.Path(spec['root']);review=root/spec['review_directory'];freeze=review/'FINAL_REVIEW_FREEZE.json'
 assert sha(freeze)==spec['freeze_sha256'];git_pin(freeze,spec['freeze_commit'])
 frozen=json.loads(freeze.read_text());assert frozen['nonauthor_review'] and m not in frozen['reviewer_authored_targets']
 evidence={}
 for name in ['SOURCE_FREEZE.json','verification.json','runs.json','fresh-object-identities.json','hashes-before.json','hashes-after.json','environment.json',m+'.log','verify.py']:
  p=review/name;rel=str(p.relative_to(root));assert frozen['artifacts'][rel]==sha(p),(m,name)
  evidence[name]={'path':str(p),'sha256':sha(p)}
 v=json.loads((review/'verification.json').read_text());assert v['pass'] and m in v['source_order']
 src=root/v['sources'][m]['source'];sh=sha(src)
 assert sh==v['sources'][m]['sha256']==frozen['sources'][str(src.relative_to(root))]
 before=json.loads((review/'hashes-before.json').read_text());after=json.loads((review/'hashes-after.json').read_text())
 assert before[str(src.relative_to(root))]==after[str(src.relative_to(root))]==sh
 obj=first(m);oh=sha(obj);fresh=json.loads((review/'fresh-object-identities.json').read_text())[m]
 assert fresh['source']==str(src.relative_to(root)) and fresh['source_sha256']==sh
 assert root/fresh['object']==obj and fresh['sha256']==oh and fresh['equals_author_certified']
 run=next(x for x in json.loads((review/'runs.json').read_text()) if x['stage']==m)
 assert run['exit_code']==run['warnings']==run['output_bytes']==0 and run['output_initially_absent']
 assert run['source_sha256']==sh and run['output_sha256']==oh
 cmd=run['command'];assert cmd[0]==env['lean'] and str(src) in cmd and cmd[cmd.index('-o')+1]==str(obj)
 assert not (review/(m+'.log')).read_bytes()
 current=pathlib.Path(spec['current_source']);assert sha(current)==sh
 return {'module':m,'source':str(current),'source_sha256':sh,'source_git_commit':git_pin(current),
  'historically_compiled_source':str(src),'historically_compiled_source_git_commit':git_pin(src),
  'first_object':str(obj),'object_sha256':oh,'provider_not_rebuilt':True,
  'binding_kind':'EXACT_FROZEN_PERIODIC014_INDEPENDENT_FRESH_OBJECT_EVIDENCE',
  'review_freeze':str(freeze),'review_freeze_sha256':sha(freeze),'review_freeze_commit':spec['freeze_commit'],
  'evidence':evidence,'historical_successful_command':cmd,
  'boundary':'Selected inherited ScalarBandSign source/object bound by exact prior independent fresh-build evidence. No new library rebuild or independent review of current S8 candidate is claimed.'}

def explicit_donor_binding(m):
 manifest=r/'environment/DONOR_PROVIDER_PINS.json'
 assert sha(manifest)==cfg['explicit_donor_manifest_sha256']
 git_pin(B/'actual_model_zero_cocore_axis/environment/DONOR_PROVIDER_PINS.json',cfg['explicit_donor_manifest_source_commit'])
 d=json.loads(manifest.read_text());row=next(q for q in d['pins'] if q['module']==m)
 src=pathlib.Path(row['source']);obj=pathlib.Path(row['object']);rp=pathlib.Path(row['receipt'])
 assert first(m)==obj and sha(src)==row['source_sha256'] and sha(obj)==row['object_sha256']
 assert sha(rp)==row['receipt_sha256']
 rd=json.loads(rp.read_text())
 assert rd['exit_code']==0 and not rd.get('watchdog_reason') and not rd.get('timed_out')
 assert rd['source_sha256']==sha(src)==rd.get('source_sha256_after',sha(src))
 assert (rd.get('olean_sha256') or rd.get('object_sha256'))==sha(obj)
 for field,digest in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:
  if row.get(field):assert sha(row[field])==row[digest]
 assert sha(row['source_snapshot'])==sha(src)
 if row.get('log_path'):assert not re.search('error:|sorryAx',pathlib.Path(row['log_path']).read_text())
 limits=row.get('legacy_limits',[])
 if limits:provider_legacy_limits.append({'module':m,'receipt':str(rp),'limitations':limits})
 return {'module':m,'source':str(src),'source_sha256':sha(src),'source_git_commit':git_pin(src),'first_object':str(obj),'object_sha256':sha(obj),'existing_receipt':str(rp),'receipt_sha256':sha(rp),'source_snapshot':row.get('source_snapshot'),'log':row.get('log_path'),'log_sha256':row.get('log_sha256'),'provider_not_rebuilt':True,'exact_historical_source_object_digest':True,'legacy_provenance_limits':limits,'binding_kind':'EXPLICIT_EXISTING_NONSHADOWING_RADIAL_DONOR_WITH_EXACT_SOURCE_OBJECT_RECEIPT_AND_SNAPSHOT_NO_FABRICATED_DRIVER_OR_ENV'}

def parent_binding(m):
 if m in cfg.get('explicit_donor_modules',[]):return explicit_donor_binding(m)
 if m in cfg.get('frozen_periodic_review_providers',{}):return periodic_frozen_binding(m)
 if m in cfg.get('frozen_review_providers',{}):return frozen_review_binding(m)
 try:return bind(m)
 except AssertionError as exc:
  msg=exc.args[0]
  if not isinstance(msg,tuple) or msg[0]!='no actual source/object receipt':raise
 obj=first(m);scope=obj.resolve().parent.parent
 candidates=[scope/'source'/(m+'.lean'),scope/(m+'.lean')]+source_index.get(m,[])
 for pattern in ['*/research/git_codex/*/source/'+m+'.lean','*/research/git_codex/*/'+m+'.lean']:
  candidates += list(pathlib.Path('/Users/zeng/Lean4D-worktrees').glob(pattern))
 matches=[]
 for src in dict.fromkeys(candidates):
  if not src.is_file():continue
  sc=src.parent.parent if src.parent.name=='source' else src.parent
  for rp in (sc/'build').glob(m+'-*.json'):
   rd=json.loads(rp.read_text())
   if rd.get('exit_code')==0 and rd.get('source_sha256')==sha(src) and rd.get('source_sha256_after',sha(src))==sha(src):
    recorded=rd.get('olean_sha256') or rd.get('object_sha256')
    if recorded and recorded!=sha(obj):continue
    matches.append((src,rp,rd,sc==scope))
 assert matches,('no preserved successful source-stable provider receipt',m,str(obj))
 src,rp,rd,_=max(matches,key=lambda x:(x[3],x[1].name))
 pin=git_pin(src)
 snap=pathlib.Path(rd['source_snapshot']) if rd.get('source_snapshot') else rp.with_suffix('.source.lean.txt')
 if snap.exists():assert sha(snap)==sha(src)
 logp=pathlib.Path(rd['log_path']) if rd.get('log_path') else rp.with_suffix('.log')
 if logp.exists():
  log=logp.read_text();assert not re.search('error:|sorryAx',log)
  if rd.get('log_sha256'):assert sha(logp)==rd['log_sha256']
 else:logp=None
 boundary=[]
 if not (rd.get('olean_sha256') or rd.get('object_sha256')):
  boundary.append('legacy receipt records stable successful source, but no historical object digest; current inherited first object pinned, no fresh source-to-object rebuild claimed')
 if not rd.get('wrapper_sha256'):boundary.append('legacy receipt records no historical driver hash')
 if not rd.get('environment_snapshot'):boundary.append('legacy receipt has no immutable environment snapshot field; its original receipt bytes and current frozen parent environment preserved')
 if boundary:provider_legacy_limits.append({'module':m,'receipt':str(rp),'limitations':boundary})
 return {'module':m,'source':str(src),'source_sha256':sha(src),'source_git_commit':pin,'first_object':str(obj),'object_sha256':sha(obj),'existing_receipt':str(rp),'receipt_sha256':sha(rp),'source_snapshot':str(snap) if snap.exists() else None,'log':str(logp) if logp else None,'log_sha256':sha(logp) if logp else None,'provider_not_rebuilt':True,'legacy_provenance_limits':boundary}
library_selected={m for m in selected if m.startswith(('DifferentialGeometry.','Mathlib.'))}
providers=[parent_binding(m) for m in sorted(selected-library_selected)]

# No prior full-original tuple is replaced by these generic dictionary targets.

raw=[]
for rel,pin in cfg['raw_source_pins']:
 p=repo/rel;git_pin(p,pin);raw.append({'file':str(p),'sha256':sha(p),'raw_commit':pin})
attempts=[]
administrative_artifacts=[]
for scope in sorted({scope for scope,_ in cfg['owned']}):
 for p in sorted((B/scope/'build').glob('*.json')):
  if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):
   administrative_artifacts.append({'file':str(p),'sha256':sha(p),'kind':'preserved administrative handoff, not an official compiler receipt'})
   continue
  d=json.loads(p.read_text());assert d['module']==p.stem.rsplit('-',1)[0]
  assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
  assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
  attempts.append({'receipt':str(p),'sha256':sha(p),'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'source_changed':d.get('source_sha256_after')!=d['source_sha256'],'historical_only':d['module'] not in ownmods or not any(x['receipt']==str(p) for x in rows)})
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
aliases=[]
for m in ['NativeInteriorCharts','CapPairingCompletionCharts']:
 o=first(m);aliases.append({'module':m,'first_object':str(o),'sha256':sha(o),'boundary':'Inherited exact compatibility/alias cache retained, no fresh source-to-object rebuild claimed'})
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':rows,'selected_providers':providers,'selected_legacy_provider_limits':provider_legacy_limits,'frozen_raw_source_pins':raw,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'attempts_preserved':attempts,'administrative_handoffs_preserved':administrative_artifacts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'legacy_driver_provenance_limits':limits,'alias_pins':aliases,'environment_sha256':sha(r/'environment/environment.json'),'lean_binary':env['lean'],'lean_sha256':sha(env['lean']),'lean_version':subprocess.check_output([env['lean'],'--version'],text=True).strip(),'whole_library_rebuilt':False,'new_independent_review':'PENDING; author does not independently accept own proof','scope_boundary':cfg['scope_boundary'],'original_theorem_complete':False}
v['inherited_core_implementation_mappings']=[{'module':m,'declaration':n,'existing_runtime_implementation':i} for m,n,i in core_implementation_mappings]
v['inherited_core_implementation_boundary']=cfg['inherited_core_implementation_boundary']
# Preserve the exact already archived limitations/counters of the immediately
# preceding author packet; these are not renamed as fresh provider evidence.
prior=cfg.get('preserved_prior_packet_verification')
if prior:
 pp=pathlib.Path(prior['path']);assert sha(pp)==prior['sha256']
 pv=json.loads(pp.read_text())
 names={x['module'] for x in pv['selected_legacy_provider_limits']}
 inherited=[]
 for row in pv['selected_providers']:
  if row['module'] not in names:continue
  obj=first(row['module']);assert sha(obj)==row['object_sha256'],('old inherited first object changed',row['module'])
  inherited.append({'module':row['module'],'current_first_object':str(obj),'object_sha256':sha(obj),'historical_binding':row})
 v['preserved_prior_packet']={**prior,'legacy_limits':pv['selected_legacy_provider_limits'],
  'same_inherited_first_objects':inherited,'official_compiler_calls':pv['official_compiler_calls'],
  'failed_attempts':pv['failed_attempts'],'guard_hits':pv['guard_hits'],
  'boundary':'Exact already archived old packet remains immutable. Historical limits stay explicit. No fresh old-provider/library rebuild or independent review is claimed.'}

library=[]
for m in sorted(set(cfg.get('selected_library_modules',[]))|library_selected):
 root=cfg['differential_geometry_source'] if m.startswith('DifferentialGeometry.') else cfg['mathlib_source']
 src=pathlib.Path(root)/(m.replace('.','/')+'.lean');obj=first(m)
 library.append({'module':m,'primary_source':str(src),'source_sha256':sha(src),'inherited_first_object':str(obj),'object_sha256':sha(obj),'boundary':'Primary installed library source and inherited first object pinned independently; no fresh library rebuild or historical source/object equality claimed'})
overlay=pathlib.Path(cfg['inherited_overlay_map']);assert sha(overlay)==cfg['inherited_overlay_map_sha256']
overlay_data=json.loads(overlay.read_text())
for row in library:
 if not row['module'].startswith('DifferentialGeometry.'):continue
 frag=row['module'].replace('.','/')+'.olean';matches=[]
 for old in overlay_data['suppliers']:
  if frag not in old.get('paths',[]):continue
  obj=pathlib.Path(old['root'])/frag
  if obj.is_file() and sha(obj)==row['object_sha256']:matches.append({'old_root':old['root'],'current_same_object':str(obj),'object_sha256':sha(obj)})
 assert matches,('Selected library object lost existing inherited overlay provenance',row['module'])
 row['existing_overlay_object_matches']=matches
 row['overlay_map']=str(overlay);row['overlay_map_sha256']=sha(overlay)
v['selected_library_pins']=library
native_raw=r/'source/UniformNativeThreeTarget.lean'
radial_raw=r/'source/UniformNativeRadialTarget.lean'
nb=native_raw.read_text().split('Rband) : Prop :=\n',1)[1].split('\n/-- Original geometry')[0].strip()
rb=radial_raw.read_text().split('Rband) : Prop :=\n',1)[1].split('\n/-- Entire original uniform')[0].strip()
addition="      sameStageRadialBandReadProperty F c₂ η hg W₂ p₂ hk₂ (R₂ p₂ hk₂)\n        α β Rband hα B t ht (Rt p₂ hk₂) ∧\n"
assert rb.count(addition)==1 and rb.replace(addition,'')==nb
preserves=re.findall(r'^PRESERVES (\S+) (\S+)$',log,re.M)
assert len(preserves)==2
v['exact_old_native_body_retention']={'native_raw_source_sha256':sha(native_raw),'radial_raw_source_sha256':sha(radial_raw),'removing_only_one_added_per_row_radial_conjunct_restores_exact_native_property_body':True,'kernel_checked_whole_old_target_preservation_consumers':preserves,'boundary':'Same witness constructors retained, no existential old pairwise producer invoked to reselect data. Closure includes real producers, complete literals and these exact preservation consumers.'}
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
print('selected_providers',len(providers),'legacy_driver_limits',len(limits))
