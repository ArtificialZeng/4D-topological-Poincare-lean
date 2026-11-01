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
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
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
  assert sha(scope/'environment/environment.json')==d['environment_sha256']==d['environment_sha256_after']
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
assert 'INTRINSIC_REAL_CHAIN_COEFFICIENTS_VOLUME_OUTWARD_ORIENTATION_AND_NORMAL_DERIVATIVE_NOT_ASSIGNED_COUNT' in log
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==len(set(uses))==int(g[5])
ownmods={m for _,m in cfg['owned']}
selected=set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-ownmods
selected.update(cfg.get('extra_providers',[]))
provider_legacy_limits=[]
def parent_binding(m):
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
raw=[]
for rel,pin in cfg['raw_source_pins']:
 p=repo/rel;git_pin(p,pin);raw.append({'file':str(p),'sha256':sha(p),'raw_commit':pin})
attempts=[]
for scope in sorted({scope for scope,_ in cfg['owned']}):
 for p in sorted((B/scope/'build').glob('*.json')):
  d=json.loads(p.read_text());assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
  assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
  attempts.append({'receipt':str(p),'sha256':sha(p),'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'source_changed':d.get('source_sha256_after')!=d['source_sha256'],'historical_only':d['module'] not in ownmods or not any(x['receipt']==str(p) for x in rows)})
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
aliases=[]
for m in ['NativeInteriorCharts','CapPairingCompletionCharts']:
 o=first(m);aliases.append({'module':m,'first_object':str(o),'sha256':sha(o),'boundary':'Inherited exact compatibility/alias cache retained, no fresh source-to-object rebuild claimed'})
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':rows,'selected_providers':providers,'selected_legacy_provider_limits':provider_legacy_limits,'frozen_raw_source_pins':raw,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'legacy_driver_provenance_limits':limits,'alias_pins':aliases,'environment_sha256':sha(r/'environment/environment.json'),'lean_binary':env['lean'],'lean_sha256':sha(env['lean']),'lean_version':subprocess.check_output([env['lean'],'--version'],text=True).strip(),'whole_library_rebuilt':False,'new_independent_review':'PENDING; author does not independently accept own proof','scope_boundary':cfg['scope_boundary'],'original_theorem_complete':False}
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
primary=json.loads((r/'environment/primary_reuse.json').read_text())
original=pathlib.Path(primary['primary_source']);local=r/'source'/(primary['local_module']+'.lean')
assert sha(original)==primary['primary_source_sha256']
assert sha(local)==primary['local_source_sha256']
patch=primary['explicit_mechanical_compatibility_patch']
assert local.read_text()==original.read_text().replace(patch['old'],patch['new'])
assert primary['local_module'] in ownmods and primary['copied_complete_source']
v['explicit_complete_primary_source_reuse']=primary
v['local_primary_reuse_module_count']=1
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
print('selected_providers',len(providers),'legacy_driver_limits',len(limits))
