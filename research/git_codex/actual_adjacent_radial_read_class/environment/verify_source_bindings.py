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
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==len(set(uses))==int(g[5])
ownmods={m for _,m in cfg['owned']}
selected=set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-ownmods
selected.update(cfg.get('extra_providers',[]))
providers=[bind(m) for m in sorted(selected)]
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
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':rows,'selected_providers':providers,'frozen_raw_source_pins':raw,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'legacy_driver_provenance_limits':limits,'alias_pins':aliases,'environment_sha256':sha(r/'environment/environment.json'),'lean_binary':env['lean'],'lean_sha256':sha(env['lean']),'lean_version':subprocess.check_output([env['lean'],'--version'],text=True).strip(),'whole_library_rebuilt':False,'new_independent_review':'PENDING; author does not independently accept own proof','scope_boundary':cfg['scope_boundary'],'original_theorem_complete':False}

# Parent is kept whole, with only the exact 3 absent current-scope pairs.
parent_path=r/'environment/parent_environment.json'
assert sha(parent_path)==env['immediate_parent_environment_sha256']
parent=json.loads(parent_path.read_text());expected=[]
for name in ['actual_original_adjacent_stage_read','actual_native_three_lower_read','actual_refined_adjacent_count_band']:
 expected.extend([B/name/'objects',B/name/'source'])
assert paths[:2]==[r/'objects',r/'source']
assert paths[2:]==list(map(pathlib.Path,parent['LEAN_PATH'].split(':')))+expected
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
for a in attempts:
 rr=json.loads(pathlib.Path(a['receipt']).read_text())
 assert rr['source_sha256']==rr['source_sha256_after']
 assert rr['wrapper_sha256']==sha(r/'environment/build.py')
 assert rr['environment_sha256']==rr['environment_sha256_after']==sha(r/'environment/environment.json')
text=(r/'source/AdjacentRadialReadClassTarget.lean').read_text()
main=(r/'source/AdjacentRadialReadClassMain.lean').read_text()
old=(B/'actual_original_adjacent_stage_read/source/OriginalAdjacentStageClassReadTarget.lean').read_text()
collapse=(B/'actual_radial_read_collapse/source/RadialReadCollapseTarget.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
def body(t,n):return t.split('def '+n,1)[1].split(' : Prop :=',1)[1].split('\ndef ',1)[0].split('\n#print',1)[0].strip()
oldbody=body(old,'adjacentStageClassReadProperty');newbody=body(text,'adjacentRadialNativeReadProperty')
needle='(nativeThreeWorkingReadProperty F W₃.A W₃.a hg p₃ hk₃ α β Rband hOld₃ B t ht readβ Rt ∧\n          sameStageRadialBandReadProperty F c₂ η hg W₂ p₂ hk₂ R₂ α β Rband hα B t ht Rt)'
assert needle in newbody
removed=newbody.replace(needle,'nativeThreeWorkingReadProperty F W₃.A W₃.a hg p₃ hk₃ α β Rband hOld₃ B t ht readβ Rt')
assert norm(removed)==norm(oldbody),'old entire stage/native3 subtree lost'
band=body(text,'sameBandRadialCollapseProperty');oldradial=body(collapse,'radialReadCollapseProperty')
pre=band.split('∧ ∀ (X : Type) [TopologicalSpace X] (f : C(X,FullLevel U g t))',1)[0].strip()
pre=pre.replace('  let _ := bandLevelChartedSpace Rband hg t ht\n','')
expected=oldradial.replace('∧ ∀ (X : Type)','∧ (∀ (X : Type)')+')'
assert norm(pre)==norm(expected),'old complete radialcollapse property lost'
# Exact recursive literal body design regenerated from the frozen current raw.
def sub(s,m):return re.sub(r'(?<![\w.])('+'|'.join(map(re.escape,sorted(m,key=len,reverse=True)))+r')(?!\w)',lambda a:m[a.group(0)],s)
stage=body(text,'sameStageRadialBandReadProperty');needle2='sameBandRadialCollapseProperty F W.A hg W.S T W.a p hk R₂\n        lo hi Rband hα B t ht Rt hrI hrB hrT'
assert needle2 in stage
stage=stage.replace(needle2,sub(band,{'A':'W.A','S':'W.S','a':'W.a','h₂':'hk','R':'R₂'}))
generic=body(text,'sameStageRadialBandReadTarget').replace('sameStageRadialBandReadProperty F c η hg W p hk R₂ lo hi Rband hα B t ht Rt',stage)
expanded=newbody.replace('sameStageRadialBandReadProperty F c₂ η hg W₂ p₂ hk₂ R₂ α β Rband hα B t ht Rt',sub(stage,{'W':'W₂','c':'c₂','p':'p₂','hk':'hk₂','lo':'α','hi':'β'}))
original=body(text,'originalAdjacentRadialNativeReadTarget').replace('adjacentRadialNativeReadProperty F c₂ c₃ ((c₃-c₂)/8) hg p₂ hk₂ p₃ hk₃',sub(expanded,{'η':'((c₃-c₂)/8)'}))
for name,b in [('actual_same_stage_radial_band_read',generic),('actual_original_adjacent_radial_native_read',original)]:
 actual=main.split('theorem '+name+'_literal :',1)[1].split(' :=\n  '+name,1)[0]
 assert norm(actual)==norm(b),'incomplete or changed literal '+name
ct=(r/'source/AdjacentRadialReadClassCore.lean').read_text()
for token in ['rcases W.facts with','fixedRoundingRadialSourceProperty_holds F W.A hg hsub','W.S W.E hE W.e hevalue W.a ha','actual_radial_read_collapse','hclass X (back.comp f) n','A₀.sublevels','hforward,hworking,hnew']:
 assert token in ct,token
v['complete_original_stage_and_native3_property_retention']='PASS; only final new conjunct removed returns exact old body'
v['complete_radial_collapse_property_retention']='PASS; only working-band atlas let and new ALLworking-source conjunct added; old ALLalpha-source clause remains'
v['recursive_complete_new_property_literals']='2 PASS; actual sameStage and sameBand fields fully inlined; inherited native3 property stays unchanged named old subtree'
v['old_input_provider_provenance_boundary']='ActualMorseInputs source/exit003 receipt plus current primary source/Git/object/adjacentlog independently pinned; historical object/log/source/driver/env coupling absent and not upgraded'
v['new_independent_review']='Not supplied; separate global role review does not accept this scope'

(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
print('selected_providers',len(providers),'legacy_driver_limits',len(limits))
