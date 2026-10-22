#!/usr/bin/env python3
from pathlib import Path
import json,hashlib,re,datetime
p=Path(__file__).resolve().parent.parent
sha=lambda x:hashlib.sha256(Path(x).read_bytes()).hexdigest()
env=json.loads((p/'environment/environment.json').read_text());search=env['LEAN_PATH'].split(':')
rows=[];all_receipts=[]
for q in sorted((p/'build').glob('*.json')):
 d=json.loads(q.read_text());assert sha(d['source_snapshot'])==d['source_sha256']==d['source_sha256_after'];assert sha(d['log_path'])==d['log_sha256'];assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after'];assert d['wrapper_sha256']==sha(p/'environment/build.py');all_receipts.append((q,d))
for s in sorted((p/'source').glob('*.lean')):
 good=[(q,d) for q,d in all_receipts if d['module']==s.stem and d['exit_code']==0 and d['source_sha256']==sha(s)];assert good,s
 q,d=good[-1];assert not d['watchdog_reason'] and not d['timed_out'];assert 'lean-4.35.0-darwin_aarch64/bin/lean' in d['command'][0];assert sha(d['olean_path'])==d['olean_sha256']
 first=next(Path(x)/(s.stem+'.olean') for x in search if (Path(x)/(s.stem+'.olean')).is_file());assert sha(first)==d['olean_sha256']
 rows.append({'module':s.stem,'source':str(s),'source_sha256':sha(s),'receipt':str(q),'receipt_sha256':sha(q),'object':d['olean_path'],'object_sha256':d['olean_sha256'],'accepted_warnings':len(re.findall(r'^.*?:\d+:\d+: warning:',Path(d['log_path']).read_text(),re.M))})
f=json.loads((p/'TARGET_FREEZE.json').read_text());assert sha(p/'source/IncomingImmersedCapTarget.lean')==f['source_sha256'];tr=json.loads((p/'build/IncomingImmersedCapTarget-002.json').read_text());cr=json.loads((p/'build/IncomingImmersedCapCore-001.json').read_text());assert tr['finished_at']<cr['started_at']
t=(p/'source/IncomingImmersedCapTarget.lean').read_text();c=(p/'source/IncomingImmersedCapConsumer.lean').read_text();rhs=t.split('def actualIncomingImmersedCapTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualIncomingImmersedCap',1)[0].strip();assert c.split('theorem incoming_immersed_cap_expanded_raw_consumer :\n',1)[1].split(' := actualIncomingImmersedCapTarget_holds',1)[0].strip()==rhs
l=Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude');c2=Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex')
sel=[('IncomingMarkedCut',l/'actual_incoming_native_cut_nullity/source/IncomingMarkedCut.lean','4a0dad20c31a432c039f2bc4e056725755e4e219'),('IncomingMarkedChartConsumer',l/'actual_incoming_native_cut_nullity/source/IncomingMarkedChartConsumer.lean','cf491aa76'),('IncomingAtlas',l/'actual_explicit_incoming_seam_atlas/source/IncomingAtlas.lean','9aefa02ef'),('LocalAtlas',l/'actual_three_stage_smooth_atlas/source/LocalAtlas.lean','f5b2c1cb2bf505e74cbdc6a37f8e05fefff5227b'),('ImmersedCap',l/'native_torus_generator_immersed_cap/source/ImmersedCap.lean','77d5c990f92501b4528867885720352fd025d806'),('CapCollarify',l/'native_torus_generator_immersed_cap/source/CapCollarify.lean','77d5c990f92501b4528867885720352fd025d806'),('ManifoldCompletionConsumer',c2/'manifold_relative_completion/source/ManifoldCompletionConsumer.lean','4314ab28f5a39b5aae46fc12397c0f1d4a37c1a0')]
sup=[]
for mod,s,commit in sel:
 o=next(Path(x)/(mod+'.olean') for x in search if (Path(x)/(mod+'.olean')).is_file());x={'module':mod,'source':str(s),'source_sha256':sha(s),'first_resolved_object':str(o),'object_sha256':sha(o),'source_commit':commit}
 rr=[]
 for q in (s.parent.parent/'build').glob(mod+'-*.json'):
  d=json.loads(q.read_text())
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s) and d.get('olean_sha256',d.get('object_sha256'))==sha(o):rr.append(q)
 if rr:x['matching_receipt']=str(sorted(rr)[-1]);x['matching_receipt_sha256']=sha(sorted(rr)[-1])
 else:x['receipt_note']='No matching legacy receipt schema found in named scope; current source and accepted first object pinned; no receipt invented'
 sup.append(x)
(p/'SOURCE_PINS.json').write_text(json.dumps({'owned':rows,'selected_direct_suppliers':sup,'no_whole_bank_census':True},indent=2)+'\n')
g=json.loads((p/'build/IncomingImmersedCapAudit-001.json').read_text());log=Path(g['log_path']).read_text();assert g['exit_code']==0 and 'ACTUAL_INCOMING_IMMERSED_CAP_ALL_OWNED_STD3_SAFETY_PASS' in log;cs={a:int(b) for a,b in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)};rr=[x.split('\t') for x in log.splitlines() if x.startswith('OWNED\t')];assert len(rr)==sum(cs.values())==7
v={'status':'PROVED_ORIGINAL_INCOMING_NATIVE_IMMERSED_CAP_WITH_COMPACT_LITERAL_COLLAR','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'raw_target':'Poincare4D.ActualIncomingImmersedCap.actualIncomingImmersedCapTarget','producer':'Poincare4D.ActualIncomingImmersedCap.actualIncomingImmersedCapTarget_holds','raw_consumer':'Poincare4D.ActualIncomingImmersedCap.incoming_immersed_cap_expanded_raw_consumer','official_lean':'4.35.0','source_pins':'SOURCE_PINS.json','frozen_before_core':True,'expanded_raw_byte_equal':True,'module_counts':cs,'all_owned':7,'internal_generated':sum(x[4]=='true' for x in rr),'private':sum(x[3]=='true' for x in rr),'accepted_warnings':sum(x['accepted_warnings'] for x in rows),'compiler_attempts':len(all_receipts),'successes':sum(d['exit_code']==0 for _,d in all_receipts),'compiler_failures_preserved':sum(d['exit_code']!=0 for _,d in all_receipts),'admin_wrapper_failures_preserved':1,'gate_receipt':'build/IncomingImmersedCapAudit-001.json','axiom_allowlist':['propext','Classical.choice','Quot.sound'],'no_dependency_rebuild':True,'no_model_dispatch':True,'not_claimed':['global disk embedding','smooth immersed compression sphere','parallel/separation or prescribed framing','algebraic dual','DET/Casson standardness/final Poincare']}
assert v['accepted_warnings']==3
(p/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps(v))
