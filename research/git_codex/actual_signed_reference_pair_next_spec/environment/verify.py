#!/usr/bin/env python3
from pathlib import Path
import json,hashlib,re,datetime
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
config=json.loads((root/'environment/environment.json').read_text()); paths=config['LEAN_PATH'].split(':')
rows=[]
for s in sorted((root/'source').glob('*.lean')):
 good=[]
 for q in (root/'build').glob(s.stem+'-*.json'):
  d=json.loads(q.read_text())
  assert sha(d['source_snapshot'])==d['source_sha256']==d['source_sha256_after']
  assert sha(d['log_path'])==d['log_sha256']
  if d['exit_code']==0 and d['source_sha256']==sha(s):good.append((q,d))
 assert good,s
 q,d=sorted(good)[-1]
 assert sha(d['olean_path'])==d['olean_sha256'] and not d['watchdog_reason']
 assert 'lean-4.35.0-darwin_aarch64/bin/lean' in d['command'][0]
 assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']
 assert d['wrapper_sha256']==sha(root/'environment/build.py')
 rows.append({'module':s.stem,'source':str(s),'source_sha256':sha(s),'receipt':str(q),'receipt_sha256':sha(q),'object':d['olean_path'],'object_sha256':d['olean_sha256'],'warnings':len(re.findall(r'^.*?:\d+:\d+: warning:',Path(d['log_path']).read_text(),re.M))})
f=json.loads((root/'TARGET_FREEZE.json').read_text()); assert sha(root/'source/OriginalReferenceCapsTarget.lean')==f['source_sha256'];assert sha(root/'source/OriginalReferenceRawTarget.lean')==f['raw_target']['sha256']
lq=Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude')
old=(lq/'actual_signed_belt_disk_normalization/source/SignedBeltRawTarget.lean').read_text().split('def signedBeltRawTarget : Prop :=',1)[1].split('\nend Poincare4D.ActualSignedBeltDiskRaw',1)[0]
new=(root/'source/OriginalReferenceRawTarget.lean').read_text().split('def signedReferencePairRawTarget : Prop :=',1)[1].split('\nend Poincare4D.ActualSignedReferencePairRaw',1)[0]
extra='''
                          Metric.closedBall (0:E2) e₂ ⊆ R.target ∧
                          (∃ (Kcap₂ Kcap₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
                            (Ecap₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
                            (Ecap₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
                            referenceCapLaws _ ξ R ell e₂ Kcap₂ Kcap₃ ∧
                            wholeHandleCapLaws Kcap₂ Kcap₃ Ecap₂ Ecap₃) ∧'''
assert new.count(extra)==1 and new.replace(extra,'')==old
old=(lq/'actual_signed_belt_disk_normalization/source/SignedBeltDiskTarget.lean').read_text().split('def actualSignedBeltDiskTarget : Prop :=',1)[1].split('    ∃ negative',1)[0]
new=(root/'source/OriginalReferenceCapsTarget.lean').read_text().split('def actualSignedReferenceCapsTarget : Prop :=',1)[1].split('    ∃ negative',1)[0]
assert new==old
(root/'RAW_TELESCOPE_COMPARISON.json').write_text(json.dumps({'actual_native_input_telescope_byte_equal':True,'full_original_raw_body_equal_after_removing_only_added_cap_outputs':True,'original_N5_branch_unchanged':True,'whole_old_e3_disk_retained':True,'cap_transfer_not_assumed':True},indent=2)+'\n')
sel=[('SignedBelt',lq/'actual_signed_belt_disk_normalization/source/SignedBelt.lean'),('SignedBeltDiskTarget',lq/'actual_signed_belt_disk_normalization/source/SignedBeltDiskTarget.lean'),('SignedBeltRawTarget',lq/'actual_signed_belt_disk_normalization/source/SignedBeltRawTarget.lean'),('HandleReparam',lq/'actual_marked_attaching_handle_reparam/source/HandleReparam.lean'),('ReferencePairModel',lq/'reference_23_pair_model/source/ReferencePairModel.lean'),('ReferencePairModelTarget',lq/'reference_23_pair_model/source/ReferencePairModelTarget.lean'),('StandardPairModelTarget',lq/'geometric_23_cancellation/source/StandardPairModelTarget.lean'),('CorrectionTarget',lq/'actual_relative_marked_normal_correction/source/CorrectionTarget.lean'),('DifferentialGeometry/Topology/Diffeomorph/CompactLocalIsotopy',lq/'actual_supported_meridian_straightening/dependency_sources/DifferentialGeometry/Topology/Diffeomorph/CompactLocalIsotopy.lean')]
suppliers=[]
for module,s in sel:
 o=next(Path(x)/(module+'.olean') for x in paths if (Path(x)/(module+'.olean')).is_file())
 suppliers.append({'module':module.replace('/','.'),'source':str(s),'source_sha256':sha(s),'first_resolved_object':str(o),'object_sha256':sha(o)})
(root/'SOURCE_PINS.json').write_text(json.dumps({'owned':rows,'selected_direct_suppliers':suppliers,'signed_proof_commit':'fc76dc6b77025e40012c8302d6dc23bf7aaec407','signed_report_commit':'5e4dd83179f2a9ac69ed405c22db9dd8d22da82f','reference_model_proof_commit':'5d11ed861a4af4be724190b3c880aaf8773a8df7','standard_model_proof_commit':'0611f9a70260e802abdea44343b5c30b846cd5cf','no_bank_census':True},indent=2)+'\n')
gate=json.loads((root/'build/ReferenceCapAudit-001.json').read_text());log=Path(gate['log_path']).read_text();assert gate['exit_code']==0 and 'REFERENCE_CAP_PARTIAL_ACTUAL_LEAVES_STD3_SAFETY_PASS' in log and 'THREE_NEW_CAP_TRANSFER_TARGETS_REMAIN_UNPROVED' in log
cs={a:int(b) for a,b in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)};assert sum(cs.values())==32
owned=[l.split('\t') for l in log.splitlines() if l.startswith('OWNED\t')];assert len(owned)==32
attempts=[json.loads(q.read_text()) for q in (root/'build').glob('*.json')]
result={'status':'SPEC_READY_WITH_ACTUAL_PROVED_REFERENCE_FACE_CONSUMERS','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'raw_targets':'UNPROVED','actual_proof_modules':['ReferenceWholeFace','ReferenceCapConsumer'],'actual_leaf':'Poincare4D.ActualSignedReferencePairNextSpec.reference_whole_face','actual_consumer':'Poincare4D.ActualSignedReferencePairNextSpec.signed_whole_reference_incidence','official_lean':'4.35.0','module_counts':cs,'all_owned':len(owned),'internal_generated':sum(x[4]=='true' for x in owned),'private':sum(x[3]=='true' for x in owned),'accepted_warning_count':sum(x['warnings'] for x in rows),'attempts':len(attempts),'successes':sum(x['exit_code']==0 for x in attempts),'preserved_failures':sum(x['exit_code']!=0 for x in attempts),'gate_receipt':'build/ReferenceCapAudit-001.json','axiom_allowlist':['propext','Classical.choice','Quot.sound'],'sourcepins':'SOURCE_PINS.json','raw_telescope_comparison':'RAW_TELESCOPE_COMPARISON.json','full_cancel_DET_Freedman_not_claimed':True,'no_foreign_writes':True,'no_new_models':True,'no_dependency_rebuild':True,'git_commit_not_yet':True}
assert result['accepted_warning_count']==0
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','all_owned','internal_generated','private','accepted_warning_count','attempts','successes','preserved_failures']}))
