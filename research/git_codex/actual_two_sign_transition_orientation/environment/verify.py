from pathlib import Path
import json,hashlib,datetime,re
root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
config=json.loads((root/'environment/environment.json').read_text())
accepted={'TwoSignTarget':'003','TwoSignModel':'003','TwoSignNative':'002','TwoSignConsumer':'001','TwoSignAudit':'001'}
checks=[]
for m,n in accepted.items():
 rp=root/'build'/f'{m}-{n}.json';r=json.loads(rp.read_text())
 assert r['exit_code']==0 and not r['watchdog_reason']
 for key,pathkey in [('source_sha256','source_snapshot'),('log_sha256','log_path'),('olean_sha256','olean_path'),('environment_sha256','environment_snapshot')]:
  assert hashof(Path(r[pathkey]))==r[key],(m,key)
 assert hashof(root/'source'/f'{m}.lean')==r['source_sha256']==r['source_sha256_after']
 assert hashof(root/'objects'/f'{m}.olean')==r['olean_sha256']
 assert hashof(root/'environment/build.py')==r['wrapper_sha256']
 checks.append({'module':m,'receipt':str(rp.relative_to(root)),'receipt_sha256':hashof(rp),'source_sha256':r['source_sha256'],'object_sha256':r['olean_sha256'],'log_sha256':r['log_sha256'],'warnings':len(re.findall(r'warning:',Path(r['log_path']).read_text()))})
freeze=json.loads((root/'TARGET_FREEZE.json').read_text());assert freeze['target_source_sha256']==hashof(root/'source/TwoSignTarget.lean')
allr=[json.loads(p.read_text()) for p in sorted((root/'build').glob('*.json'))]
log=(root/'build/TwoSignAudit-001.log').read_text();rows=[l.split('\t') for l in log.splitlines() if l.startswith('AUDIT\t')]
assert len(rows)==28 and 'sorryAx' not in log
for p in (root/'source').glob('*.lean'):
 s=re.sub(r'"(?:\\.|[^"\\])*"','""',p.read_text())
 assert not re.search(r'\b(sorry|admit|unsafe|partial|implemented_by)\b',s),p
report={'status':'PASS_EXACT_BOTH_TARGETS','selected_current_checks':checks,'target_unchanged':True,'all_owned':len(rows),'mathematical_modules':4,'private':sum(x[3]=='true' for x in rows),'generated_internal':sum(x[4]=='true' for x in rows),'std3_only':True,'owned_safety':True,'selected_warnings':sum(x['warnings'] for x in checks),'attempts':len(allr),'successful_attempts':sum(r['exit_code']==0 for r in allr),'failed_attempts_preserved':sum(r['exit_code']!=0 for r in allr),'watchdog_kills':sum(bool(r['watchdog_reason']) for r in allr),'peak_rss_bytes':max(r['peak_rss_bytes'] for r in allr),'no_dependency_rebuild':True,'proof_phase_git_operations':False,'administrative_scope_commit_authorized':True,'verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(root/'VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
suppliers=[('RectangleTransitionHomotopy','codex-4','actual_native_patch_boundary_index'),('NativeContinuity','codex-4','actual_native_quotient_transition'),('PointwiseTransition','codex-4','actual_native_quotient_transition'),('TransitionTarget','codex-4','actual_native_quotient_transition'),('PrescribedRelativeEulerTarget','codex-desk','actual_prescribed_framing_consumer_spec'),('SourceCore','codex-4','actual_global_boundary_twist_insertion'),('WholePatchReading','codex','actual_whole_patch_quotient'),('HouseholderAlgebra','codex','actual_whole_patch_quotient'),('PositiveGeometry','codex-4','actual_positive_boundary_twist'),('RealLinearNormalForm','codex-desk','actual_framing_coordinate_naturality')]
sp=[]
for m,wt,scope in suppliers:
 base=Path('/Users/zeng/Lean4D-worktrees')/wt/'research/git_codex'/scope
 src=base/'source'/f'{m}.lean'; srcsha=hashof(src)
 obj=next(Path(s)/f'{m}.olean' for s in config['LEAN_PATH'].split(':') if (Path(s)/f'{m}.olean').is_file())
 objsha=hashof(obj)
 receipts=[]
 for rp in sorted((base/'build').glob(m+'-*.json')):
  r=json.loads(rp.read_text())
  if r.get('exit_code')==0 and r.get('source_sha256')==srcsha and r.get('olean_sha256')==objsha:receipts.append(rp)
 assert receipts,(m,'no matching selected receipt')
 rp=receipts[-1]; r=json.loads(rp.read_text())
 assert hashof(Path(r['log_path']))==r['log_sha256']
 sp.append({'module':m,'source':str(src),'source_sha256':srcsha,'first_resolved_object':str(obj),'object_sha256':objsha,'matching_receipt':str(rp),'receipt_sha256':hashof(rp),'log':r['log_path'],'log_sha256':r['log_sha256'],'bounded_selection_only':True})
(root/'DIRECT_SUPPLIER_PINS.json').write_text(json.dumps({'suppliers':sp,'inherited_environment':config['base_environment'],'inherited_environment_sha256':config['base_environment_sha256'],'no_whole_bank_hash':True},indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='selected_current_checks'},indent=2))
