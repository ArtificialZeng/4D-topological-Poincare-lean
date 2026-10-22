#!/usr/bin/env python3
"""Bind only owned receipts and selected suppliers; never rebuild or scan an object bank."""
import pathlib,json,hashlib,datetime,re
root=pathlib.Path(__file__).resolve().parent.parent
H=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
config=json.loads((root/'environment/environment.json').read_text())
paths=[pathlib.Path(x) for x in config['LEAN_PATH'].split(':')]
resolve=lambda m:next(p/pathlib.Path(*m.split('.')).with_suffix('.olean') for p in paths if (p/pathlib.Path(*m.split('.')).with_suffix('.olean')).exists())
mods=['MixedTripleTarget','MixedTripleSard','MixedTripleCompact','MixedTriplePatch','MixedTripleConsumer','AuditMixedTriple']
assert H(root/'source/MixedTripleTarget.lean')==json.loads((root/'TARGET_FREEZE.json').read_text())['source_sha256']
accepted=[];attempts=[]
for m in mods:
 src=root/'source'/f'{m}.lean'; obj=resolve(m); matches=[]
 for p in sorted((root/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text());log=pathlib.Path(j['log_path'])
  assert H(log)==j['log_sha256']
  assert H(j['source_snapshot'])==j['source_snapshot_sha256']
  assert H(j['environment_snapshot'])==j['environment_sha256']
  attempts.append(dict(receipt=str(p.relative_to(root)),receipt_sha256=H(p),exit_code=j['exit_code'],warnings=log.read_text().count('warning:'),watchdog_reason=j['watchdog_reason']))
  if j['exit_code']==0 and j['source_sha256']==H(src) and j.get('olean_sha256')==H(obj):matches.append((p,j))
 assert matches,(m,'no accepted source+object matching receipt')
 p,j=matches[-1]
 assert j['source_sha256_after']==H(src)
 accepted.append(dict(module=m,source=str(src.relative_to(root)),source_sha256=H(src),object=str(obj),object_sha256=H(obj),receipt=str(p.relative_to(root)),receipt_sha256=H(p),log=j['log_path'],log_sha256=j['log_sha256'],warnings=pathlib.Path(j['log_path']).read_text().count('warning:'),peak_rss_bytes=j['peak_rss_bytes']))
gate=pathlib.Path(accepted[-1]['log']).read_text()
assert 'ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in gate
assert 'EXACT_FROZEN_RAW_CORE_AND_EXPANDED_CONSUMER_PASS' in gate
n,p,g=map(int,re.search(r'COUNT\s+(\d+)\s+PRIVATE\s+(\d+)\s+INTERNAL\s+(\d+)',gate).groups())
verification=dict(status='LOCAL_PROOF_PASS_FINITE_TARGET_SPEC_ONLY_OPEN',observed_utc=now(),official_lean=config['lean'],owned_logical_modules=5,gate_module='AuditMixedTriple',all_owned_declarations=n,private=p,internal_generated=g,stdlib_axioms=['propext','Classical.choice','Quot.sound'],safety=True,exact_raw_core_and_expanded_consumer=True,accepted_warning_count=sum(x['warnings'] for x in accepted),accepted=accepted,all_attempts=attempts,failed_attempts_preserved=sum(x['exit_code']!=0 for x in attempts),supplier_rebuild=False,whole_bank_scan=False)
(root/'VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
base=pathlib.Path('/Users/zeng/Lean4D-worktrees')
ref=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
sources={
 'FixedSheetFiniteCoverConsumer':base/'codex-desk/research/git_codex/actual_fixed_sheet_finite_cover/source/FixedSheetFiniteCoverConsumer.lean',
 'FixedTriplePatchStep':base/'codex-2/research/git_codex/actual_triple_patch_step/source/FixedTriplePatchStep.lean',
 'FiniteTripleExclusionFinal':base/'codex-desk/research/git_codex/actual_finite_triple_exclusion/source/FiniteTripleExclusionFinal.lean',
 'ActualTriplePatchFamily':base/'codex-desk/research/git_codex/actual_local_triple_exclusion/source/ActualTriplePatchFamily.lean',
 'CompactParameterTube':base/'codex-desk/research/git_codex/finite_native_patch_family/source/CompactParameterTube.lean',
}


pins=[]
for m,s in sources.items():
 o=resolve(m);scope=s.parent.parent if s.parent.name=='source' else s.parent
 row=dict(module=m,role='direct_import' if m in ['FixedSheetFiniteCoverConsumer','FixedTriplePatchStep','FiniteTripleExclusionFinal'] else 'direct_used_theorem_supplier',source=str(s),source_sha256=H(s),first_resolved_object=str(o),real_object_path=str(o.resolve()),object_sha256=H(o))
 rs=[]
 for p in sorted((scope/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text())
  if j.get('exit_code')==0 and j.get('source_sha256')==H(s):
   if j.get('olean_sha256') and j['olean_sha256']!=H(o):continue
   rs.append((p,j))
 if rs:
  p,j=rs[-1];row.update(receipt=str(p),receipt_sha256=H(p),original_receipt_object_bound='olean_sha256' in j)
  log=pathlib.Path(j.get('log_path',str(p.with_suffix('.log'))))
  if log.exists():row.update(log=str(log),log_sha256=H(log))
  if j.get('log_sha256'):assert H(log)==j['log_sha256']
  if not j.get('olean_sha256'):row['limitation']='Historical successful receipt binds source but lacks original object hash; current selected object bytes pinned now, not retroactively authenticated.'
 else:row['limitation']='Current source and first-resolved object bytes pinned; no original matching source/object build receipt claimed here.'
 pins.append(row)
dgscope=base/'codex-2/research/git_codex/actual_local_pair_transversality'
dgver=dgscope/'SUPPLIER_VERIFICATION.json'
dgname='DifferentialGeometry.Topology.Manifold.TransversePerturbation'
dg=next(x for x in json.loads(dgver.read_text())['suppliers'] if x['module']==dgname)
dgsource=pathlib.Path(dg['source']); dgobject=resolve(dgname); dgreceipt=dgscope/dg['receipt']
assert H(dgsource)==dg['source_sha256']
assert H(dgobject)==dg['olean_sha256']
assert H(dgreceipt)==dg['receipt_sha256']
dr=json.loads(dgreceipt.read_text());assert dr['exit_code']==0
pins.append(dict(module=dgname,role='actual_chart_Sard_supplier',source=str(dgsource),source_sha256=H(dgsource),first_resolved_object=str(dgobject),real_object_path=str(dgobject.resolve()),object_sha256=H(dgobject),receipt=str(dgreceipt),receipt_sha256=H(dgreceipt),supplier_verification=str(dgver),supplier_verification_sha256=H(dgver),original_receipt_object_bound=True))
reference_sources=[
 base/'codex-desk/research/git_codex/actual_native_dual_clearing_next_spec/source/OriginalMixedPositionTarget.lean',
 base/'codex-desk/research/git_codex/actual_fixed_sheet_finite_preparation/source/FixedSheetPreparationTarget.lean',
 base/'codex-desk/research/git_codex/actual_fixed_sheet_finite_preparation/source/FixedSheetPreparationMain.lean',
 base/'codex-desk/research/git_codex/actual_generic_master_stability/source/GenericMasterStabilityTarget.lean',
 base/'codex-desk/research/git_codex/actual_finite_triple_exclusion/source/TripleMasterAlgebra.lean',
 base/'codex-desk/research/git_codex/actual_finite_triple_exclusion/source/FiniteTripleChoice.lean',
 base/'codex-desk/research/git_codex/actual_finite_triple_exclusion/source/TripleResidualStability.lean',
 base/'codex-desk/research/git_codex/actual_local_triple_exclusion/source/ActualTripleBumps.lean',
 base/'codex-desk/research/git_codex/actual_local_triple_exclusion/source/TripleDifferenceSard.lean',
]
(root/'SOURCE_PINS.json').write_text(json.dumps(dict(observed_utc=now(),supplier_commits={'fixed_sheet_cover':'9040ca494828caf1c753f087b08801013cc56c7f','local_triple':'d5a0feb80038e592686e5be22c71846c13bd384b','triple_step':'e94b0126b4459ede9db4b28d0e832e8c6cf69d07','generic_master_stability':'804bf40ecde87adec61ee700b1ca970299959b68'},scope_owned_module_bindings=accepted,selected_suppliers=pins,read_only_reference_sources=[dict(path=str(s),sha256=H(s),role='source_interface_inspection_only_not_reaudited') for s in reference_sources],no_supplier_edits=True,no_supplier_rebuild=True,no_all_bank_hash=True),indent=2)+'\n')

exclude={'MANIFEST.json','HOST_COMMIT_FILES.json'}
files={str(p.relative_to(root)):H(p) for p in sorted(root.rglob('*')) if p.is_file() and 'objects' not in p.relative_to(root).parts and p.name not in exclude and '__pycache__' not in p.parts}
(root/'MANIFEST.json').write_text(json.dumps(dict(status='LOCAL_PROOF_PASS_FINITE_TARGET_SPEC_ONLY_OPEN',files=files,self_excluded=sorted(exclude),objects_excluded=True),indent=2)+'\n')
(root/'HOST_COMMIT_FILES.json').write_text(json.dumps(dict(files=sorted([*files,'MANIFEST.json','HOST_COMMIT_FILES.json']),objects_excluded=True,exact_scope=str(root),git_status='READY_FOR_AUTHORIZED_SCOPE_ONLY_COMMIT'),indent=2)+'\n')
print(json.dumps(dict(all_owned=n,private=p if isinstance(p,int) else verification['private'],generated=g,warnings=verification['accepted_warning_count'],failed=verification['failed_attempts_preserved'],nonobject_files=len(files)+2),indent=2))
