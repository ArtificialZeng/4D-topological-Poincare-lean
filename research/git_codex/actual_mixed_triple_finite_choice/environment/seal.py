#!/usr/bin/env python3
"""Bind only owned receipts and selected suppliers; never rebuild or scan an object bank."""
import pathlib,json,hashlib,datetime,re
root=pathlib.Path(__file__).resolve().parent.parent
H=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
config=json.loads((root/'environment/environment.json').read_text())
paths=[pathlib.Path(x) for x in config['LEAN_PATH'].split(':')]
resolve=lambda m:next(p/pathlib.Path(*m.split('.')).with_suffix('.olean') for p in paths if (p/pathlib.Path(*m.split('.')).with_suffix('.olean')).exists())
mods=['MixedTripleChoiceTarget','MixedTripleChoiceAlgebra','MixedTripleProcessed','MixedTripleChoiceCore','MixedTripleChoiceConsumer','AuditMixedTripleChoice']
assert H(root/'source/MixedTripleChoiceTarget.lean')==json.loads((root/'TARGET_FREEZE.json').read_text())['source_sha256']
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
verification=dict(status='ACTUAL_FINITE_CHOOSER_EXACT_RAW_PROOF_PASS',observed_utc=now(),official_lean=config['lean'],owned_logical_modules=5,gate_module='AuditMixedTripleChoice',all_owned_declarations=n,private=p,internal_generated=g,stdlib_axioms=['propext','Classical.choice','Quot.sound'],safety=True,exact_raw_core_and_expanded_consumer=True,accepted_warning_count=sum(x['warnings'] for x in accepted),accepted=accepted,all_attempts=attempts,failed_attempts_preserved=sum(x['exit_code']!=0 for x in attempts),supplier_rebuild=False,whole_bank_scan=False)
(root/'VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
base=pathlib.Path('/Users/zeng/Lean4D-worktrees')
ref=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
sources={
 'MixedTripleCoverTarget':base/'codex-desk/research/git_codex/actual_mixed_triple_cover_next_spec/source/MixedTripleCoverTarget.lean',
 'MixedTripleConsumer':base/'codex-desk/research/git_codex/actual_mixed_triple_next_spec/source/MixedTripleConsumer.lean',
 'TripleMasterAlgebra':base/'codex-desk/research/git_codex/actual_finite_triple_exclusion/source/TripleMasterAlgebra.lean',
 'FiniteTransverseChoice':base/'codex-2/research/git_codex/actual_finite_self_transversality/source/FiniteTransverseChoice.lean',
 'FinitePatchPrefixEquations':base/'codex-desk/research/git_codex/finite_native_patch_family/source/FinitePatchPrefixEquations.lean',
}


pins=[]
for m,s in sources.items():
 o=resolve(m);scope=s.parent.parent if s.parent.name=='source' else s.parent
 row=dict(module=m,role='direct_import' if m != 'FinitePatchPrefixEquations' else 'selected_actual_prefix_algebra_supplier',source=str(s),source_sha256=H(s),first_resolved_object=str(o),real_object_path=str(o.resolve()),object_sha256=H(o))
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
(root/'SOURCE_PINS.json').write_text(json.dumps(dict(observed_utc=now(),supplier_commits={'fixed_sphere_local_step':'0a6831c4f3194d2a5b1701a84d4241053da25363','frozen_mixed_cover_record':'f5fa14bb225cca237307efc0eacf0c8024ad7e34','old_triple_master_algebra':'75cfbff08e604c08cab45b1c5d676d6a46a23154','old_finite_self_choice':'fd91641443e8803220a30bf4622689eccee1f31c','actual_finite_patch_family':'ebb34ed86d446956c57fbdedb3faaf793802c251'},scope_owned_module_bindings=accepted,selected_suppliers=pins,no_supplier_edits=True,no_supplier_rebuild=True,no_all_bank_hash=True),indent=2)+'\n')
exclude={'MANIFEST.json','HOST_COMMIT_FILES.json'}
files={str(p.relative_to(root)):H(p) for p in sorted(root.rglob('*')) if p.is_file() and 'objects' not in p.relative_to(root).parts and p.name not in exclude and '__pycache__' not in p.parts}
(root/'MANIFEST.json').write_text(json.dumps(dict(status='ACTUAL_FINITE_CHOOSER_EXACT_RAW_PROOF_PASS',files=files,self_excluded=sorted(exclude),objects_excluded=True),indent=2)+'\n')
(root/'HOST_COMMIT_FILES.json').write_text(json.dumps(dict(files=sorted([*files,'MANIFEST.json','HOST_COMMIT_FILES.json']),objects_excluded=True,exact_scope=str(root),git_status='READY_FOR_AUTHORIZED_SCOPE_ONLY_COMMIT'),indent=2)+'\n')
print(json.dumps(dict(all_owned=n,private=p if isinstance(p,int) else verification['private'],generated=g,warnings=verification['accepted_warning_count'],failed=verification['failed_attempts_preserved'],nonobject_files=len(files)+2),indent=2))
