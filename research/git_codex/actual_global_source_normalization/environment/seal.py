import datetime,hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
load=lambda p:json.loads(p.read_text())
subprocess.run([sys.executable,str(root/'environment/verify.py')],check=True)
v=load(root/'VERIFICATION.json');task=load(root/'environment/task.json');now=datetime.datetime.now(datetime.timezone.utc)
attempts=[dict(receipt=str(p),receipt_sha256=sha(p),**load(p)) for p in sorted((root/'build').glob('*.json'))]
cps={p.stem:dict(path=str(p),sha256=sha(p),**load(p)) for p in sorted(root.glob('CP*.json'))}
r=dict(at=now.isoformat(),status='COMPILED_ONE_GLOBAL_SOURCE_NORMALIZATION_AND_ACTUAL_NATIVE_H_PRIME',scope=str(root),reported_dispatch=task['reported_dispatch'],bounded_deadline_utc=task['bounded_deadline_utc'],finished_within_bounded_run=now<=datetime.datetime.fromisoformat(task['bounded_deadline_utc']),verification=dict(path=str(root/'VERIFICATION.json'),sha256=sha(root/'VERIFICATION.json')),toolchain=load(root/'environment/toolchain.json'),predecessor_preservation=load(root/'environment/predecessor-preservation.json'),frozen_targets={p.name:load(p) for p in (root/'environment').glob('frozen*target.json')},checkpoints=cps,attempts=attempts,success_count=v['successes'],failure_count=v['failures'],watchdog_failure_count=v['watchdog_failures'],heartbeat_failure_count=v['heartbeat_failures'],maximum_peak_rss_bytes=max(a['peak_rss_bytes'] for a in attempts),all_owned_declarations=v['all_owned_declarations'],residual=dict(new_FreeImmersion_and_G_prime='NOT_RECONSTRUCTED; SEPARATE_CLI1_PRODUCER',old_fixed_thickened_set_preservation='NOT_CLAIMED',actual_P_W_regular_level_orientation_producer='NOT_PRODUCED; oX EXPLICIT',original_finite_source_holes_to_standard_ports='NOT_PRODUCED',relative_port_collar_equations='NOT_PRODUCED',rounded_block_standard_model_homeomorphism='NOT_PRODUCED',left_right_determinant_sign_equality='CONSUMED_PRECEDING_ACTUAL_PROOF_UNDER_EXPLICIT_oX',independent_ambient_X_isotopies='NOT_CLAIMED',global_cut_adjunction='OTHER_ALLOCATION_UNTOUCHED',zero_prescribed_Whitney_framing='NOT_PRODUCED',embedded_DET_core='NOT_PRODUCED',geometric_cancellation='NOT_PRODUCED',same_W_product='NOT_PRODUCED',original_theorem='NOT_COMPLETE'),activity=dict(git_used=False,models_dispatched=False,foreign_writes=False,whole_dependency_bank_rebuilt_or_hashed=False,host_commit_claimed=False))
(root/'RECEIPTS.json').write_text(json.dumps(r,indent=2)+'\n')
# Directory symlinks are a read-only namespace view, not owned bank copies.
# pathlib.rglob does not descend through them. Do not hash foreign bank files.
files=[p for p in root.rglob('*') if p.is_file() and not p.is_symlink() and p!=root/'MANIFEST.json']
manifest={str(p.relative_to(root)):sha(p) for p in sorted(files)}
(root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p,h in manifest.items():assert sha(root/p)==h
print(json.dumps(dict(manifest_files=len(manifest),manifest_sha256=sha(root/'MANIFEST.json'),receipt_sha256=sha(root/'RECEIPTS.json'),all_owned_declarations=v['all_owned_declarations'],success_count=v['successes'],failure_count=v['failures'],within_run=r['finished_within_bounded_run']),indent=2))
