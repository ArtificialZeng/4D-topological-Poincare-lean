import datetime,hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
load=lambda p:json.loads(p.read_text())
subprocess.run([sys.executable,str(root/'environment/verify.py')],check=True)
v=load(root/'VERIFICATION.json');task=load(root/'environment/task.json')
now=datetime.datetime.now(datetime.timezone.utc)
attempts=[dict(receipt=str(p),receipt_sha256=sha(p),**load(p))
          for p in sorted((root/'build').glob('*.json'))]
cps={p.stem:dict(path=str(p),sha256=sha(p),**load(p)) for p in sorted(root.glob('CP*.json'))}
r=dict(at=now.isoformat(),status='COMPILED_ACTUAL_FINITE_ROUND_ROOM_TRANSPORT_AND_EXACT_TRACES',
 scope=str(root),reported_dispatch=task['reported_dispatch'],
 bounded_deadline_utc=task['bounded_deadline_utc'],
 finished_within_bounded_run=now<=datetime.datetime.fromisoformat(task['bounded_deadline_utc']),
 verification=dict(path=str(root/'VERIFICATION.json'),sha256=sha(root/'VERIFICATION.json')),
 toolchain=load(root/'environment/toolchain.json'),
 predecessor_preservation=load(root/'environment/predecessor-preservation.json'),
 frozen_target=load(root/'environment/target-freeze.json'),checkpoints=cps,attempts=attempts,
 success_count=v['successes'],failure_count=v['failures'],
 watchdog_failure_count=v['watchdog_failures'],heartbeat_failure_count=v['heartbeat_failures'],
 maximum_peak_rss_bytes=v['maximum_peak_rss_bytes'],all_owned_declarations=v['all_owned_declarations'],
 residual=dict(assigned_raw_target='PROVED',authorized_same_witness_trace_consumers='PROVED',
 same_lens_boundary_germ_adapter='OPEN',common_radial_swap_conjugacy='OPEN',
 full_marked_original_cut_comparison='OPEN',whole_corrected_attaching_framing='OPEN',
 actual_child_attachments_for_filled_pair='OPEN',prescribed_Whitney_zero_obstruction='OPEN',
 embedded_disjoint_Whitney_disks='OPEN',DET='OPEN',geometric_cancellation='NOT_PRODUCED',
 same_W_product='NOT_PRODUCED',original_theorem='NOT_COMPLETE'),
 activity=dict(git_used=False,models_dispatched=False,foreign_writes=False,
 whole_dependency_bank_rebuilt_or_hashed=False,host_commit_claimed=False))
(root/'RECEIPTS.json').write_text(json.dumps(r,indent=2)+'\n')
# Path inventory has no hashes, so the manifest can bind it without a hash cycle.
files=[str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not p.is_symlink()]
files=sorted(set(files)|{'MANIFEST.json','host_commit_files.json'})
links=load(root/'environment/namespace-view.json')['symlinks']
h=dict(scope=str(root),regular_files=files,
 namespace_symlinks=[dict(path=x['path'],target=x['target']) for x in links],
 policy='All listed paths are inside this exclusive scope. Never traverse or commit symlink targets. Regular file bytes are bound by MANIFEST.json; namespace links are bound by namespace-view.json.',
 manifest='MANIFEST.json',writer_complete=True,host_commit_claimed=False)
(root/'host_commit_files.json').write_text(json.dumps(h,indent=2)+'\n')
manifest={str(p.relative_to(root)):sha(p) for p in sorted(root.rglob('*'))
          if p.is_file() and not p.is_symlink() and p!=root/'MANIFEST.json'}
(root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p,h in manifest.items():assert sha(root/p)==h
assert set(files)==set(manifest)|{'MANIFEST.json'}
print(json.dumps(dict(manifest_files=len(manifest),manifest_sha256=sha(root/'MANIFEST.json'),
 receipt_sha256=sha(root/'RECEIPTS.json'),all_owned_declarations=v['all_owned_declarations'],
 success_count=v['successes'],failure_count=v['failures'],within_run=r['finished_within_bounded_run']),indent=2))
