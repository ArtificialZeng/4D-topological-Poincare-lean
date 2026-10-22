import datetime,hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
load=lambda p:json.loads(p.read_text())
subprocess.run([sys.executable,str(root/'environment/verify.py')],check=True)
v=load(root/'VERIFICATION.json');task=load(root/'environment/task.json')
now=datetime.datetime.now(datetime.timezone.utc)
attempts=[dict(receipt=str(p),receipt_sha256=sha(p),**load(p)) for p in sorted((root/'build').glob('*.json'))]
cps={p.stem:dict(path=str(p),sha256=sha(p),**load(p)) for p in sorted(root.glob('CP*.json'))}
r=dict(at=now.isoformat(),status='ACTUAL_COMPILED_PARTIAL_PRIMARY_NONEMPTY_ROOM_TARGET_OPEN',
 scope=str(root),reported_dispatch=task['reported_dispatch'],
 bounded_deadline_utc=task['bounded_deadline_utc'],
 finished_within_bounded_run=now<=datetime.datetime.fromisoformat(task['bounded_deadline_utc']),
 verification=dict(path=str(root/'VERIFICATION.json'),sha256=sha(root/'VERIFICATION.json')),
 toolchain=load(root/'environment/toolchain.json'),
 predecessor_preservation=load(root/'environment/predecessor-preservation.json'),
 frozen_target=load(root/'environment/target-freeze.json'),checkpoints=cps,attempts=attempts,
 success_count=v['successes'],failure_count=v['failures'],watchdog_failure_count=v['watchdog_failures'],
 heartbeat_failure_count=v['heartbeat_failures'],maximum_peak_rss_bytes=v['maximum_peak_rss_bytes'],
 all_owned_declarations=v['all_owned_declarations'],
 raw_target_proved=False,full_raw_room_consumer_produced=False,
 residual=dict(actual_strip_analytic_CP1='PROVED',same_original_square_and_entire_boundary='PROVED',
 actual_Euclidean_chart_negative_orientation='PROVED',empty_original_room_case='PROVED',
 finite_center_placement_preserving_selected_boundary='PROVED',
 original_nonempty_reflected_germ_rectification='OPEN',finite_disjoint_supported_corrections='OPEN',
 actual_common_original_room_radius_and_port_expansion='OPEN',
 full_frozen_room_target_and_literal_consumer='OPEN',same_G_full_room_consumer='OPEN',
 pending_DG_isotopy_closure=v['pending_DG_closure_modules'],radial_outer_strengthening='ROOT_ALLOCATION',
 complete_outside_trace_assembly='ROOT_ALLOCATION',whole_corrected_framing='OPEN',DET='OPEN',
 geometric_cancellation='NOT_PRODUCED',same_W_product='NOT_PRODUCED',original_theorem='NOT_COMPLETE'),
 activity=dict(git_used=False,models_dispatched=False,foreign_writes=False,
 whole_dependency_bank_rebuilt_or_hashed=False,host_commit_claimed=False))
(root/'RECEIPTS.json').write_text(json.dumps(r,indent=2)+'\n')
objects=[]
for p in sorted((root/'objects').glob('*')):
 if p.is_file():objects.append(dict(path=str(p.relative_to(root)),sha256=sha(p),host_commit=False))
(root/'OBJECT_BINDINGS.json').write_text(json.dumps(dict(note='Compiler outputs excluded from host commit; regenerate using source-bound build receipts.',files=objects),indent=2)+'\n')
def include(p):
 rel=p.relative_to(root)
 return p.is_file() and not p.is_symlink() and rel.parts[0] not in {'objects','dependency_objects'} and '.olean' not in p.name and p.suffix!='.ir'
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if include(p)}|{'MANIFEST.json','host_commit_files.json'})
h=dict(scope=str(root),files=files,regular_files=files,
 excluded_directories=['objects','dependency_objects'],objects_excluded=True,
 namespace_replay='environment/recreate_namespace.py',
 policy='Only these exact owned regular source/evidence files. No object files or symlink targets. MANIFEST.json binds every entry other than itself.',
 writer_complete=True,mathematical_task_complete=False,host_commit_claimed=False)
(root/'host_commit_files.json').write_text(json.dumps(h,indent=2)+'\n')
manifest={str(p.relative_to(root)):sha(p) for p in sorted(root.rglob('*')) if include(p) and p!=root/'MANIFEST.json'}
(root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
assert set(files)==set(manifest)|{'MANIFEST.json'}
for p,h in manifest.items():assert sha(root/p)==h
assert all(not p.startswith(('objects/','dependency_objects/')) and '.olean' not in p for p in files)
print(json.dumps(dict(status=r['status'],manifest_files=len(manifest),manifest_sha256=sha(root/'MANIFEST.json'),
 receipt_sha256=sha(root/'RECEIPTS.json'),all_owned_declarations=v['all_owned_declarations'],
 successes=v['successes'],failures=v['failures'],within_run=r['finished_within_bounded_run'],objects_excluded=True),indent=2))
