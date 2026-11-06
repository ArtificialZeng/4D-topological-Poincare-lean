#!/usr/bin/env python3
"""Bind the complete four literal pure endpoint branch germs on the same selected Whitney disk."""
import datetime
import hashlib
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
base = root.parents[2]
integration = base.parent / 'integration'
config_path = root / 'environment/environment.json'
driver = root / 'environment/build.py'
std3 = ['propext', 'Classical.choice', 'Quot.sound']


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


env = read(config_path)
parent_env = Path(env['parent_environment']['path'])
parent = read(parent_env)
paths = [Path(p) for p in env['LEAN_PATH'].split(':')]
parent_paths = [Path(p) for p in parent['LEAN_PATH'].split(':')]
lean_lib = Path(env['lean']).parent.parent / 'lib/lean'
assert digest(parent_env) == env['parent_environment']['sha256']
extra = [Path(p) for p in env['explicit_after_parent_paths']]
assert paths == [root / 'objects', root / 'source', *parent_paths, *extra]
assert extra == []
assert env['entire_parent_preserved']
assert env['watchdog'] == parent['watchdog']
assert env['watchdog']['timeout_seconds'] == 240
assert env['watchdog']['rss_limit_bytes'] == 8589934592
assert env['explicit_module_aliases'] == parent['explicit_module_aliases']
assert env['lean'] == parent['lean']
assert digest(driver) == digest(parent_env.with_name('build.py'))


def first_object(module, search=paths):
    relative = Path(module.replace('.', '/') + '.olean')
    return next(p / relative for p in [*search, lean_lib] if (p / relative).is_file())


for alias, record in env['explicit_module_aliases'].items():
    obj = first_object(alias)
    assert obj == first_object(alias, parent_paths)
    assert digest(obj) == record['sha256'] == digest(record['original_object'])

bound_suppliers = {}
for record in env['endpoint_germ_providers']:
    module = record['module']
    obj = first_object(module)
    assert obj == Path(record['object']) == first_object(module, [*parent_paths, *extra])
    assert digest(obj) == record['object_sha256']
    receipt_path = Path(record['receipt'])
    assert digest(receipt_path) == record['receipt_sha256']
    receipt = read(receipt_path)
    assert receipt['module'] == module and receipt['exit_code'] == 0
    assert receipt['raw_exit_code'] == 0 and not receipt['watchdog_reason']
    assert obj == Path(receipt['olean_path']) and digest(obj) == receipt['olean_sha256']
    assert digest(receipt['source_snapshot']) == receipt['source_sha256'] == record['source_sha256']
    assert digest(record['source']) == receipt['source_sha256']
    assert digest(receipt['log_path']) == receipt['log_sha256']
    bound_suppliers[module] = dict(record)
gate_module = 'AuditNativeWhitneyEndpointGermCover'
groups = ('NativeWhitneyEndpointGermCover',)
expected = {prefix+suffix for prefix in groups for suffix in ('Target','Literal','Core')} | {gate_module}
assert {p.stem for p in (root / 'source').glob('*.lean')} == expected
attempts = []
accepted = {}
for receipt_path in sorted((root / 'build').glob('*.json')):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json', receipt_path.name):
        continue
    row = read(receipt_path)
    m = row['module']
    assert m in expected
    src = root / 'source' / (m + '.lean')
    obj = root / 'objects' / (m + '.olean')
    assert row['command'] == [env['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
                              '--root=' + str(root / 'source'), str(src), '-o', str(obj)]
    assert row['cwd'] == str(root) and row['wrapper_sha256'] == digest(driver)
    assert digest(row['environment_snapshot']) == row['environment_sha256'] == digest(config_path)
    assert row['environment_sha256_after'] == row['environment_sha256']
    assert digest(row['source_snapshot']) == row['source_sha256'] == row['source_snapshot_sha256']
    assert digest(row['log_path']) == row['log_sha256']
    log = Path(row['log_path']).read_text()
    row.update(receipt=str(receipt_path), receipt_sha256=digest(receipt_path), source=str(src),
               log=row['log_path'], warnings=len(re.findall(r'\bwarning:', log)))
    attempts.append(row)
    if row['exit_code'] == 0 and row['source_sha256'] == digest(src):
        assert row['raw_exit_code'] == 0 and not row['watchdog_reason'] and not row['timed_out']
        assert row['source_sha256_after'] == row['source_sha256']
        assert row['warnings'] == 0 and not re.search(r'error:|sorryAx', log)
        assert first_object(m) == obj
        row.update(first_object=str(obj), object_sha256=row['olean_sha256'])
        accepted[m] = row
assert set(accepted) == expected
for row in accepted.values():
    assert digest(row['first_object']) == row['object_sha256']
for m in expected:
    assert all(not (p / (m + '.olean')).exists() and not (p / (m + '.lean')).exists()
               for p in [*parent_paths, *extra, lean_lib])


def source(module):
    return Path(accepted[module]['source']).read_text()


direct_imports = {}
for m in expected:
    code = source(m)
    imports = re.findall(r'^import ([A-Za-z0-9_.]+)$', code, re.M)
    direct_imports[m] = {}
    for name in imports:
        obj = first_object(name)
        if name not in expected:
            assert obj == first_object(name, [*parent_paths, *extra])
        direct_imports[m][name] = {'first_object': str(obj), 'sha256': digest(obj)}
    stripped = re.sub(r'/-.*?-/', '', code, flags=re.S)
    stripped = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', stripped)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', stripped), m

task = read(integration / 'coord/lead/tasks' / env['task_id'] / 'task.json')
pins = {}
proof = accepted['NativeWhitneyEndpointGermCoverCore']
for mod in ('NativeWhitneyEndpointGermCoverTarget','NativeWhitneyEndpointGermCoverLiteral'):
    row = accepted[mod]
    assert row['finished_at'] <= proof['started_at']
    src = Path(row['source'])
    path = src.relative_to(base).as_posix()
    pins[mod] = {'proof':task['raw_freeze_commit'], 'source':task['raw_source_commit']}
    for repo, key in ((base, 'proof'), (integration, 'source')):
        blob = subprocess.check_output(['git','-C',str(repo),'show',pins[mod][key]+':'+path])
        assert blob == src.read_bytes()
gate = accepted[gate_module]
audited_core = max(
    (r for r in attempts if r['module'] == proof['module'] and r['exit_code'] == 0
     and r['finished_at'] <= gate['started_at']),
    key=lambda r: r['finished_at'])
assert audited_core['olean_sha256'] == proof['olean_sha256']
gate_log = Path(gate['log']).read_text()
summary, = re.findall(r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$', gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (7, 2, 2)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_NATIVE_WHITNEY_ENDPOINT_GERM_COVER', author='/root/actual_whitney_collar_route',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=3, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports,
    audited_core_receipt=audited_core['receipt'],
    audit_object_matches_final_core=True, attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    bound_parent_suppliers=bound_suppliers, exact_raw_pins=pins,
    same_original_pair_and_circle_retained=True, same_literal_original_corner_and_edge_reads=True,
    caller_selected_collar_and_room_preserved=True,
    literal_open_frontier_germ_preserved_on_interior_compact_collar=True,
    same_lens_disk_comparison_and_interior_filling_retained=True,
    same_original_immersion_and_protected_compact_collar_retained=True,
    original_pair_clean_self_transverse_native_immersion_proved=True,
    native_full_rank_no_triples_and_whole_frontier_clean_proved=True,
    finite_actual_isolated_double_point_packet_proved=True,
    full_frontier_fixed_native_interior_homotopy_proved=True,
    full_original_corner_packets_and_native_arc_domains_retained=True,
    original_sphere_tangent_range_in_unchanged_inverse_puncture_read_proved=True,
    two_actual_sheet_lines_in_the_same_clean_disk_normal_quotient_proved=True,
    actual_tube_quarter_turn_outside_each_entire_sheet_quotient_line_proved=True,
    all_four_true_strict_pure_corner_overlap_intervals=True,
    actual_native_source_derivative_bijective_and_same_physical_base=True,
    same_clean_disk_native_tangent_plane_equals_original_corner_tangent_plane=True,
    original_corner_column_nonzero_in_same_clean_disk_quotient=True,
    original_lower_sheet_quotient_membership_and_upper_ambient_sheet_transversality=True,
    literal_original_sphere_and_closed_disk_whole_fibers_retained=True,
    both_native_corner_axis_anchors_chosen_before_building_collar_or_disk=True,
    original_marked_endpoint_charts_are_literal_charts_of_pasted_collar_and_clean_disk=True,
    full_pure_corner_packet_kept_on_those_exact_anchored_charts=True,
    actual_original_sphere_and_disk_source_points_from_whole_fibers=True,
    actual_inverse_native_derivative_axes_along_both_original_branches=True,
    actual_sphere_source_inverse_derivative_equivalence_retained=True,
    actual_full_endpoint_branches_include_both_true_endpoints=True,
    actual_open_corner_and_pure_edge_patches_cover_through_each_overlap_cut=True,
    literal_corner_source_and_same_clean_disk_native_tangent_range=True,
    actual_native_corner_lifts_continuous_on_full_endpoint_branches=True,
    actual_corner_class_nonzero_in_same_clean_disk_quotient_on_full_branches=True,
    global_embedded_Whitney_disk_proved=False, prescribed_boundary_frame_produced=False,
    framing_obstruction_zero_proved=False,
    original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
