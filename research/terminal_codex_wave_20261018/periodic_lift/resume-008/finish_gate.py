"""Complete the accepted gate's fresh2 checkpoint after a supplementary-helper-only fix.
The four mathematical/auditor builds and both native 95-declaration audits already
succeeded. This preserves that exact gate source and prefix, checks the repaired
zero-declaration helper, and completes the original before/after preservation gate.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
base = runpy.run_path(str(HERE / 'verify.py'))
sha, load, save, imports = (base[k] for k in ['sha', 'load', 'save', 'imports'])
FRESH, AUDIT, AUTHOR, TOOL, OBJECTS = (base[k] for k in ['FRESH', 'AUDIT', 'AUTHOR', 'TOOL', 'OBJECTS'])
assert OBJECTS == HERE / 'objects-fresh2'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
freeze = load(HERE / 'SOURCE_FREEZE.json')
original_before = load(HERE / 'hashes-before.json')
completion_paths = [Path(__file__).resolve(), HERE / 'AuditHelperOwnership.lean', HERE / 'AuditHelperOwnershipFixed.log', HERE / 'helper-fix-check.json', HERE / 'compiled-declarations.json', HERE / 'actual-loader.json', HERE / 'runs.json', HERE / 'author-census-comparison.json', HERE / 'IndependentHomologyReviewAudit.log', HERE / 'AuthorAudit005Fresh.log']
completion_paths += list(OBJECTS.iterdir())
completion_before = {str(p.relative_to(ROOT)): sha(p) for p in completion_paths}
save('completion-hashes-before.json', completion_before)
assert sha(HERE / 'verify.py') == original_before[str((HERE / 'verify.py').relative_to(ROOT))]
runs = load(HERE / 'runs.json')
assert [r['stage'] for r in runs] == FRESH + [AUDIT, 'AuthorAudit005Fresh', 'AuditHelperOwnership']
for r in runs[:-1]:
    assert r['exit_code'] == 0 and r['warnings'] == 0
assert runs[-1]['stage'] == 'AuditHelperOwnership' and runs[-1]['exit_code'] == 1
fixed = load(HERE / 'helper-fix-check.json')
assert fixed['exit_code'] == 0 and fixed['output'] == 'HELPER_TOTAL\t0\n'
assert fixed['whole_helper_source'] == str(HERE / 'AuditHelperOwnership.lean')
assert (HERE / 'AuditHelperOwnershipFixed.log').read_text() == 'HELPER_TOTAL\t0\n'
assert 'let mut count : Nat := 0' in (HERE / 'AuditHelperOwnership.lean').read_text()
source_hashes = {}
fresh_hashes = {}
av = load(AUTHOR / 'verification.json')
for name, r in zip(FRESH, runs):
    source = AUTHOR / (name + '.lean')
    assert sha(source) == freeze['sources'][name]['sha256'] == av['source_sha256'][source.name]
    assert r['command'] == [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=8000000', '--root=' + str(AUTHOR), str(source), '-o', str(OBJECTS / (name + '.olean'))]
    assert r['output_initially_absent'] and r['stdout_stderr_bytes'] == 0
    assert (HERE / (name + '.log')).read_text() == ''
    assert sha(OBJECTS / (name + '.olean')) == r['output_sha256'] == av['object_sha256'][name]
    source_hashes[name] = sha(source)
    fresh_hashes[name] = r['output_sha256']
# The earlier attempt emitted identical target and declaration-free helper
# objects; there is no additional unaudited compiled declaration in that prefix.
old_object_equalities = {}
for path in OBJECTS.iterdir():
    assert path.suffix == '.olean'
    old = HERE / 'objects' / path.name
    assert old.is_file() and sha(path) == sha(old)
    old_object_equalities[path.name] = sha(path)
save('attempt-object-equality.json', dict(all_compiled_objects_identical=True, final_prefix=str(OBJECTS), earlier_prefix=str(HERE / 'objects'), sha256=old_object_equalities))
rows = load(HERE / 'compiled-declarations.json')
counts = {name: sum(row['module'] == name for row in rows) for name in FRESH}
assert len(rows) == len({row['name'] for row in rows}) == 95
assert counts == {'ClaspHomologyProduct': 27, 'ClaspComplementHomology': 21, 'ClaspPunctureExcision': 41, 'Audit005': 6}
assert all(set(row['axioms']) <= allowed for row in rows)
# Re-parse the independent native census rather than trust only its JSON export.
independent = []
actual = {}
for line in (HERE / (AUDIT + '.log')).read_text().splitlines():
    if line.startswith('LOAD\t'):
        _, name, path = line.split('\t')
        assert name not in actual
        actual[name] = path
    elif line.startswith('OWNED\t'):
        _, module, name, private, internal, ax = line.split('\t')
        axioms = [s.strip() for s in ax.removeprefix('#[').removesuffix(']').split(',') if s.strip()]
        independent.append(dict(module=module, name=name, private=private == 'true', internal=internal == 'true', axioms=axioms))
    elif line.startswith('TOTAL\t'):
        assert line == 'TOTAL\t95'
assert sorted(independent, key=lambda x:x['name']) == sorted(rows, key=lambda x:x['name'])
flags = []
author_loader = {}
for line in (HERE / 'AuthorAudit005Fresh.log').read_text().splitlines():
    if line.startswith('LOAD\t'):
        _, name, path = line.split('\t')
        assert name not in author_loader
        author_loader[name] = path
    elif line.startswith('DECL\t'):
        _, module, name, internal, private, own_ax, unsafe, partial, impl, ax = line.split('\t')
        assert own_ax == unsafe == partial == impl == 'false'
        axioms = [s.strip() for s in ax.removeprefix('[').removesuffix(']').split(',') if s.strip()]
        flags.append(dict(module=module, name=name, private=private == 'true', internal=internal == 'true', own_axiom=False, unsafe=False, partial=False, implemented_by=False, axioms=axioms))
assert author_loader == actual
normalize = lambda rr: sorted([dict(x, axioms=sorted(x['axioms'])) for x in rr], key=lambda x:x['name'])
assert normalize(flags) == normalize(load(AUTHOR / 'evidence/final/compiled-declarations.json'))
assert normalize([{k:v for k,v in x.items() if k not in ['own_axiom','unsafe','partial','implemented_by']} for x in flags]) == normalize(rows)
save('compiled-declaration-safety-flags.json', sorted(flags, key=lambda x:(x['module'],x['name'])))
save('author-census-comparison-final.json', dict(independent_native_count=95, author_rerun_native_count=95, author_frozen_native_count=95, exact_names_flags_and_axioms_match=True, same_actual_loader=True))
headers, edges, cache = (load(HERE / name) for name in ['real-headers.json', 'real-import-edges.json', 'cache-reuse.json'])
assert len(actual) == len(headers) == 6952
assert set(actual) == set(headers) == set(edges) - {AUDIT}
for name, source in headers.items():
    assert imports(ROOT / source) == edges[name]
assert imports(HERE / (AUDIT + '.lean')) == edges[AUDIT]
assert all(dependency in headers for names in edges.values() for dependency in names)
assert len(cache) == 6948
loader_record = load(HERE / 'actual-loader.json')
cfg = load(HERE / 'environment.json')
loader = list(map(Path, cfg['LEAN_PATH'].split(':')))
assert loader[0] == OBJECTS
assert loader[1:3] == [base['PEER004'] / 'objects', base['PEER003'] / 'objects']
assert all(not path.is_relative_to(ROOT / 'research') for path in loader[3:])
assert str(TOOL.parent) == cfg['official_toolchain_bin_first_in_runtime_PATH']
for name, filename in actual.items():
    obj = Path(filename)
    selected = next((prefix / Path(*name.split('.')).with_suffix('.olean') for prefix in loader if (prefix / Path(*name.split('.')).with_suffix('.olean')).is_file()), None)
    assert obj == selected
    assert sha(obj) == loader_record[name]['sha256']
    if name in FRESH:
        assert obj == OBJECTS / (name + '.olean') and not obj.is_symlink()
        assert sha(obj) == fresh_hashes[name]
    else:
        assert obj.resolve() == Path(cache[name]['resolved_path'])
        assert sha(obj) == cache[name]['sha256']
        assert hashlib.sha256(obj.read_bytes()[:4096]).hexdigest() == cache[name]['header_sha256']
# Check the fixed author snapshot, accepted peers, source/header/object companions,
# all configs and earlier worker preservation: precisely the original gate scope.
print('COMPLETION: fresh4/95 and both native censuses pass; checking', len(original_before), 'original fixed inputs', flush=True)
after = {filename: sha(ROOT / filename) for filename in original_before}
save('hashes-after.json', after)
assert original_before == after
for label in ['author', 'previous']:
    before = load(HERE / (label + '-before.json'))
    current = {filename: sha(ROOT / filename) for filename in before}
    save(label + '-after.json', current)
    assert before == current
completion_after = {filename: sha(ROOT / filename) for filename in completion_before}
save('completion-hashes-after.json', completion_after)
assert completion_before == completion_after
used_prior = [name for name, record in cache.items() if record['source'].startswith('research/')]
accepted_native = sum(not record['source'].startswith('research/') and not record['provenance'].startswith('Additional') for record in cache.values())
additional_native = sum(record['provenance'].startswith('Additional') for record in cache.values())
result = dict(status='INDEPENDENT_BOUNDED_PASS', independent_mathematical_review=True, mathematical_review_pass=True, independent_verification=True, author_verification=False, reviewer_authored_targets=[], model='gpt-6.1-sol', model_reasoning_effort='max', sources=freeze['sources'], fresh_modules=FRESH, fresh_mathematical_source_count=3, fresh_command_audit_source_count=1, final_fresh_prefix=str(OBJECTS), all_compiled_declaration_count=len(rows), mathematical_declaration_count=sum(counts[n] for n in FRESH[:-1]), compiled_counts=counts, internal_or_private_count=sum(row['private'] or row['internal'] for row in rows), public_count=sum(not (row['private'] or row['internal']) for row in rows), axioms=sorted({a for row in rows for a in row['axioms']}), all_owned_private_generated_public_checked=True, own_axioms_rejected=True, unsafe_partial_implemented_by_rejected=True, native_collectAxioms_pass=True, native_safety_and_implementedBy_checks_pass=True, reviewer_compiled_helper_declarations=0, earlier_attempt_compiled_objects_identical_to_final=True, whole_sources_zero_diagnostics=True, actual_header_count=len(actual), author_expected_header_count=6952, header_count_matches_author_expectation=True, reused_old_object_count=len(cache), accepted_research_prerequisite_reuse_count=len(used_prior), accepted_research_available_count=10, accepted_native_object_reuse_count=accepted_native, additional_native_object_reuse_count=additional_native, all_author_target_fallback_excluded=True, actual_loader_matches_recursive_source_headers=True, author_fresh_auditor_matches_independent=True, author_frozen_census_matches_independent=True, tracked_hash_count=len(original_before), completion_tracked_hash_count=len(completion_before), hashes_unchanged=True, previous_files_unchanged=True, author_fixed_artifacts_unchanged=True, mutable_author_event_stream_excluded=True, source_bugs=[], scope='Actual H1 product decomposition and signed-square map; literal frozen corrected parallel torus identity in CORE complement; actual four-puncture relative excision/connecting-naturality identity for CORE class in PARALLEL complement. Local contributions are actual relative homology classes, not identified oriented meridians or integers.', local_meridian_identification_proved=False, intrinsic_zero_framing_proved=False, linking_symmetry_proved=False, geometric_linking_invariant_identified=False, whitehead_recognition_proved=False, casson_standardness_proved=False, original_poincare_complete=False, toolchain=cfg['toolchain'], target_runs=runs[:4], primary_audit_run=runs[4], author_audit_rerun=runs[5], supplementary_helper_check=fixed, tool_only_attempts=[dict(attempt=1,issue='Runtime PATH absent official lean for optional author auditor',source_proof_error=False,evidence='attempt-001/ATTEMPT.json'),dict(attempt=2,issue='Supplementary zero-declaration helper counter inferred MessageData; fixed with explicit Nat and native whole-helper check passed',source_proof_error=False,failed_log='AuditHelperOwnership.log',fixed_log='AuditHelperOwnershipFixed.log')], final_gate_completion='verify.py fresh2 checkpoint plus finish_gate.py after supplementary-helper-only correction; original gate source and all tracked original inputs unchanged', fresh_object_sha256=fresh_hashes, fresh_objects_equal_author_final=True, gate_framework_source=freeze['gate_framework'], gate_framework_sha256=freeze['gate_framework_sha256'], recorded_utc=datetime.now(timezone.utc).isoformat())
result['pass'] = True
save('verification.json', result)
print('INDEPENDENT CLASP005 PASS:', len(rows), 'owned declarations;', len(actual), 'actual modules;', len(original_before), 'unchanged original fixed inputs;', len(completion_before), 'unchanged completion inputs', flush=True)
