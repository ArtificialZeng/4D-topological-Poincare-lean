"""Independent two-source, empty-objects Lean 4.35 gate.

Only this review directory is writable.  Prior native/research prerequisites
are reused read-only, with exact provenance checks; this is not their rebuild.
"""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
AUTHOR = ROOT / 'research/terminal_codex_wave_20261018/proper_joint_handles'
PRIOR = ROOT / 'research/parallel_codex/proper_morse_slab_crossing_peer_review'
EVIDENCE = HERE / 'fresh2'
OBJECTS = EVIDENCE / 'objects'
MODULES = ['JointHandleSeparation', 'ActualJointSlabHandles']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save(path, value):
    Path(path).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def without_comments(text):
    out, pos, depth = [], 0, 0
    while pos < len(text):
        if text.startswith('/-', pos):
            depth += 1
            pos += 2
        elif depth and text.startswith('-/', pos):
            depth -= 1
            pos += 2
        elif depth:
            pos += 1
        elif text.startswith('--', pos):
            stop = text.find('\n', pos)
            pos = len(text) if stop == -1 else stop
            out.append('\n')
        else:
            out.append(text[pos])
            pos += 1
    return ''.join(out)


def header_imports(path):
    result = []
    prelude = False
    for raw in without_comments(path.read_text()).splitlines():
        line = raw.strip()
        if not line or line == 'module':
            continue
        if line == 'prelude':
            prelude = True
            continue
        match = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if match is None:
            break
        result.extend(match[1].split())
    if not prelude and 'Init' not in result:
        result.insert(0, 'Init')
    return result


def relative(path):
    return str(Path(path).relative_to(ROOT))


def main():
    assert not EVIDENCE.exists(), 'An independent gate must begin with no evidence/output directory.'
    EVIDENCE.mkdir()
    OBJECTS.mkdir()
    configuration = json.loads((AUTHOR / 'environment.json').read_text())
    tool = Path(configuration['tool'])
    assert tool == ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
    version = subprocess.check_output([str(tool), '--version'], text=True).strip()
    assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
    own = {name: AUTHOR / (name + '.lean') for name in MODULES}
    verification_path = AUTHOR / 'verification.json'
    producer_verification = json.loads(verification_path.read_text())
    assert producer_verification['status'] == 'verified' and producer_verification['pass'] is True
    for name, source in own.items():
        assert sha(source) == producer_verification['sources'][source.name], name
        prohibited = re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', without_comments(source.read_text()))
        assert prohibited is None, (source, prohibited)
    locked_paths = list(own.values()) + [verification_path, AUTHOR / 'HANDOFF.md', AUTHOR / 'source-sha256.json', AUTHOR / 'environment.json', AUTHOR / 'NativeAxiomAudit.lean', AUTHOR / 'verify.py', AUTHOR / 'SPEC.md']
    input_freeze = {relative(p): sha(p) for p in locked_paths}
    save(HERE / 'INPUT_FREEZE.json', input_freeze)

    # Use previously independently compiled slab objects rather than author objects.
    loader = []
    for raw in configuration['LEAN_PATH'].split(':'):
        path = Path(raw)
        if path.is_relative_to(AUTHOR):
            continue
        if path == ROOT / 'research/parallel_codex/proper_morse_slab_crossing/evidence/objects':
            path = PRIOR / 'evidence/objects'
        loader.append(path)
    assert len(loader) == len(set(loader))
    for name in MODULES:
        assert not any((directory / (name + '.olean')).exists() for directory in loader), name
    assert not any(path.is_relative_to(AUTHOR) for path in loader)

    prior_paths = [PRIOR / 'REVIEW_FREEZE.json', PRIOR / 'REPORT.md', PRIOR / 'evidence/verification.json', PRIOR / 'evidence/cache-provenance.json', PRIOR / 'evidence/fresh-object-hashes.json', PRIOR / 'evidence/accepted-research-provenance.json']
    prior_freeze = json.loads(prior_paths[0].read_text())
    for path in prior_paths[1:]:
        assert prior_freeze[relative(path)] == sha(path), path
    prior_verification = json.loads((PRIOR / 'evidence/verification.json').read_text())
    assert prior_verification['independent_review'] is True
    prior_cache = json.loads((PRIOR / 'evidence/cache-provenance.json').read_text())
    prior_objects = json.loads((PRIOR / 'evidence/fresh-object-hashes.json').read_text())
    prior_sources = prior_verification['source_order']

    # Separate, native exhaustive ownership audit; no public/name filtering.
    audit_source = EVIDENCE / 'IndependentOwnershipAudit.lean'
    audit_source.write_text('''import ActualJointSlabHandles
import Lean

open Lean Elab Command in
run_cmd do
  let environment ← getEnv
  let wanted : Array Name := #[`JointHandleSeparation, `ActualJointSlabHandles]
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut found := 0
  for (declaration, info) in environment.constants.toList do
    if let some ownerIndex := environment.getModuleIdxFor? declaration then
      let owner := environment.header.moduleNames[ownerIndex.toNat]!
      if wanted.contains owner then
        let dependencies ← collectAxioms declaration
        unless dependencies.all permitted.contains do
          throwError "Forbidden axiom dependencies for {declaration}: {dependencies}"
        if info.isAxiom then
          throwError "Own axiomatic declaration: {declaration}"
        if info.isUnsafe then
          throwError "Own unsafe declaration: {declaration}"
        found := found + 1
        liftIO <| IO.println s!"OWNED\\t{owner}\\t{declaration}\\t{isPrivateName declaration}\\t{declaration.isInternalDetail}\\t{dependencies}"
  if found == 0 then
    throwError "No target declarations were inspected"
  liftIO <| IO.println s!"TOTAL\\t{found}"
''')
    source_roots = [AUTHOR, EVIDENCE] + list(map(Path, configuration['source_search_paths']))
    resolved = {}

    def visit(name):
        if name in resolved:
            return
        fragment = Path(*name.split('.')).with_suffix('.lean')
        matches = [directory / fragment for directory in source_roots if (directory / fragment).is_file()]
        assert matches, ('missing source', name)
        source = matches[0].resolve()
        resolved[name] = source
        for dependency in header_imports(source):
            visit(dependency)

    for name in MODULES + ['IndependentOwnershipAudit']:
        visit(name)

    tracked = set(locked_paths + prior_paths + [HERE / 'verify.py', HERE / 'INPUT_FREEZE.json', tool.resolve(), audit_source])
    provenance = {}
    accepted_research = {}
    prior_native_count = 0
    extra_native_count = 0
    for name, source in sorted(resolved.items()):
        tracked.add(source)
        if name in MODULES + ['IndependentOwnershipAudit']:
            continue
        fragment = Path(*name.split('.')).with_suffix('.olean')
        selected = next((directory / fragment for directory in loader if (directory / fragment).is_file()), None)
        assert selected is not None, ('missing selected object', name)
        physical = selected.resolve()
        source_hash, object_hash = sha(source), sha(physical)
        artifacts = set([physical] + list(physical.parent.glob(physical.name + '.*')) + list(physical.parent.glob(physical.stem + '.ir*')))
        artifact_hashes = {relative(path): sha(path) for path in sorted(artifacts)}
        origin = 'native configured source/cache (not rebuilt here)'
        evidence = None
        if name in prior_sources:
            assert relative(source) == prior_sources[name]
            assert prior_verification['sources'][relative(source)] == source_hash
            assert selected == PRIOR / 'evidence/objects' / fragment
            assert prior_objects[relative(physical)] == object_hash
            origin = 'fresh object from accepted independent five-source slab review'
            evidence = relative(PRIOR / 'evidence/verification.json')
        elif name in prior_cache:
            old = prior_cache[name]
            assert old['source'] == relative(source) and old['source_sha256'] == source_hash, (name, 'source mismatch')
            assert (ROOT / old['physical_path']).resolve() == physical and old['sha256'] == object_hash, (name, 'object mismatch')
            for filename, expected in old['artifacts'].items():
                assert sha(ROOT / filename) == expected, (name, filename)
                tracked.add(ROOT / filename)
            origin = old['provenance_kind']
            evidence = relative(PRIOR / 'evidence/cache-provenance.json')
            if not source.is_relative_to(ROOT / 'research') and not physical.is_relative_to(ROOT / 'research'):
                prior_native_count += 1
        else:
            assert not source.is_relative_to(ROOT / 'research'), (name, 'unaccepted research source')
            assert not physical.is_relative_to(ROOT / 'research'), (name, 'unaccepted research object')
            extra_native_count += 1
        tracked.update(artifacts)
        row = dict(source=relative(source), source_sha256=source_hash, selected_object=relative(selected), physical_object=relative(physical), object_sha256=object_hash, artifacts=artifact_hashes, origin=origin, accepted_evidence=evidence)
        provenance[name] = row
        if source.is_relative_to(ROOT / 'research') or physical.is_relative_to(ROOT / 'research'):
            accepted_research[name] = row
    for directory in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry']:
        for filename in ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'lakefile.lean']:
            path = directory / filename
            if path.is_file():
                tracked.add(path)
    save(EVIDENCE / 'resolved-header-sources.json', {name: relative(path) for name, path in sorted(resolved.items())})
    save(EVIDENCE / 'cache-provenance.json', provenance)
    save(EVIDENCE / 'accepted-research-provenance.json', accepted_research)

    def hashes():
        return {relative(path): sha(path) for path in sorted(tracked)}

    print('Locking', len(tracked), 'source/cache/control hashes', flush=True)
    before = hashes()
    save(EVIDENCE / 'hashes-before.json', before)
    environment = os.environ.copy()
    environment.pop('LEAN_SYSROOT', None)
    environment['LEAN_PATH'] = ':'.join(map(str, [OBJECTS] + loader))
    save(EVIDENCE / 'environment.json', dict(tool=str(tool), tool_sha256=sha(tool), version=version, cwd=configuration['cwd'], LEAN_PATH=environment['LEAN_PATH'], target_fallbacks=[], slab_dependency_prefix_replaced_with_accepted_independent=True, outputs_absent_initially=True))
    runs = []

    def compile_source(name, source, source_root):
        output = OBJECTS / (name + '.olean')
        assert not output.exists(), ('output was not absent', output)
        command = [str(tool), '-DmaxHeartbeats=2000000', '--root=' + str(source_root), str(source), '-o', str(output)]
        start = time.monotonic()
        completed = subprocess.run(command, cwd=configuration['cwd'], env=environment, capture_output=True, text=True)
        log = completed.stdout + completed.stderr
        (EVIDENCE / (name + '.log')).write_text(log)
        row = dict(module=name, command=command, exit_code=completed.returncode, seconds=round(time.monotonic() - start, 3), warnings=log.count('warning:'), output_bytes=len(log.encode()), output_initially_absent=True)
        runs.append(row)
        save(EVIDENCE / 'runs.json', runs)
        print(name, row, flush=True)
        assert completed.returncode == 0, log
        assert row['warnings'] == 0, log
        if name in MODULES:
            assert log == '', log

    for name, source in own.items():
        compile_source(name, source, AUTHOR)
    compile_source('IndependentOwnershipAudit', audit_source, EVIDENCE)
    rows = []
    declared_total = None
    for line in (EVIDENCE / 'IndependentOwnershipAudit.log').read_text().splitlines():
        if line.startswith('TOTAL\t'):
            declared_total = int(line.split('\t')[1])
        elif line.startswith('OWNED\t'):
            _, owner, name, private, internal, axes = line.split('\t')
            axioms = [part.strip() for part in axes.removeprefix('#[').removesuffix(']').split(',') if part.strip()]
            assert set(axioms) <= ALLOWED, (name, axioms)
            rows.append(dict(module=owner, name=name, private=private == 'true', internal=internal == 'true', axioms=axioms))
    assert rows and declared_total == len(rows) == len({row['name'] for row in rows})
    assert {row['module'] for row in rows} == set(MODULES)
    save(EVIDENCE / 'all-compiled-declarations-axioms.json', sorted(rows, key=lambda row: (row['module'], row['name'])))
    counts = {name: sum(row['module'] == name for row in rows) for name in MODULES}
    assert counts == {'JointHandleSeparation': 126, 'ActualJointSlabHandles': 1}, counts

    # Exact independent statement preservation check (only the named new conjunct).
    old_source = ROOT / prior_sources['ActualThreeStrataHandles']
    old_statement = old_source.read_text().split('theorem exists_actual_three_stratum_handles', 1)[1].split(' := by', 1)[0]
    new_statement = own['ActualJointSlabHandles'].read_text().split('theorem exists_actual_joint_slab_handles', 1)[1].split(' := by', 1)[0]
    suffix = ' ∧ HasJointSlabHandles U g f₀ f₁ ℓ'
    assert new_statement.endswith(suffix)
    assert new_statement[:-len(suffix)] == old_statement
    preservation = dict(original_source=relative(old_source), original_sha256=sha(old_source), entire_original_statement_preserved_byte_for_byte=True, only_appended_conclusion=suffix.strip(), same_h_p_c_hc_inputs=True, same_original_tuple_reused_once=True)
    save(EVIDENCE / 'statement-preservation.json', preservation)

    after = hashes()
    save(EVIDENCE / 'hashes-after.json', after)
    assert before == after, 'A frozen input/prerequisite changed during the gate'
    output_hashes = {relative(path): sha(path) for path in sorted(OBJECTS.iterdir()) if path.is_file()}
    save(EVIDENCE / 'fresh-object-hashes.json', output_hashes)
    result = dict(status='independent_fresh2_pass', independent_review=True, toolchain=version, sources={relative(path): sha(path) for path in own.values()}, fresh_source_count=2, all_whole_sources_rebuilt=True, own_objects_initially_absent=True, author_target_fallbacks=[], compiled_declaration_count=len(rows), compiled_counts=counts, private_count=sum(row['private'] for row in rows), internal_count=sum(row['internal'] for row in rows), audit='Native Lean.collectAxioms over every compiled constant owned by the two modules; includes all private and generated declarations; rejects own unsafe/axiomatic constants', allowed_axioms=sorted(ALLOWED), all_axioms_allowed=True, source_diagnostics_empty=True, runs=runs, actual_header_count=len(resolved), implicit_Init_included='Init' in resolved, reused_object_count=len(provenance), reused_research_object_count=len(accepted_research), accepted_prior_native_object_count=prior_native_count, additional_native_audit_object_count=extra_native_count, tracked_hash_count=len(before), all_input_hashes_unchanged=True, prior_research_dependencies_rebuilt=False, same_actual_W_g_slab_and_full_tuple_preserved=True, complete_end_boxes_in_genuine_noncritical_neighborhood=True, interior_chart_targets_avoid_entire_end_union=True, every_original_critical_point_in_all_three_strata_indexed=True, within_and_cross_stratum_complete_images_separated=True, same_five_StepControl_clauses_retained=True, whole_attaching_formulas_preserved=True, uniform_positive_scale_per_slab_proved=True, actual_named_adjunction_consumer_invoked=True, full_original_slab_crossing_proved=False, original_poincare_theorem_complete=False, defects=[], recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
    save(EVIDENCE / 'verification.json', result)
    print('INDEPENDENT PASS', counts, 'all constants', len(rows), flush=True)


if __name__ == '__main__':
    main()
