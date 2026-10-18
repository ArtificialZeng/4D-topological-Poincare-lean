#!/usr/bin/env python3
"""Supplement lean_check.py with a read-only dependency lock and reader compile.

Run after the seven-source gate, passing its evidence directory. No old cache is
written. The existing AllOwned reader is compiled, then included in the census.
This is author evidence, never an independent acceptance or a library rebuild.
"""
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from collections import Counter

ROOT = Path(__file__).resolve().parents[4]
PACKAGE = Path(__file__).resolve().parent


def read(path):
    return json.loads(Path(path).read_text())


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def write(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + '\n')


def compressed(path, data):
    Path(path).write_bytes(gzip.compress(data, mtime=0))


def family(main):
    return {p.resolve() for p in [main, *main.parent.glob(main.name + '.*'),
            *main.parent.glob(main.stem + '.ir*'),
            *main.parent.glob(main.stem + '.ilean')] if p.is_file()}


def hashes(paths):
    paths = sorted(set(paths))
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        return dict(zip(map(str, paths), pool.map(sha, paths)))


def census(log):
    return Counter(line.split('\t')[1] for line in log.splitlines()
                   if line.startswith('DECL\t'))


def main():
    started = time.monotonic()
    evidence = (ROOT / sys.argv[1]).resolve()
    assert evidence.is_relative_to(ROOT / 'coord/milestones/PRE-CX001-BUNDLE')
    report = read(evidence / 'verification.json')
    assert report['status'] == 'AUTHOR_KERNEL_PASS_PENDING_PEER'
    config = read(ROOT / 'coord/LOCAL_ENVIRONMENT.json')
    legacy = Path(config['legacy_root'])
    provenance = read(PACKAGE / 'provenance.json')
    environment = read(PACKAGE / 'environment.json')
    modules = [s['module'] for s in report['sources']]
    assert len(modules) == 7 and len(set(modules)) == 7
    assert report['sources'] == [dict(path=s['copy'], sha256=s['sha256'],
                                    module=s['module'])
                                 for s in provenance['sources_in_dependency_order']]
    for row in provenance['sources_in_dependency_order']:
        assert sha(ROOT / row['original']) == sha(ROOT / row['copy']) == row['sha256']
    for path in environment['LEAN_PATH'].split(':'):
        assert not any(p.stem in modules for p in Path(path).rglob('*.olean'))

    # This old author map names the exact inherited peer/source/object pairs.
    # Bind its actual bytes and recheck pairs; do not invent a missing receipt.
    map_path = legacy / 'research/parallel_codex/lashof_initial_collar_patch/evidence/accepted-prerequisite-match.json'
    prior = read(map_path)
    controls = {map_path}
    receipts = []
    peer_dirs = [
        'research/parallel_codex/lashof_initial_collar_extension/independent-review',
        'research/parallel_codex/lashof_vertical_coordinates/independent-review',
        'research/terminal_codex_wave_20261018/periodic_lift/resume-016',
        'research/parallel_codex/lashof_cube_extension/independent-review',
    ]
    for rel in peer_dirs:
        peer = legacy / rel
        receipt_path = peer / 'root-acceptance.json'
        receipt = read(receipt_path)
        assert receipt['status'] == 'ROOT_ACCEPTED'
        controls.add(receipt_path)
        bound = {}
        for key, candidates in [
            ('verification_sha256', ['verification.json', 'evidence/verification.json']),
            ('report_sha256', ['REPORT.md']),
            ('final_freeze_sha256', ['FINAL_REVIEW_FREEZE.json', 'FINAL_FREEZE.json']),
        ]:
            matches = [peer / n for n in candidates
                       if (peer / n).is_file() and sha(peer / n) == receipt[key]]
            assert len(matches) == 1, (rel, key)
            controls.add(matches[0])
            bound[str(matches[0].relative_to(legacy))] = receipt[key]
        receipts.append(dict(path=rel + '/root-acceptance.json',
                             sha256=sha(receipt_path), bound_controls=bound,
                             scope=receipt.get('scope'),
                             complete_old_envelope_revalidated=False))

    good_peer = legacy / peer_dirs[2]
    good_sources_path = good_peer / 'source-sha256.json'
    good_freeze = read(good_peer / 'FINAL_REVIEW_FREEZE.json')['artifacts']
    assert sha(good_sources_path) == good_freeze[str(good_sources_path.relative_to(legacy))]
    good_sources = read(good_sources_path)
    controls.add(good_sources_path)
    good_source = 'research/parallel_codex/lashof_good_position_gluing/GoodPositionGluing.lean'
    good_object = good_peer / 'objects/GoodPositionGluing.olean'
    prior['GoodPositionGluing'] = dict(source=good_source,
        source_sha256=good_sources[good_source],
        sha256=good_freeze[str(good_object.relative_to(legacy))], artifacts={})

    loaded = read(evidence / 'actual-loader.json')
    assert len({m for m, _ in loaded}) == len(loaded)
    objects = Path(report['objects'])
    assert objects.is_relative_to(ROOT / '.lake/collaboration/PRE-CX001-BUNDLE')
    locked_paths = set(controls)
    records = {}
    expected_hashes = {}
    coverage = Counter()
    for module, selected in loaded:
        selected = Path(selected)
        physical = selected.resolve(strict=True)
        members = family(selected) | family(physical)
        locked_paths.update(members)
        record = dict(selected=str(selected), physical=str(physical),
                      artifacts=sorted(map(str, members)))
        if module in modules:
            assert selected == objects / (module + '.olean')
            assert sha(physical) == report['target_object_hashes'][str(physical.relative_to(ROOT))]
            record['boundary'] = 'fresh_bundle_target'
        elif module in prior:
            old = prior[module]
            source = legacy / old['source']
            expected_hashes[str(source)] = old['source_sha256']
            expected_hashes[str(physical)] = old['sha256']
            locked_paths.add(source)
            for name, digest in old['artifacts'].items():
                path = legacy / name
                expected_hashes[str(path.resolve(strict=True))] = digest
                locked_paths.add(path.resolve(strict=True))
            record.update(boundary='inherited_pair_rechecked', source=str(source),
                          source_sha256=old['source_sha256'])
        else:
            # All extra modules introduced by importing Lean for the audit must
            # come from the pinned official toolchain, not another research cache.
            toolchain = Path(config['lean']).parents[1]
            assert physical.is_relative_to(toolchain / 'lib/lean'), (module, physical)
            source = toolchain / 'src/lean' / Path(*module.split('.')).with_suffix('.lean')
            if source.is_file():
                locked_paths.add(source)
                record['source'] = str(source)
            record['boundary'] = 'pinned_toolchain_audit_dependency_current_hash_lock'
        coverage[record['boundary']] += 1
        records[module] = record

    for path in [PACKAGE / 'provenance.json', PACKAGE / 'environment.json',
                 Path(__file__), evidence / 'AllOwned.lean', ROOT / 'tools/lean_check.py']:
        locked_paths.add(path)
    for row in provenance['sources_in_dependency_order']:
        locked_paths.update([ROOT / row['original'], ROOT / row['copy']])
    print('Locking', len(locked_paths), 'physical source/object/native files.', flush=True)
    before = hashes(locked_paths)
    for path, digest in expected_hashes.items():
        assert before[path] == digest, ('inherited receipt pair drift', path)
    assert census((evidence / 'axioms.txt').read_text()).keys() == set(modules)

    env = os.environ.copy()
    env.pop('LEAN_SYSROOT', None)
    env.pop('LEAN_SRC_PATH', None)
    env['LEAN_PATH'] = ':'.join([str(objects),
        str(Path(config['lean']).parents[1] / 'lib/lean'), environment['LEAN_PATH']])
    reader = evidence / 'AllOwned.lean'
    reader_object = objects / 'AllOwned.olean'
    assert not reader_object.exists()
    command = [config['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
               '--root=' + str(evidence), str(reader), '-o', str(reader_object)]
    result = subprocess.run(command, cwd=evidence, env=env, text=True, capture_output=True)
    reader_log = result.stdout + result.stderr
    compressed(evidence / 'reader-compile.txt.gz', reader_log.encode())
    assert result.returncode == 0, reader_log[-4000:]
    assert census(reader_log) == census((evidence / 'axioms.txt').read_text())

    # The extra stdin reader audits the compiled AllOwned module too, including
    # any generated declarations, without adding another committed Lean file.
    audit = reader.read_text().replace('import Lean\n', 'import AllOwned\nimport Lean\n')
    audit = audit.replace('let targets : Array Name := #[',
                          'let targets : Array Name := #[`AllOwned,')
    audit_command = [config['lean'], '--stdin']
    result = subprocess.run(audit_command, input=audit, cwd=ROOT, env=env,
                            text=True, capture_output=True)
    audit_log = result.stdout + result.stderr
    compressed(evidence / 'locked-audit.txt.gz', audit_log.encode())
    assert result.returncode == 0, audit_log[-4000:]
    assert census(audit_log) == census(reader_log)
    actual = dict(line.split('\t', 2)[1:] for line in audit_log.splitlines()
                  if line.startswith('LOAD\t'))
    assert set(actual) == set(dict(loaded)) | {'AllOwned'}
    assert all(actual[m] == p for m, p in loaded)
    assert actual['AllOwned'] == str(reader_object)
    assert all(Path(row['selected']).resolve() == Path(row['physical'])
               for row in records.values())
    after = hashes(locked_paths)
    assert before == after, 'Locked dependency/source/native file changed during reader audit'
    lock = dict(modules=records, physical_file_sha256=before,
                inherited_expected_hashes=expected_hashes)
    compressed(evidence / 'dependency-lock.json.gz', json.dumps(lock, sort_keys=True).encode())
    counts = census(audit_log)
    summary = dict(status='LOCKED_AUTHOR_KERNEL_PASS_PENDING_PEER',
        reader_compile_command=command, reader_compile_exit=0,
        reader_compile_output_sha256=hashlib.sha256(reader_log.encode()).hexdigest(),
        native_audit_command=audit_command, native_audit_stdin=audit,
        native_audit_exit=0, all_owned_count=sum(counts.values()), module_counts=dict(counts),
        compiled_reader_owned_count=counts['AllOwned'],
        compiled_reader_sha256=sha(reader), compiled_reader_object_sha256=sha(reader_object),
        dependency_file_count=len(before), inherited_expected_hashes_checked=len(expected_hashes),
        dependency_coverage=dict(coverage), all_seven_loaded_from_fresh_prefix=True,
        loaded_modules=len(loaded), loaded_modules_with_reader=len(actual),
        sources_and_dependency_hashes_unchanged=True, original_receipt_controls=receipts,
        whole_old_cache_rebuilt=False, whole_old_declarations_reaudited=False,
        complete_old_acceptance_envelopes_revalidated=False,
        independent_review_complete=False, integration_performed=False,
        four_separate_parent_nodes_remain='BLOCKED',
        elapsed_seconds=round(time.monotonic()-started, 3))
    write(evidence / 'locked-verification.json', summary)
    print(json.dumps({k: summary[k] for k in ['status','all_owned_count','module_counts',
          'dependency_file_count','dependency_coverage','elapsed_seconds']}), flush=True)


if __name__ == '__main__':
    main()
