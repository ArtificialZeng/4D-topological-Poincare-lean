#!/usr/bin/env python3
"""Prepared integration-only gates. No Git/state/acceptance mutation.

Default: display the selected plan. Only root's explicit --execute runs Lean and
writes new integration evidence. A prior successful/failed attempt is never reused.
"""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import traceback
import uuid
from pathlib import Path

HERE = Path(__file__).resolve().parent
MANIFEST = HERE / 'MANIFEST.json'


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def regular_under(root, relative):
    rel = Path(relative)
    if rel.is_absolute() or not rel.parts or any(x in ('.', '..') for x in rel.parts):
        raise RuntimeError('Unsafe relative source/evidence path: ' + str(relative))
    current = root
    for index, part in enumerate(rel.parts):
        current = current / part
        mode = current.lstat().st_mode
        if stat.S_ISLNK(mode):
            raise RuntimeError('Symlink in source/evidence path: ' + str(current))
        wanted = stat.S_ISREG(mode) if index == len(rel.parts) - 1 else stat.S_ISDIR(mode)
        if not wanted:
            raise RuntimeError('Nonregular source/evidence path: ' + str(current))
    return current


def clean_environment():
    names = {'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP',
             'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}
    env = {k: v for k, v in os.environ.items() if k in names}
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    return env


def git_read(root, env, *args):
    # Read-only Git commands only. Optional index-refresh locks are disabled.
    return subprocess.check_output(['git', '--no-optional-locks', *args],
                                   cwd=root, env=env, timeout=30)


def run_group(root, manifest, group, expected_head, env):
    spec = manifest['groups'][group]
    milestone = root / 'coord/milestones' / spec['task']
    # No output directory is reused, even if a previous gate passed.
    milestone.mkdir(parents=True, exist_ok=True)
    assert milestone.resolve() == milestone
    attempt = milestone / ('prepared-' + datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ') + '-' + uuid.uuid4().hex[:8])
    attempt.mkdir(exist_ok=False)
    controls = {}

    def pin(path, expected=None):
        physical = Path(path).resolve(strict=True)
        value = digest(physical)
        if expected is not None and value != expected:
            raise RuntimeError('Input hash drift: ' + str(path))
        key = str(physical)
        if key in controls and controls[key] != value:
            raise RuntimeError('Conflicting input hash: ' + key)
        controls[key] = value

    def freeze(entry, revision):
        bank = Path(entry['root'])
        file = bank / entry['file']
        pin(file, entry['sha256'])
        relative = str(file.relative_to(Path('/Users/zeng/Lean4D-worktrees/codex')))
        blob = git_read(root, env, 'show', revision + ':' + relative)
        assert hashlib.sha256(blob).hexdigest() == entry['sha256'], 'Commit/manifest mismatch'
        rows = read(file)['files']
        if isinstance(rows, dict):
            rows = [dict(v, path=k) if isinstance(v, dict) else {'path': k, 'sha256': v}
                    for k, v in rows.items()]
        for row in rows:
            pin(regular_under(bank, row['path']), row['sha256'])

    try:
        pin(MANIFEST); pin(__file__)
        for item in ('integration_driver', 'integration_environment'):
            pin(regular_under(root, manifest[item]['path']), manifest[item]['sha256'])
        pin(manifest['tool']['path'], manifest['tool']['sha256'])
        freeze(spec['author'], spec['author_revision'])
        freeze(spec['peer'], spec['peer_revision'])
        peer = Path(spec['peer']['root'])
        prior = peer / spec['peer_evidence']
        pairs = read(prior / 'inherited-source-object-pairs.json')
        families = read(prior / 'native-family-bindings.json')
        aliases = read(prior / 'namespace-aliases.json')
        bookend = peer / spec['peer_bookend']
        old_before = read(bookend / 'hashes-before.json')
        assert old_before == read(bookend / 'hashes-after.json')
        assert len(pairs) == spec['expected_old_modules']
        assert len(families) == spec['expected_old_family_files']
        for path, value in old_before.items():
            pin(path, value)
        for module, row in pairs.items():
            pin(row['source'], row['source_sha256'])
            pin(row['physical_object'], row['object_sha256'])
            assert str(Path(row['selected_object']).resolve(strict=True)) == row['physical_object']
        for path, value in families.items():
            pin(path, value)
        for selected, physical in aliases.items():
            assert str(Path(selected).resolve(strict=True)) == physical
        overlap = [m for m, row in pairs.items()
                   if row.get('inherited_role') == 'READ_ONLY_FRESH277_EXACT_REFERENCE_DISPOSITION']
        assert len(overlap) == spec['expected_reference277_overlap']
        modules = [s['module'] for s in spec['sources']]
        assert len(set(modules)) == len(modules) and not (set(modules) & set(pairs))
        for prefix in spec['old_prefixes']:
            assert Path(prefix).is_dir() and '/development/' not in prefix
            for module in modules:
                assert not (Path(prefix) / (module + '.olean')).exists(), 'Target fallback in old prefix'
        for source in spec['sources']:
            path = regular_under(root, source['integration_path'])
            assert path.stem == source['module']
            pin(path, source['sha256'])
            for revision in (expected_head, spec['author_revision']):
                blob = git_read(root, env, 'show', revision + ':' + source['integration_path'])
                assert hashlib.sha256(blob).hexdigest() == source['sha256'], 'Committed source mismatch'
        reader = regular_under(peer, spec['peer_reader'])
        pin(reader)
        (attempt / 'AllOwned.input').write_bytes(reader.read_bytes())
        write(attempt / 'inherited-source-object-pairs.json', pairs)
        write(attempt / 'native-family-bindings.json', families)
        write(attempt / 'namespace-aliases.json', aliases)
        write(attempt / 'PRIOR_HASH_CONTROLS.json', controls)
        write(attempt / 'environment.json', {
            'LEAN_PATH': os.pathsep.join(spec['old_prefixes']),
            'scope': 'Actual integration whole-source fresh gate. Exact nonauthor peer inherited source/main/native-family controls; no author/development target fallback. Old reference277 disposition remains scoped, historical strict FAIL preserved; every freshly compiled target remains strict/std3.'})
        environment_relative = str((attempt / 'environment.json').relative_to(root))
        command = [sys.executable, str(root / manifest['integration_driver']['path']),
                   '--task', spec['task'], '--environment', environment_relative]
        command += [s['integration_path'] for s in spec['sources']]
        write(attempt / 'RUN_PLAN.json', {'command': command, 'expected_head': expected_head,
              'author_revision': spec['author_revision'], 'peer_revision': spec['peer_revision'],
              'source_order': modules, 'new_owned': spec['expected_new_owned'],
              'reference_owned': spec['expected_reference_owned'],
              'new_mathematical_sources': spec['new_mathematical_sources'],
              'reference_source_recompiles': spec['reference_source_recompiles']})
        process = subprocess.run(command, cwd=root, env=env, text=True,
                                 capture_output=True, timeout=900)
        (attempt / 'driver.log').write_text(process.stdout + process.stderr)
        assert process.returncode == 0, 'Integration driver failed; all evidence retained'
        summary = json.loads(process.stdout.splitlines()[-1])
        evidence = Path(summary['evidence'])
        assert evidence.parent == milestone and evidence.resolve() == evidence
        receipt_path = regular_under(evidence, 'verification.json')
        receipt = read(receipt_path)
        assert receipt['status'] == 'AUTHOR_KERNEL_PASS_PENDING_PEER'
        assert receipt['source_commit_at_start'] == receipt['source_commit_at_end'] == expected_head
        assert receipt['driver_sha256_at_start'] == manifest['integration_driver']['sha256']
        assert receipt['tool_sha256'] == manifest['tool']['sha256']
        assert receipt['all_owned_count'] == spec['expected_all_owned'] and receipt['axiom_audit_exit'] == 0
        assert receipt['sources'] == [{'path': s['integration_path'], 'sha256': s['sha256'],
                                      'module': s['module']} for s in spec['sources']]
        assert len(receipt['runs']) == len(modules)
        assert all(run['exit_code'] == 0 and run['diagnostics'] == '' for run in receipt['runs'])
        objects = Path(receipt['objects'])
        expected_parent = root / '.lake/collaboration' / spec['task']
        assert objects.parent.parent == expected_parent and objects.resolve() == objects
        suffixes = ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']
        allowed_names = {m + suffix for m in modules for suffix in suffixes}
        assert all(q.is_file() and not q.is_symlink() and q.name in allowed_names for q in objects.iterdir())
        assert all((objects / (m + '.olean')).is_file() for m in modules)
        fresh_before = {str(q): digest(q) for q in objects.iterdir()}
        write(attempt / 'fresh-native-before-audit.json', fresh_before)
        for relative, expected in receipt['target_object_hashes'].items():
            assert digest(root / relative) == expected
        lean_env = dict(env, LEAN_PATH=os.pathsep.join([str(objects),
                        str(Path(manifest['tool']['path']).parent.parent / 'lib/lean'),
                        *spec['old_prefixes']]))
        audit = subprocess.run([manifest['tool']['path'], '-DautoImplicit=false',
                               '-DmaxHeartbeats=4000000', '--stdin'], cwd=root,
                               env=lean_env, input=reader.read_text(), text=True,
                               capture_output=True, timeout=300)
        text = audit.stdout + audit.stderr
        (attempt / 'native-stored-owned-and-literal-consumers.log').write_text(text)
        assert audit.returncode == 0 and not re.search(r'\berror:|\bwarning:|sorryAx', text)
        actual, owned, coverage = {}, [], None
        for line in text.splitlines():
            if line.startswith('LOAD\t'):
                _, name, path = line.split('\t'); assert name not in actual; actual[name] = path
            elif line.startswith('DECL\t'):
                _, name, internal, private, axioms = line.split('\t')
                module = 'PunctureClosedMargin'
                owned.append({'module': module, 'name': name, 'internal': internal == 'true',
                              'private': private == 'true', 'axioms': axioms})
            elif line.startswith('COVERAGE\t'):
                _, stored, indexed = line.split('\t'); coverage = [int(stored), int(indexed)]
        assert coverage == [spec['expected_all_owned']] * 2
        assert len(owned) == len({d['name'] for d in owned}) == spec['expected_all_owned']
        for source in spec['sources']:
            assert sum(d['module'] == source['module'] for d in owned) == source['owned']
        assert len(actual) == spec['expected_actual_loader']
        assert set(actual) == set(pairs) | set(modules)
        driver_loader = dict(read(evidence / 'actual-loader.json'))
        assert actual == driver_loader
        for module, path in actual.items():
            if module in modules:
                assert path == str(objects / (module + '.olean'))
            else:
                assert str(Path(path).resolve(strict=True)) == pairs[module]['physical_object']
                assert digest(path) == pairs[module]['object_sha256']
        for selected, physical in aliases.items():
            assert str(Path(selected).resolve(strict=True)) == physical
        assert all(q.is_file() and not q.is_symlink() and q.name in allowed_names for q in objects.iterdir())
        for source in spec['sources']:
            assert digest(regular_under(root, source['integration_path'])) == source['sha256']
        fresh_after = {str(q): digest(q) for q in objects.iterdir() if q.is_file()}
        write(attempt / 'fresh-native-after-audit.json', fresh_after)
        assert fresh_after == fresh_before
        after = {path: digest(path) for path in controls}
        write(attempt / 'HASH_CONTROLS_AFTER.json', after)
        assert after == controls
        write(attempt / 'all-owned.json', owned)
        write(attempt / 'actual-loader.json', actual)
        fresh_pairs = {s['module']: {
            'source': str(root / s['integration_path']), 'source_sha256': s['sha256'],
            'physical_object': str(objects / (s['module'] + '.olean')),
            'selected_object': str(objects / (s['module'] + '.olean')),
            'object_sha256': digest(objects / (s['module'] + '.olean')),
            'family': {q: h for q, h in fresh_after.items() if Path(q).name.startswith(s['module'] + '.')},
            'role': 'ACTUAL_INTEGRATION_FRESH_COMPLETE_SOURCE',
            'credit': s['credit']} for s in spec['sources']}
        write(attempt / 'fresh-source-object-pairs.json', fresh_pairs)
        write(attempt / 'actual-source-object-pairs.json', dict(pairs, **fresh_pairs))
        result = {'status': 'INTEGRATION_FRESH_GATE_PASS_AWAITING_ROOT_ACCEPTANCE',
                  'task': spec['task'], 'group': group, 'head': expected_head,
                  'source_count': len(modules), 'all_owned': len(owned),
                  'new_owned': spec['expected_new_owned'], 'reference_owned': spec['expected_reference_owned'],
                  'reference_source_recompiles': spec['reference_source_recompiles'],
                  'actual_loader': len(actual), 'old_modules': len(pairs),
                  'old_native_families': len(families), 'hash_controls_fixed': len(controls),
                  'unpaired_old': 0, 'target_strict_std3': True, 'zero_diagnostics': True,
                  'reference277_loaded': len(overlap), 'reference_disposition': manifest['reference_disposition'],
                  'historical_reference_strict_FAIL_preserved': True,
                  'whole_library_strict_PASS_claimed': False,
                  'kernel_receipt': str(receipt_path.relative_to(root)), 'kernel_receipt_sha256': digest(receipt_path),
                  'objects': str(objects), 'postcheck_evidence': str(attempt),
                  'author_revision': spec['author_revision'], 'peer_revision': spec['peer_revision'],
                  'peer_final_sha256': spec['peer']['sha256'],
                  'semantic_boundary': spec['semantic_boundary'],
                  'git_or_registry_mutation': False, 'root_acceptance_claimed': False,
                  'whole_family_or_S2_claimed': False}
        write(attempt / 'KERNEL_SOURCE_POSTCHECK.json', dict(result,
              status='PASS_PENDING_HEAD_INDEX_STATE_POSTCHECK'))
        return attempt, result
    except BaseException as error:
        write(attempt / 'FAILED_ATTEMPT.json', {'status': 'FAIL_EVIDENCE_RETAINED_NO_ACCEPTANCE',
              'exception': repr(error), 'traceback': traceback.format_exc()})
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--group', choices=['margin'], default='margin')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--expected-head', help='Root supplies exact actual integration40hex HEAD after intake')
    args = parser.parse_args()
    manifest = read(MANIFEST)
    groups = [args.group]
    if not args.execute:
        print(json.dumps({'status': 'PLAN_ONLY_NO_GATE_RUN', 'groups': {g: manifest['groups'][g] for g in groups}}, indent=2))
        return
    assert args.expected_head and re.fullmatch(r'[0-9a-f]{40}', args.expected_head)
    root = Path(manifest['integration_root']); assert root.resolve() == root
    env = clean_environment()
    common = Path(git_read(root, env, 'rev-parse', '--git-common-dir').decode().strip())
    if not common.is_absolute():
        common = (root / common).resolve()
    lock_path = common / 'proof-orchestrator/scheduler.lock'
    assert lock_path.is_file() and not lock_path.is_symlink(), 'Require existing scheduler lock'
    with lock_path.open('rb') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        state_path = regular_under(root, 'coord/orchestrator/state.json')
        assert not read(state_path).get('jobs'), 'Active scheduler jobs; do not overlap'
        state_hash = digest(state_path)
        git_dir = Path(git_read(root, env, 'rev-parse', '--absolute-git-dir').decode().strip())
        index = git_dir / 'index'; index_hash = digest(index)
        assert git_read(root, env, 'rev-parse', 'HEAD').decode().strip() == args.expected_head
        assert git_read(root, env, 'branch', '--show-current').decode().strip() == 'integration'
        for group in groups:
            attempt, result = run_group(root, manifest, group, args.expected_head, env)
            try:
                assert git_read(root, env, 'rev-parse', 'HEAD').decode().strip() == args.expected_head
                assert digest(index) == index_hash and digest(state_path) == state_hash
                write(attempt / 'HEAD_INDEX_STATE_PRESERVED.json', {'pass': True,
                      'head': args.expected_head, 'index_sha256': index_hash, 'state_sha256': state_hash})
                write(attempt / 'READY_FOR_ROOT_ACCEPTANCE.json', result)
            except BaseException as error:
                write(attempt / 'FAILED_ATTEMPT.json', {'status': 'FAIL_HEAD_INDEX_STATE_NO_ACCEPTANCE',
                      'exception': repr(error), 'traceback': traceback.format_exc()})
                raise
            print(str(attempt / 'READY_FOR_ROOT_ACCEPTANCE.json'), flush=True)


if __name__ == '__main__':
    main()
