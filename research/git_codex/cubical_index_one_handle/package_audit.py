"""Exact-blob staging, inherited-pair locks, and post-driver consumer checks.

Run prepare, then the unmodified tools/lean_check.py with ordered_sources.json,
then finish. All caches are read only; only this package and its milestone are written.
"""
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LOCAL = HERE / '.local/run4'
PROOF = 'f5c7d0147843ff96f254c7d3fdadc6db6eedf021'
PEER = 'b496c270066848e585af6844b73794ba36c5009b'
MANUAL = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex')
TASK = 'CX101-CLOSED-PACKAGE'


def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def git(ref, path):
    return subprocess.check_output(['git', 'show', ref + ':' + path], cwd=ROOT)


def read(path):
    return json.loads(Path(path).read_text())


def save(path, value):
    Path(path).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def clean(text):
    # Only the import prefix is inspected; delimiters inside later strings do not matter.
    result = []; i = depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1; i += 2
        elif depth:
            if text[i] == '\n': result.append('\n')
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            result.append(text[i]); i += 1
    return ''.join(result)


def imports(path):
    result = []; prelude = False
    for line in clean(Path(path).read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        match = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not match: break
        result += match[1].split()
    if not prelude and 'Init' not in result: result.insert(0, 'Init')
    return result


def prepare():
    LOCAL.mkdir(parents=True, exist_ok=False)
    manifest = read(ROOT / 'coord/tasks/CX101-CLOSED-PACKAGE-sources.json')
    assert manifest['proof_commit'] == PROOF
    records = manifest['ordered_sources']; targets = [r['module'] for r in records]
    assert len(targets) == len(set(targets)) == 20
    copies = []; seen = set()
    for record in records:
        raw = git(PROOF, record['source_path'])
        assert hashlib.sha256(raw).hexdigest() == record['sha256']
        path = HERE / (record['module'] + '.lean')
        if path.exists():
            assert path.read_bytes() == raw
        else:
            path.write_bytes(raw)
        # The frozen list omits implicit Init in restoration/binding. Check
        # all explicit non-Init edges and separately retain actual headers.
        assert [m for m in imports(path) if m != 'Init'] == [m for m in record['imports'] if m != 'Init'], record['module']
        assert all(m in seen for m in record['imports'] if m in targets)
        seen.add(record['module'])
        copies.append({**record, 'destination': str(path.relative_to(ROOT)),
                       'git_blob': subprocess.check_output(['git', 'rev-parse', PROOF + ':' + record['source_path']], cwd=ROOT, text=True).strip()})
    save(HERE / 'source-copy-map.json', {'proof_commit': PROOF, 'exact_bytes': True, 'copies': copies})
    save(HERE / 'ordered_sources.json', [r['destination'] for r in copies])
    cfg = read(ROOT / 'coord/LOCAL_ENVIRONMENT.json')
    tool = Path(cfg['lean']); native = tool.parent.parent / 'lib/lean'
    frozen_raw = git(PROOF, 'research/git_codex/original_cubical_handle_binding/evidence/environment.json')
    (HERE / 'frozen-binding-environment.json').write_bytes(frozen_raw)
    frozen = json.loads(frozen_raw)
    prefixes = list(dict.fromkeys([native, *map(Path, frozen['LEAN_PATH'].split(':'))]))
    integration = subprocess.check_output(['git', 'rev-parse', 'integration'], cwd=ROOT, text=True).strip()
    state = json.loads(git(integration, 'coord/orchestrator/state.json'))
    authority = {}; bundle = {}; controls = {}
    for task in ['PRE-CX001-BUNDLE', 'CX-101-SPATIAL']:
        t = state['tasks'][task]; a = t['acceptance']; ap = Path(a['path'])
        assert t['state'] == 'MERGED' and digest(ap) == a['sha256']
        accepted = read(ap); union = t['union_validation']; receipt = Path(union['receipt_path'])
        assert accepted['integration_sha'] == union['candidate_sha'] == t['integration_sha']
        assert union['status'] == 'PASS' and union['axioms']['status'] == 'PASS'
        assert digest(receipt) == union['receipt_sha256'] == accepted['union_receipt_sha256']
        controls[str(ap)] = digest(ap); controls[str(receipt)] = digest(receipt)
        authority[task] = {'integration_ref_snapshot': integration, 'acceptance': a,
                           'candidate_sha': t['candidate_sha'], 'integration_sha': t['integration_sha'],
                           'union_receipt': str(receipt), 'union_receipt_sha256': digest(receipt),
                           'objects': union['objects'], 'scope': 'Previously accepted, inherited, not rebuilt in this package'}
        if task == 'PRE-CX001-BUNDLE':
            artifact_hashes = {x['path']: x['sha256'] for x in union['artifacts']}
            for source in union['sources']:
                if source['module'] == 'AllOwned': continue
                physical_source = ROOT / source['path']
                assert digest(physical_source) == source['sha256']
                assert hashlib.sha256(git(t['integration_sha'], source['path'])).hexdigest() == source['sha256']
                obj = Path(union['objects']) / (source['module'] + '.olean')
                assert digest(obj) == artifact_hashes['objects/' + obj.name]
                bundle[source['module']] = {**source, 'source': str(physical_source),
                                            'object': str(obj), 'object_sha256': digest(obj)}
            assert len(bundle) == 7
    save(HERE / 'accepted-dependencies.json', {'authorities': authority, 'bundle_physical_pairs': bundle})
    # The manual inventories are read only. No manual target object is inherited.
    bank_dir = MANUAL / 'finite_grid_handle_assembly/evidence'
    header_file = bank_dir / 'real-headers.json'; bank_file = bank_dir / 'prerequisite-pairs.json'
    old_hash_file = bank_dir / 'hashes-before.json'
    headers = read(header_file); bank = read(bank_file); prior_hashes = read(old_hash_file)
    for p in [header_file, bank_file, old_hash_file]: controls[str(p)] = digest(p)
    supplement = git(PEER, 'research/git_codex/finite_grid_handle_assembly_peer/PROVENANCE_SUPPLEMENT.json')
    (HERE / 'frozen-peer-provenance-supplement.json').write_bytes(supplement)
    sources = {m: Path(r['source']) for m, r in headers.items()}
    sources.update({m: HERE / (m + '.lean') for m in targets})
    sources.update({m: Path(r['source']) for m, r in bundle.items()})
    edges = {}; resolved = {}

    def visit(module):
        if module in resolved: return
        source = sources.get(module, tool.parent.parent / 'src/lean' / (module.replace('.', '/') + '.lean'))
        assert source.is_file(), (module, source)
        resolved[module] = source; edges[module] = imports(source)
        for dep in edges[module]: visit(dep)

    for module in targets: visit(module)
    mathematical_modules = set(resolved)
    visit('Lean')
    audit_only_modules = set(resolved) - mathematical_modules
    assert 'LashofHandleContract' in resolved
    assert not any(m.endswith('.LashofHandleContract') for m in resolved)
    overlay = LOCAL / 'inherited'; overlay.mkdir()
    pairs = {}; locks = dict(controls)
    for module, source in resolved.items():
        locks[str(source.resolve())] = digest(source)
        if module in targets: continue
        fragment = Path(module.replace('.', '/') + '.olean')
        if module in bundle:
            selected = Path(bundle[module]['object'])
        else:
            selected = next((p / fragment for p in prefixes if (p / fragment).is_file()), None)
            assert selected is not None, ('Missing prerequisite', module)
            prior = bank.get(module)
            if prior:
                assert digest(source) == prior['source_sha256'], ('Source drift', module)
                assert digest(selected) == prior['sha256'], ('Object drift', module)
            elif module in audit_only_modules:
                assert source.is_relative_to(tool.parent.parent / 'src/lean')
                assert selected.is_relative_to(native), ('Audit reader dependency is not pinned native Lean', module)
            else:
                assert str(source.resolve()) in prior_hashes and digest(source) == prior_hashes[str(source.resolve())], ('Unbound source', module)
                assert str(selected.resolve()) in prior_hashes and digest(selected) == prior_hashes[str(selected.resolve())], ('Unbound object', module)
        family = []
        # Lean 4.35 native bytecode also needs the .ir.sig declaration index.
        for physical in [selected, selected.with_suffix('.olean.private'), selected.with_suffix('.olean.server'), selected.with_suffix('.ir'), selected.with_suffix('.ir.sig')]:
            if not physical.is_file(): continue
            locks[str(physical.resolve())] = digest(physical)
            if not selected.is_relative_to(native):
                link = overlay / fragment.parent / physical.name
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to(physical.resolve())
            family.append({'original_selection': str(physical), 'physical': str(physical.resolve()), 'sha256': digest(physical)})
        loader = selected if selected.is_relative_to(native) else overlay / fragment
        pairs[module] = {'source': str(source), 'source_sha256': digest(source),
                         'expected_loader': str(loader), 'physical_object': str(selected.resolve()),
                         'sha256': digest(selected), 'family': family,
                         'authority': 'PRE-CX001-BUNDLE assembled receipt' if module in bundle else ('Pinned official Lean audit-reader dependency' if module in audit_only_modules else 'Frozen inherited source/object bank; original acceptance scope only')}
    assert all(not (overlay / (m + '.olean')).exists() and not (native / (m + '.olean')).exists() for m in targets)
    contract = ROOT / 'coord/tasks/CX-101.md'
    quoted = contract.read_text().split('```lean')[2].split('```')[0]
    definition = quoted[quoted.index(' def CubicalIndexOneHandleInput'):quoted.index('\nend LashofHandleContract')].strip()
    assert definition in resolved['LashofHandleContract'].read_text()
    save(HERE / 'contract-identity.json', {'source': str(resolved['LashofHandleContract']),
          'source_sha256': digest(resolved['LashofHandleContract']),
          'physical_object': pairs['LashofHandleContract']['physical_object'],
          'object_sha256': pairs['LashofHandleContract']['sha256'],
          'task_definition_verbatim_equal': True, 'loaded_contract_module': 'LashofHandleContract',
          'canonical_qualified_contract_loaded': False, 'existing_definition': definition,
          'RegularFamily_or_AgreeNear_redefined': False})
    locks[str(contract)] = digest(contract)
    environment = {'LEAN_PATH': str(overlay), 'scope': 'Fresh twenty exact frozen sources, no target fallback. Seven PRE-CX001-BUNDLE predecessors inherited from accepted assembled objects; original flat contract and other locked legacy prerequisites inherited, not rebuilt. Author check pending opposite review and independent candidate/assembled gates.',
                   'target_modules_excluded_from_inherited_prefix': targets,
                   'inherited_overlay': 'Read-only symlink inputs only; no permission changes, no writes through links.'}
    save(HERE / 'environment.json', environment)
    for p in [Path(__file__), ROOT / 'tools/lean_check.py', ROOT / 'coord/LOCAL_ENVIRONMENT.json', tool,
              HERE / 'environment.json', HERE / 'source-copy-map.json', HERE / 'accepted-dependencies.json',
              HERE / 'frozen-binding-environment.json', HERE / 'frozen-peer-provenance-supplement.json', HERE / 'contract-identity.json']:
        locks[str(p.resolve())] = digest(p)
    save(LOCAL / 'inherited-pairs.json', pairs); save(LOCAL / 'source-headers.json', {m: {'source': str(resolved[m]), 'imports': v} for m, v in edges.items()})
    save(LOCAL / 'hashes-before.json', locks)
    # Equivalence of accepted spatial bodies is exact after only import identities change.
    equivalence = []
    for original, flat in [('SourceOpenTransport', 'FlatSourceOpenTransport'), ('CollarGermCompression', 'FlatCollarGermCompression'), ('CollarGermTransport', 'FlatCollarGermTransport')]:
        old = git('c54011de3cc7d4d36695d9efddeb6f0606f5bede', 'research/git_codex/collar_germ_compression/' + original + '.lean').decode()
        new = (HERE / (flat + '.lean')).read_text()
        normalized = old.replace('Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract', 'LashofHandleContract')
        normalized = normalized.replace('import SourceOpenTransport', 'import FlatSourceOpenTransport').replace('import CollarGermCompression', 'import FlatCollarGermCompression')
        assert normalized == new, ('Unexpected spatial body change', flat)
        equivalence.append({'accepted_module': original, 'flat_module': flat, 'same_bytes_after_import_identity_substitution': True,
                            'accepted_sha256': hashlib.sha256(old.encode()).hexdigest(), 'flat_sha256': digest(HERE / (flat + '.lean'))})
    save(HERE / 'spatial-equivalence.json', {'accepted_candidate': 'c54011de3cc7d4d36695d9efddeb6f0606f5bede', 'copies': equivalence,
           'substitutions': ['canonical-qualified LashofHandleContract import -> flat LashofHandleContract import', 'SourceOpenTransport import -> FlatSourceOpenTransport import', 'CollarGermCompression import -> FlatCollarGermCompression import'],
           'RegularFamily_and_AgreeNear_redefined': False})
    print(json.dumps({'stage': 'PREPARED', 'targets': len(targets), 'inherited_modules': len(pairs), 'locked_files': len(locks), 'bundle_modules': list(bundle)}), flush=True)


def finish():
    report_dir = max((ROOT / 'coord/milestones' / TASK).iterdir())
    report = read(report_dir / 'verification.json')
    assert report['status'] == 'AUTHOR_KERNEL_PASS_PENDING_PEER' and report['axiom_audit_exit'] == 0
    copies = read(HERE / 'source-copy-map.json')['copies']; targets = [r['module'] for r in copies]
    assert [r['module'] for r in report['sources']] == targets
    assert len(report['runs']) == 20 and all(x['exit_code'] == 0 and x['diagnostics'] == '' for x in report['runs'])
    assert all(digest(ROOT / r['destination']) == r['sha256'] for r in copies)
    before = read(LOCAL / 'hashes-before.json'); after = {p: digest(p) for p in before}
    save(LOCAL / 'hashes-after.json', after); assert before == after
    pairs = read(LOCAL / 'inherited-pairs.json'); headers = read(LOCAL / 'source-headers.json')
    actual = dict(read(report_dir / 'actual-loader.json'))
    assert set(actual) == set(headers), ('Header/loader mismatch', set(actual) ^ set(headers))
    objects = Path(report['objects'])
    for module, loader in actual.items():
        expected = str(objects / (module + '.olean')) if module in targets else pairs[module]['expected_loader']
        assert loader == expected, ('Loader mismatch', module, loader, expected)
    declarations = [line.split('\t')[1:] for line in (report_dir / 'axioms.txt').read_text().splitlines() if line.startswith('DECL\t')]
    counts = collections.Counter(d[0] for d in declarations)
    assert set(counts) == set(targets) and len(declarations) == report['all_owned_count']
    final = next(d for d in declarations if d[1] == 'LashofOriginalCubicalHandleBinding.cubicalIndexOneHandle')
    assert set(re.findall(r'(?:propext|Classical.choice|Quot.sound)', final[4])) == {'propext', 'Classical.choice', 'Quot.sound'}
    # Exact type checking, with no added input, under the same fresh target prefix.
    query = 'import OriginalCubicalHandleBinding\nexample : LashofHandleContract.CubicalIndexOneHandleInput := LashofOriginalCubicalHandleBinding.cubicalIndexOneHandle\n#print LashofOriginalCubicalHandleBinding.cubicalIndexOneHandle\n#print axioms LashofOriginalCubicalHandleBinding.cubicalIndexOneHandle\n'
    cfg = read(ROOT / 'coord/LOCAL_ENVIRONMENT.json'); env = {k: v for k, v in os.environ.items() if k in ['PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ']}
    env['LEAN_PATH'] = str(objects) + ':' + read(HERE / 'environment.json')['LEAN_PATH']
    checked = subprocess.run([cfg['lean'], '--stdin'], input=query, text=True, capture_output=True, env=env, cwd=ROOT)
    (report_dir / 'exact-type.txt').write_text(checked.stdout + checked.stderr)
    assert checked.returncode == 0 and 'error:' not in checked.stdout
    # Preserve generated readers and large logs locally without adding incidental Lean sources.
    archive = LOCAL / 'driver-evidence'; archive.mkdir()
    for name in ['AllOwned.lean', 'actual-loader.json', 'axioms.txt']:
        (report_dir / name).rename(archive / name)
    archive_files = [*LOCAL.rglob('*.json'), *archive.iterdir()]
    archive_index = [{'path': str(p), 'sha256': digest(p), 'bytes': p.stat().st_size} for p in archive_files if p.is_file() and not p.is_symlink()]
    save(report_dir / 'archive-index.json', archive_index)
    summary = {'status': 'AUTHOR_LOCKED_FRESH20_ALL_OWNED_PASS_PENDING_PEER', 'fresh_source_count': 20,
               'single_initially_empty_target_prefix': report['objects'], 'source_order_exact': True,
               'whole_source_zero_diagnostics': True, 'all_owned_count': len(declarations),
               'per_module_owned_in_source_order': {m: counts[m] for m in targets},
               'internal_count': sum(d[2] == 'true' for d in declarations),
               'private_count': sum(d[3] == 'true' for d in declarations),
               'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
               'all_owned_safety': True, 'actual_loader_count': len(actual), 'exact_fresh_target_loaders': True,
               'real_source_headers_equal_actual_loaders': True, 'no_target_fallback': True,
               'locked_file_count': len(before), 'hashes_unchanged': True,
               'inherited_module_count': len(pairs), 'exact_type_exit': checked.returncode,
               'accepted_bundle_object_count': 7, 'single_flat_contract_identity': True,
               'old_dependencies_rebuilt': False, 'opposite_review_complete': False,
               'independent_candidate_and_assembled_gates_complete': False, 'milestone_requested': 'L2',
               'full_B_S2_other_indices_Casson_DET_Poincare': 'OPEN',
               'final_theorem_axioms': final[4]}
    save(report_dir / 'locked-verification.json', summary)
    print(json.dumps({'stage': 'FINISHED', 'evidence': str(report_dir), **summary}), flush=True)


if __name__ == '__main__':
    {'prepare': prepare, 'finish': finish}[sys.argv[1]]()
