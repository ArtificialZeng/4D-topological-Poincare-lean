#!/usr/bin/env python3
"""Discover accepted roots and run bounded, resumable constant-closure batches."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re

from capped_lean import run
from check_unified import Resolver

ROOT = Path(__file__).resolve().parent
LEAD = Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude')
DESK = Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex')
DATA = ROOT / 'build/sweep'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def declarations(source, suffix='_holds'):
    text = source.read_text()
    namespaces = re.findall(r'^namespace\s+(\S+)', text, re.MULTILINE)
    if len(namespaces) > 1:
        raise RuntimeError('Inspect namespace nesting in ' + str(source))
    prefix = namespaces[0] + '.' if namespaces else ''
    names = re.findall(r'^(?:private\s+)?(?:theorem|def|abbrev)\s+([\w.]+)', text, re.MULTILINE)
    return [name if name.startswith('Poincare4D.') else prefix + name
            for name in names if not suffix or name.endswith(suffix)]


def discover():
    DATA.mkdir(parents=True, exist_ok=True)
    records = {}
    evidence = {}

    def add(root, environment, modules, reason, source):
        if not environment.is_file():
            raise RuntimeError('Missing accepted environment ' + str(environment))
        key = (root, str(environment))
        row = records.setdefault(key, {'root': root, 'environment': str(environment),
                                      'modules': [], 'reasons': [], 'evidence': []})
        row['modules'] = sorted(set(row['modules']) | set(modules))
        if reason not in row['reasons']:
            row['reasons'].append(reason)
        row['evidence'].append(str(source))
        evidence[str(source)] = sha(source)

    for gate in sorted((LEAD / 'lead_accept').iterdir()):
        for log in sorted(gate.glob('build/*.log')):
            names = re.findall(r'^ACCEPT\s+([^\s:]+)', log.read_text(), re.MULTILINE)
            if not names:
                continue
            sources = list(gate.glob('source/*.lean'))
            if not sources:
                raise RuntimeError('Missing gate source ' + str(gate))
            for source in sources:
                evidence[str(source)] = sha(source)
            for name in names:
                add(name, gate / 'environment/environment.json', [p.stem for p in sources],
                    'lead ACCEPT log', log)
    sources = sorted(LEAD.glob('ideal_*/source/*.lean'))
    sources += sorted((LEAD / 'top_chain_terminal/source').glob('*.lean'))
    for source in sources:
        if not re.search(r'^(?:theorem|def|abbrev)\s+[\w.]*_holds\b', source.read_text(), re.MULTILINE):
            continue
        for name in declarations(source):
            add(name, source.parent.parent / 'environment/environment.json', [source.stem],
                'lead proved declaration', source)
    scopes = [DESK / 'actual_original_accumulated_sphere_qt_matched_window',
              DESK / 'actual_original_accumulated_cap_finger_step',
              DESK / 'actual_original_cap_finger_initial_state']
    wanted = {'originalAccumulatedSphereQtMatchedWindowTarget_holds',
              'originalAccumulatedCapFingerStepTarget_holds',
              'originalAccumulatedCapFingerIterationTarget_holds',
              'initialEmptyTarget_holds', 'initialLensTarget_holds',
              'initialExitTarget_holds', 'initialStateAssemblyTarget_holds'}
    found = set()
    for scope in scopes:
        for source in sorted(scope.glob('source/*.lean')):
            if not re.search(r'^theorem\s+\S+_holds\b', source.read_text(), re.MULTILINE):
                continue
            for name in declarations(source):
                if name.split('.')[-1] in wanted:
                    add(name, scope / 'environment/environment.json', [source.stem],
                        'original disk lane', source)
                    found.add(name.split('.')[-1])
    if found != wanted:
        raise RuntimeError('Missing disk roots ' + str(wanted - found))
    source = ROOT.parent / 'lead_block_spine/source/BlockSpineInstances.lean'
    add('Poincare4D.BlockSpineInstances.blockSpine', source.parent.parent / 'environment/environment.json',
        ['BlockSpineInstances'], 'explicit blockSpine root', source)
    inventory = {'records': list(records.values()), 'evidence_sha256': evidence,
                 'unique_roots': len({r['root'] for r in records.values()})}
    (DATA / 'inventory.json').write_text(json.dumps(inventory, indent=2) + '\n')
    print('DISCOVERY', inventory['unique_roots'], 'unique roots,', len(records), 'accepted root/environment pairs', flush=True)
    return inventory


def run_batch(environment, records, phase, batch_id, size=8):
    directory = DATA / phase
    directory.mkdir(parents=True, exist_ok=True)
    result_file = directory / (batch_id + '.json')
    environment = Path(environment)
    if result_file.exists():
        saved = json.loads(result_file.read_text())
        if (saved['environment_sha256'] == sha(environment)
                and saved['walk_sha256'] == sha(ROOT / 'walk.lean')
                and [r['root'] for r in saved['records']] == [r['root'] for r in records]):
            return saved
        raise RuntimeError('Changed existing sweep batch, choose a new phase ' + str(result_file))
    modules = sorted({m for row in records for m in row['modules']})
    text = ''.join('import ' + m + '\n' for m in modules)
    text += (ROOT / 'walk.lean').read_text()
    names = ', '.join('`' + row['root'] for row in records)
    text += '\nrun_cmd ClosureSweep.checkRoots #[' + names + ']\n'
    source = directory / (batch_id + '.lean')
    source.write_text(text)
    receipt = run(environment, 'sweep-' + phase + '-' + batch_id, [str(source.resolve())])
    output = Path(receipt['log']).read_text()
    reports = [json.loads(line) for line in output.splitlines() if line.startswith('{')]
    by_name = {r['root']: r for r in reports if 'root' in r}
    if receipt['watchdog_kill'] or (not by_name and len(records) > 1):
        if len(records) == 1:
            raise RuntimeError('Single root exceeds watchdog ' + records[0]['root'])
        middle = len(records) // 2
        children = [run_batch(environment, records[:middle], phase, batch_id + 'a'),
                    run_batch(environment, records[middle:], phase, batch_id + 'b')]
        by_name = {r['root']: r['result'] for child in children for r in child['records']}
    combined = []
    for row in records:
        result = by_name.get(row['root'], {'root': row['root'], 'status': 'IMPORT_ERROR',
                                          'constants_visited': None, 'unknown': [],
                                          'collectAxioms': {}, 'error_log': receipt['log']})
        combined.append({**row, 'result': result})
    saved = {'environment': str(environment), 'environment_sha256': sha(environment),
             'walk_sha256': sha(ROOT / 'walk.lean'), 'receipt': receipt, 'records': combined}
    result_file.write_text(json.dumps(saved, indent=2) + '\n')
    print('BATCH', phase, batch_id, [(r['root'].split('.')[-1], r['result']['status'])
                                    for r in combined], flush=True)
    return saved


def jobs_for(records, phase, batch_size):
    grouped = {}
    for record in records:
        grouped.setdefault(record['environment'], []).append(record)
    jobs = []
    for environment, rows in sorted(grouped.items()):
        rows = sorted(rows, key=lambda r: r['root'])
        label = hashlib.sha256(environment.encode()).hexdigest()[:10]
        for i in range(0, len(rows), batch_size):
            jobs.append((environment, rows[i:i + batch_size], phase, label + '-' + str(i // batch_size)))
    return jobs


def run_jobs(jobs, concurrency):
    with ThreadPoolExecutor(max_workers=concurrency) as executor:
        return list(executor.map(lambda job: run_batch(*job), jobs))


def repaired_records(own):
    config_file = ROOT / 'environment/repaired.json'
    resolver = Resolver(json.loads(config_file.read_text()))
    unique = {}
    unavailable = []
    for batch in own:
        for row in batch['records']:
            result = row['result']
            owner = result.get('owner_module')
            if not owner:
                continue
            object_file = resolver.resolve(owner)
            if object_file is None or not object_file.is_file():
                unavailable.append({'root': row['root'], 'module': owner,
                                    'reason': 'module object absent under repaired.json'})
                continue
            unique[row['root']] = {'root': row['root'], 'environment': str(config_file),
                                   'modules': [owner], 'reasons': ['also available in repaired.json'],
                                   'evidence': row['evidence']}
    (DATA / 'unavailable-in-repaired.json').write_text(json.dumps(unavailable, indent=2) + '\n')
    return list(unique.values())


def repair_families(own):
    """Select the matching, already verified dependency objects in each failing family."""
    horn_names = {'PunctureSmoothing.Microbundle.HornSpatial.' + name for name in [
        'retargetRepresentativeBase', 'closedRestrictionPoint',
        'exists_closed_restriction_values', 'closedRestrictionPoint_section']}
    spine_names = {'Poincare4D.BlockSpineConstruction.' + name for name in [
        'corner_eq', 'local_not_negative', 'positive_eq_model', 'positiveModel',
        'negative_outside', 'positive_local_iff', 'outside_rim_mem_positive']}
    built = ROOT / 'objects/integrity/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.olean'
    positive = ROOT.parent / 'lead_block_spine/objects/PositiveGeometry.olean'
    prior = json.loads((ROOT / 'environment/rebuilt_modules.json').read_text())[0]
    if sha(built) != prior['olean_sha256']:
        raise RuntimeError('Previously accepted rebuilt object changed')
    all_families = {}
    failures = {}
    for batch in own:
        for row in batch['records']:
            all_families.setdefault(row['environment'], []).append(row)
            if row['result']['status'] == 'PASS':
                continue
            unknown = {u['name'] for u in row['result']['unknown']}
            if not unknown or not unknown <= horn_names | spine_names:
                raise RuntimeError('Additional repair diagnosis required for ' + row['root'])
            failures.setdefault(row['environment'], set()).update(unknown)
    patches = []
    for environment, unknown in failures.items():
        config = json.loads(Path(environment).read_text())
        relative = Path('Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.olean')
        resolver = Resolver(config)
        label = hashlib.sha256(environment.encode()).hexdigest()[:10]
        directory = ROOT / 'environment/sweep_repairs' / label
        overlay = directory / 'overlay'
        overlay.mkdir(parents=True, exist_ok=True)
        selected = []

        def link(target, source):
            if not target.is_symlink():
                if target.exists():
                    raise RuntimeError('Unexpected existing overlay file ' + str(target))
                target.symlink_to(source)
            elif target.resolve() != source.resolve():
                raise RuntimeError('Changed overlay target ' + str(target))

        if unknown & spine_names:
            previous = resolver.resolve('PositiveGeometry')
            link(overlay / 'PositiveGeometry.olean', positive.resolve())
            selected.append({'module': 'PositiveGeometry', 'original_object': str(previous),
                             'original_sha256': sha(previous), 'selected_object': str(positive.resolve()),
                             'selected_sha256': sha(positive), 'new_rebuild': False})
        if unknown & horn_names:
            previous = resolver.resolve('Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension')
            base = Path(resolver.packages['Poincare4D'])

            def populate(path):
                destination = overlay / path
                destination.mkdir(parents=True, exist_ok=True)
                for original in (base / path).iterdir():
                    child = path / original.name
                    target = destination / original.name
                    if child in relative.parents:
                        populate(child)
                        continue
                    if child.parent == relative.parent and original.name.startswith('HornRepresentativeExtension.'):
                        if child != relative:
                            continue
                        source = built
                    else:
                        source = original.resolve()
                    link(target, source)

            populate(Path('Poincare4D'))
            selected.append({'module': 'Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension',
                             'original_object': str(previous), 'original_sha256': sha(previous),
                             'selected_object': str(built), 'selected_sha256': sha(built),
                             'new_rebuild': False, 'reused_prior_build': prior})
        repaired_config = {**config, 'LEAN_PATH': str(overlay) + ':' + config['LEAN_PATH'],
                           'repaired_from': environment, 'scope': str(ROOT),
                           'max_seconds': 240, 'max_rss_gb': 8,
                           'dependency_selections': selected}
        file = directory / 'environment.json'
        file.write_text(json.dumps(repaired_config, indent=2) + '\n')
        patches.append({'original_environment': environment, 'repaired_environment': str(file),
                        'selections': selected,
                        'records': [{**row, 'environment': str(file), 'result': None}
                                    for row in all_families[environment]]})
    (DATA / 'family-repairs.json').write_text(json.dumps(patches, indent=2) + '\n')
    return patches


def write_report():
    inventory = json.loads((DATA / 'inventory.json').read_text())
    own = json.loads((DATA / 'own-results.json').read_text())
    extra = json.loads((DATA / 'repaired-results.json').read_text())
    repaired = json.loads((DATA / 'family-repaired-results.json').read_text())
    phases = [('accepted', own), ('repaired.json', extra), ('family repair', repaired)]
    rows = [(phase, batch, row) for phase, batches in phases
            for batch in batches for row in batch['records']]
    environments = sorted({batch['environment'] for _, batch, _ in rows})
    ids = {env: f'E{index + 1:02d}' for index, env in enumerate(environments)}
    failures = [row for batch in own for row in batch['records'] if row['result']['status'] != 'PASS']
    failing_roots = sorted({row['root'] for row in failures})
    remaining = [row['root'] for batch in repaired + extra for row in batch['records']
                 if row['result']['status'] != 'PASS']
    summary = {'unique_roots': inventory['unique_roots'],
               'accepted_environment_checks': sum(len(b['records']) for b in own),
               'repaired_json_checks': sum(len(b['records']) for b in extra),
               'family_repair_checks': sum(len(b['records']) for b in repaired),
               'original_failing_roots': failing_roots, 'remaining_failing_roots': remaining,
               'new_rebuilt_modules': [], 'new_rebuild_count': 0,
               'prior_rebuilt_modules_reused': [
                   'Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension'],
               'existing_objects_reselected': ['PositiveGeometry'],
               'status': 'DONE' if not remaining else 'PARTIAL'}
    gate_tests = {}
    for kind in ['original', 'repaired']:
        file = ROOT / 'dev/probe/runs' / ('sweep-gate-' + kind + '-001.json')
        if file.exists():
            gate_tests[kind] = json.loads(file.read_text())
    summary['gate_snippet_tests'] = {kind: row['exit_code'] for kind, row in gate_tests.items()}
    (DATA / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    text = ['# Accepted theorem integrity sweep', '',
            f"Checked **{summary['unique_roots']} unique roots** in **{summary['accepted_environment_checks']} accepted root/environment pairs**. "
            f"The additional repaired.json sweep checks {summary['repaired_json_checks']} importable roots. "
            f"The affected family environments have {summary['family_repair_checks']} repeated checks.", '',
            f"Original failing roots number **{len(failing_roots)}**. Remaining failing roots number **{len(remaining)}**. "
            'New rebuild count is **0**. The repairs reuse the one HornSpatial module rebuilt in follow-up 1 and select the existing matching PositiveGeometry object.', '',
            '## Original failures and repairs', '']
    text += ['- `' + name + '`' for name in failing_roots]
    text += ['', 'The blockSpine and blockSpineOne failures occur in the lead AcceptBlockSpine gate environment. '
             'That environment resolves PositiveGeometry to the unrelated actual_positive_boundary_twist object. '
             'The author environment resolves the matching lead_block_spine object and passes. '
             'The local gate repair selects that matching object first. Its committed source is '
             '`ea1c9dae8e09f32f4b1b6b41c62c4319d97f02ea:research/git_codex/lead_block_spine/source/PositiveGeometry.lean`, '
             'source SHA256 `dbcd388c1b5ae3b580e382938e798f0cae6e05771a5a9360996d00a4d5e2aaca`. '
             'The seven missing names and dependency paths are preserved in the structured original results. '
             'No module rebuild is required for this path correction.', '',
             'The terminal failure reaches the four HornSpatial public wrappers. Its family repair reuses '
             '`HornRepresentativeExtension`, built from '
             '`8a0c2ee64facc063d3d15d3759df5cfedf9bfdbe:stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean`, '
             'source SHA256 `80025716e55a33a3366cd7c7018562efff66a757d8a5d58b057504cff68e5900`. '
             'This module is already rebuilt and committed in this scope. No additional rebuild is required.', '',
             'Full object selections, hashes, repaired family paths, and source provenance are in '
             '`build/sweep/family-repairs.json` and `build/sweep/positive-geometry-provenance.json`. '
             'The four repeated family checks include blockSpineZero, which passed before and after the gate repair.', '',
             '## Method and coverage', '',
             'The inventory reads every line beginning ACCEPT in lead_accept/*/build/*.log, '
             'every declared *_holds in ideal_*/source and top_chain_terminal/source, '
             'the seven specified original-disk roots, and the explicit author-environment blockSpine root. '
             'Duplicate roots retain each required accepted environment. Four additional CorrectedPresentation roots '
             'appeared in a gate during the run and were included by the second discovery pass. '
             'The inventory and evidence file hashes are in `build/sweep/inventory.json`.', '',
             'walk.lean follows constant references from types and all theorem, definition, and opaque values, '
             'including generated auxiliaries. Each visited name must exist. collectAxioms is recorded separately. '
             'PASS requires no unknown constant and an axiom result contained in propext, Classical.choice, Quot.sound. '
             'The pinned collectAxioms implementation can skip unknown names, so its result cannot replace the walk.', '',
             'The reusable run_cmd snippet is `closure_walk_gate.lean.txt`. The runner is `sweep.py`. '
             'All invocations use capped_lean.py with 240 seconds and 8 GiB RSS. '
             'The batches below complete within those caps.', '',
             'The snippet was exercised on the original terminal environment and rejected its first missing '
             'HornSpatial name with exit 1. It passes on repaired.json with exit 0 and visits 91,925 constants. '
             'Receipts are `dev/probe/runs/sweep-gate-original-001.json` and '
             '`dev/probe/runs/sweep-gate-repaired-001.json`.', '',
             '## One row per root', '',
             'Each cell lists checks in the same order. Environment IDs are expanded below. '
             'std3 denotes the exact array propext, Classical.choice, Quot.sound. '
             'A dash in unknown names means an empty set.', '',
             '| Root | Environment and phase | Constants visited | Unknown names | collectAxioms | Result |',
             '|---|---|---|---|---|---|']
    for root in sorted({row['root'] for _, _, row in rows}):
        checks = [(phase, batch, row['result']) for phase, batch, row in rows if row['root'] == root]
        envs, counts, unknowns, axioms, statuses = [], [], [], [], []
        for phase, batch, result in checks:
            envs.append(ids[batch['environment']] + ' ' + phase)
            counts.append(str(result['constants_visited']))
            unknowns.append(', '.join('`' + u['name'] + '`' for u in result['unknown']) or '—')
            names = result['collectAxioms'].get('names')
            axioms.append('std3' if names == ['propext', 'Classical.choice', 'Quot.sound'] else str(result['collectAxioms']))
            statuses.append(result['status'])
        cells = ['`' + root + '`'] + ['<br>'.join(values) for values in [envs, counts, unknowns, axioms, statuses]]
        text.append('| ' + ' | '.join(cells) + ' |')
    text += ['', '## Environment paths', '', '| ID | Configuration |', '|---|---|']
    text += ['| ' + ids[env] + ' | `' + env + '` |' for env in environments]
    unavailable = json.loads((DATA / 'unavailable-in-repaired.json').read_text())
    text += ['', '## Roots unavailable in the existing repaired.json', '',
             'Their owning objects are absent under that configuration. Each has been checked in its accepted environment. '
             'The exact resolver evidence is in `build/sweep/unavailable-in-repaired.json`.', '']
    text += ['- `' + name + '`' for name in sorted({r['root'] for r in unavailable})]
    text += ['', '## Reproduction', '', 'Run from this task scope.', '', '```sh',
             'PYTHONDONTWRITEBYTECODE=1 python3 sweep.py --phase all --jobs 2', '```', '',
             'Generated sources, JSON reports and per-invocation watchdog receipts are retained under '
             '`build/sweep/` and `dev/probe/runs/sweep-*`. Existing numbered results are reused only when '
             'the environment and walk hashes match. The runner regenerates both repaired family overlays.', '']
    (ROOT / 'SWEEP.md').write_text('\n'.join(text))
    print('SUMMARY', json.dumps(summary), flush=True)
    return 1 if remaining else 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--discover', action='store_true')
    parser.add_argument('--phase', choices=['own', 'repaired', 'all'], default='all')
    parser.add_argument('--batch-size', type=int, default=8)
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    inventory = discover()
    if args.discover:
        return
    own_jobs = jobs_for(inventory['records'], 'own', args.batch_size)
    own = run_jobs(own_jobs, args.jobs)
    (DATA / 'own-results.json').write_text(json.dumps(own, indent=2) + '\n')
    if args.phase == 'own':
        return
    if args.phase == 'all':
        patches = repair_families(own)
        repairs = run_jobs(jobs_for([row for patch in patches for row in patch['records']],
                                    'family-repaired', args.batch_size), args.jobs)
        (DATA / 'family-repaired-results.json').write_text(json.dumps(repairs, indent=2) + '\n')
    extra = repaired_records(own)
    repaired = run_jobs(jobs_for(extra, 'repaired', args.batch_size), args.jobs)
    (DATA / 'repaired-results.json').write_text(json.dumps(repaired, indent=2) + '\n')
    if args.phase == 'all':
        return write_report()


if __name__ == '__main__':
    raise SystemExit(main())
