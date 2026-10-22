#!/usr/bin/env python3
"""Bounded review: read recorded owned evidence; write only this review directory.

No Lean build, dependency-bank inventory/hash, Git, or source mutation.
"""
from pathlib import Path
import datetime
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
CD = Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex')
C1 = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex')
ROOT = CD / 'actual_original_prescribed_marked_assembly'
CORE = C1 / 'actual_prescribed_marked_core'
checks = []

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def check(label, value):
    assert value, label
    checks.append(label)

def first_object(config, module):
    rel = Path(*module.split('.')).with_suffix('.olean')
    return next(Path(p) / rel for p in config['LEAN_PATH'].split(':') if (Path(p) / rel).is_file())

def verify_scope(root, audit_name, total):
    final = json.loads((root / 'FINAL_VERIFICATION.json').read_text())
    config = json.loads((root / 'environment/environment.json').read_text())
    rows = final['modules']
    check(root.name + ': exact current source inventory',
          {p.stem for p in (root / 'source').glob('*.lean')} == {r['module'] for r in rows})
    receipts = {}
    for row in rows:
        name = row['module']
        for key in ('source', 'object', 'receipt'):
            check(name + ': current ' + key + ' hash', sha(row[key]) == row[key + '_sha256'])
        receipt = json.loads(Path(row['receipt']).read_text())
        receipts[name] = receipt
        check(name + ': accepted official command', receipt['exit_code'] == 0 and
              receipt['command'][0] == config['lean'] and '-DautoImplicit=false' in receipt['command'])
        check(name + ': source before/after/snapshot', row['source_sha256'] ==
              receipt['source_sha256'] == receipt['source_sha256_after'] ==
              receipt['source_snapshot_sha256'] == sha(receipt['source_snapshot']))
        check(name + ': object bound to successful receipt',
              row['object_sha256'] == receipt['olean_sha256'])
        check(name + ': log and environment snapshots',
              sha(receipt['log_path']) == receipt['log_sha256'] and
              sha(receipt['environment_snapshot']) == receipt['environment_sha256'] ==
              receipt['environment_sha256_after'] == sha(root / 'environment/environment.json'))
        check(name + ': wrapper matches receipt',
              sha(root / 'environment/build.py') == receipt['wrapper_sha256'])
        if 'wrapper_snapshot' in receipt:
            check(name + ': wrapper snapshot', sha(receipt['wrapper_snapshot']) == receipt['wrapper_sha256'])
        check(name + ': no watchdog failure', not receipt['watchdog_reason'] and not receipt['timed_out'])
        check(name + ': zero compiler warnings',
              not re.search(r'(^|\n).*warning:', Path(receipt['log_path']).read_text()))
        check(name + ': current first object resolution', sha(first_object(config, name)) == row['object_sha256'])
    audit = receipts[audit_name]
    check(root.name + ': gate ran after accepted source modules', all(
          r['finished_at'] < audit['started_at'] for n, r in receipts.items() if n != audit_name))
    log = Path(audit['log_path']).read_text()
    counts = {m: int(n) for m, n in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$', log, re.M)}
    recorded_total = int(re.search(r'^COUNT\t(\d+)', log, re.M)[1])
    check(root.name + ': recorded owned declaration count', sum(counts.values()) == recorded_total == total)
    expected = {r['module'] for r in rows} - ({audit_name} if root == ROOT else set())
    check(root.name + ': gate covers every declaration-bearing module', set(counts) == expected)
    check(root.name + ': recorded std3 safety pass', 'ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log)
    if root == ROOT:
        check('root: recorded four raw definitional-type comparisons',
              'FOUR_EXACT_FROZEN_MAIN_AND_EXPANDED_RAW_TYPES_PASS' in log)
        source = (root / 'source' / (audit_name + '.lean')).read_text()
        check('root: current audit adds no persistent declaration skipped by module-index scan',
              not re.search(r'^\s*(?:private\s+)?(?:def|theorem|axiom|opaque|abbrev|instance|structure|inductive)\b', source, re.M))
    return {'scope': str(root), 'modules': rows, 'module_counts': counts,
            'all_owned_declarations': total, 'audit_log': audit['log_path'],
            'audit_log_sha256': audit['log_sha256']}

scope_results = [verify_scope(ROOT, 'AuditOriginalPrescribedMarked', 35),
                 verify_scope(CORE, 'PrescribedMarkedCoreAudit', 21)]

for file in ('TARGET_FREEZE.json', 'LEVEL_TARGET_FREEZE.json'):
    frozen = json.loads((ROOT / file).read_text())
    check('root: unchanged ' + file, sha(frozen.get('file', frozen.get('source'))) == frozen['sha256'])
for frozen in json.loads((CORE / 'TARGET_FREEZE.json').read_text())['frozen_modules']:
    check('C1: unchanged frozen ' + frozen['module'], sha(frozen['source']) == frozen['sha256'])

def definition_rhs(path, name):
    text = Path(path).read_text().split('def ' + name + ' : Prop :=\n', 1)[1]
    return re.split(r'\n(?:def |end |/--)', text, maxsplit=1)[0].strip()

def raw_type(path, name, producer):
    text = Path(path).read_text().split('theorem ' + name + ' :\n', 1)[1]
    return re.split(r'\s+:=\s+' + re.escape(producer) + r'\b', text, maxsplit=1)[0].strip()

root_raw = ROOT / 'source/OriginalPrescribedMarkedConsumer.lean'
for name in ('compatiblePrescribedMarkedAssemblyTarget', 'nativeSignedPrescribedMarkedAssemblyTarget',
             'originalLevelCompatibleMarkedTarget', 'originalLevelNativeMarkedTarget'):
    filename = 'OriginalLevelMarkedTarget.lean' if name.startswith('originalLevel') else 'OriginalPrescribedMarkedTarget.lean'
    check('root: literal raw signature ' + name,
          definition_rhs(ROOT / 'source' / filename, name) == raw_type(root_raw, 'exact_' + name + '_raw', name + '_holds'))
old_target = CD / 'actual_original_signed_normalization_assembly/source/OriginalSignedGlobalTarget.lean'
for name, previous in (
    ('compatiblePrescribedMarkedAssemblyTarget', 'compatiblePrescribedSignedGlobalAssemblyTarget'),
    ('nativeSignedPrescribedMarkedAssemblyTarget', 'nativeSignedPrescribedSignedGlobalAssemblyTarget')):
    check('root: raw inputs unchanged from signed-global ' + name,
          definition_rhs(ROOT / 'source/OriginalPrescribedMarkedTarget.lean', name).split('∃ theta', 1)[0] ==
          definition_rhs(old_target, previous).split('∃ theta', 1)[0])
for name, raw, filename in (
    ('givenCompatibleMarkedCoreTarget', 'given_compatible_marked_core_expanded_raw_consumer', 'PrescribedMarkedCoreGivenTarget.lean'),
    ('givenNormalizedMarkedCoreTarget', 'given_normalized_marked_core_expanded_raw_consumer', 'PrescribedMarkedCoreTarget.lean'),
    ('prescribedMarkedCoreTarget', 'prescribed_marked_core_expanded_raw_consumer', 'PrescribedMarkedCoreTarget.lean')):
    check('C1: literal raw signature ' + name,
          definition_rhs(CORE / 'source' / filename, name) == raw_type(CORE / 'source/PrescribedMarkedCoreRawConsumer.lean', raw, name + '_holds'))

official = json.loads((CORE / 'environment/official435.json').read_text())
check('official435: current executable matches recorded official binary', sha(official['executable']) == official['sha256'])
root_config = json.loads((ROOT / 'environment/environment.json').read_text())
core_config = json.loads((CORE / 'environment/environment.json').read_text())
pins = [p for p in json.loads((CORE / 'DIRECT_SUPPLIER_PINS.json').read_text())
        if p['module'] in ('NormalizedCompatibleTarget', 'NormalizedCompatibleGiven')]
pins += [p for p in json.loads((CD / 'actual_original_signed_normalization_assembly/FINAL_VERIFICATION.json').read_text())['modules']
         if p['module'] in ('OriginalSignedGlobalTarget', 'OriginalSignedGlobalCore')]
for pin in pins:
    for key in ('source', 'object', 'receipt'):
        check(pin['module'] + ': named supplier ' + key + ' pin', sha(pin[key]) == pin[key + '_sha256'])
    check(pin['module'] + ': root first object is pinned supplier',
          sha(first_object(root_config, pin['module'])) == pin['object_sha256'])
for pin in scope_results[1]['modules']:
    check(pin['module'] + ': root first object is same C1 object',
          sha(first_object(root_config, pin['module'])) == pin['object_sha256'])

result = {'status': 'PASS', 'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'method': 'Read-only bounded recheck of recorded evidence and current owned bytes; no Lean rebuild.',
          'fresh_independent_reviewer': True,
          'author_or_specification_overlap': False,
          'supplied_commits': {'root': '313e8a4acd4ef3a3251ca3836b42f5ee90ff45d3',
                               'C1': '7ca772600d2dd4d3a3e8cc849bdd31b5a8379c90'},
          'git_tree_membership_rechecked': False,
          'checks': checks, 'scopes': scope_results, 'named_supplier_pins': pins,
          'official435': official,
          'no_lean_build': True, 'no_git': True, 'no_full_bank_hash': True,
          'unchanged_dependency_semantics_reaudited': False,
          'original_theorem_complete': False}
(HERE / 'RECORDED_EVIDENCE_RECHECK.json').write_text(json.dumps(result, indent=2) + '\n')
print('PASS:', len(checks), 'bounded checks; root ALL35 and C1 ALL21; seven raw signatures; no rebuild.')
