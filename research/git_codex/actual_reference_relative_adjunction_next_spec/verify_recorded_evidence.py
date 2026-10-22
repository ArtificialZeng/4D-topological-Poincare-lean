#!/usr/bin/env python3
"""Bounded read-only receipt recheck; writes only this packet's verification JSON.

This does not rebuild Lean, scan/hash the import bank, or turn the open target
into a proved result. Supplier Git IDs are task-provided pins, not Git queries.
"""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
SUP = Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_signed_reference_cap_transfer')
checks = []


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def check(name, condition):
    checks.append({'check': name, 'pass': bool(condition)})
    if not condition:
        raise RuntimeError(name)


env = json.loads((ROOT / 'environment/environment.json').read_text())
supenv = json.loads((SUP / 'environment/environment.json').read_text())
check('exact supplier import path after owned objects',
      env['LEAN_PATH'] == str(ROOT / 'objects') + ':' + supenv['LEAN_PATH'])
check('builder byte-identical to supplier',
      sha(ROOT / 'environment/build.py') == sha(SUP / 'environment/build.py'))
check('same official compiler path', env['lean'] == supenv['lean'])
version = subprocess.run([env['lean'], '--version'], text=True,
                         capture_output=True, check=True, timeout=15).stdout.strip()
check('Lean 4.35.0', 'version 4.35.0' in version)


def first_object(module):
    relative = Path(*module.split('.')).with_suffix('.olean')
    for part in env['LEAN_PATH'].split(':'):
        candidate = Path(part) / relative
        if candidate.is_file():
            return candidate
    raise RuntimeError('unresolved module: ' + module)


def receipt_record(path, latest=False, imported=False):
    d = json.loads(path.read_text())
    prefix = str(path)
    snapshot = Path(d['source_snapshot'])
    log = Path(d['log_path'])
    epath = Path(d['environment_snapshot'])
    wrapper = path.parent.parent / 'environment/build.py'
    check(prefix + ': snapshot hash', sha(snapshot) == d['source_snapshot_sha256'] == d['source_sha256'])
    check(prefix + ': source unchanged during run', d['source_sha256_after'] == d['source_sha256'])
    check(prefix + ': log hash', sha(log) == d['log_sha256'])
    check(prefix + ': environment snapshot', sha(epath) == d['environment_sha256'] == d['environment_sha256_after'])
    check(prefix + ': wrapper hash', sha(wrapper) == d['wrapper_sha256'])
    check(prefix + ': bounded flags', '-DautoImplicit=false' in d['command'] and '-DmaxHeartbeats=8000000' in d['command'])
    check(prefix + ': command compiler', d['command'][0] == env['lean'])
    record = {'receipt': str(path), 'receipt_sha256': sha(path),
              'module': d['module'], 'exit_code': d['exit_code'],
              'source_snapshot': str(snapshot), 'source_sha256': d['source_sha256'],
              'log': str(log), 'log_sha256': d['log_sha256'],
              'environment_sha256': d['environment_sha256'],
              'warnings': len(re.findall(r'warning:', log.read_text())),
              'accepted_current_build': latest}
    if latest:
        source = path.parent.parent / 'source' / (d['module'] + '.lean')
        obj = Path(d['olean_path'])
        check(prefix + ': success', d['exit_code'] == 0 and d['watchdog_reason'] is None)
        check(prefix + ': current source', sha(source) == d['source_sha256'])
        check(prefix + ': current object', sha(obj) == d['olean_sha256'])
        check(prefix + ': current environment', sha(Path(d['environment'])) == d['environment_sha256'])
        if imported:
            check(prefix + ': first object resolution', first_object(d['module']) == obj)
        record.update(source=str(source), object=str(obj), object_sha256=sha(obj))
    return record


accepted = {'ActualReferenceBaseAdjunction': '002',
            'OriginalReferenceAdjunctionTarget': '002',
            'OriginalReferenceBaseProducer': '001',
            'AuditReferenceBaseAdjunction': '001'}
attempts = []
for path in sorted((ROOT / 'build').glob('*.json')):
    module, number = path.stem.rsplit('-', 1)
    check('all local attempts belong to owned modules: ' + path.name, module in accepted)
    rec = receipt_record(path, number == accepted[module], True)
    if rec['accepted_current_build']:
        check('accepted build has zero warnings: ' + path.name, rec['warnings'] == 0)
    attempts.append(rec)
check('six preserved official attempts', len(attempts) == 6)
check('one retained failed attempt', sum(a['exit_code'] != 0 for a in attempts) == 1)
check('four accepted modules', sum(a['accepted_current_build'] for a in attempts) == 4)

supplier = []
for module in ['OriginalReferenceCapsTarget', 'OriginalReferenceRawTarget',
               'ReferenceWholeFace', 'ReferenceCapConsumer', 'ReferenceCaps', 'GateReferenceCaps']:
    supplier.append(receipt_record(SUP / 'build' / (module + '-001.json'), True, True))

freeze = json.loads((ROOT / 'TARGET_FREEZE.json').read_text())
check('target freeze unchanged', sha(freeze['source']) == freeze['sha256'])
producer = json.loads((ROOT / 'build/OriginalReferenceBaseProducer-001.json').read_text())
check('target frozen before producer build', freeze['frozen_at'] < producer['started_at'])
gate = (ROOT / 'build/AuditReferenceBaseAdjunction-001.log').read_text()
counts = dict((m, int(n)) for m, n in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$', gate, re.M))
check('all owned and current-module declarations', counts == {
    'ActualReferenceBaseAdjunction': 11, 'OriginalReferenceAdjunctionTarget': 19,
    'OriginalReferenceBaseProducer': 2, 'AuditReferenceBaseAdjunction': 1})
check('ALL33', '\nALL\t33\n' in gate)
check('raw type/std3/safety gate', 'ORIGINAL_BASE_RAW_TYPE_STD3_SAFETY_PASS' in gate)
check('next target honestly open', 'ORIGINAL_REFERENCE_FACE_UNION_TARGET_OPEN_NOT_PROVED' in gate)
check('exact audit rows', len(re.findall(r'^AUDIT\t', gate, re.M)) == 33)
check('no forbidden admitted axioms in accepted gate', 'sorryAx' not in gate and 'warning:' not in gate)
check('supplier audit COUNT386', '\nCOUNT\t386\n' in (SUP / 'build/GateReferenceCaps-001.log').read_text())

result = {'schema': 'actual-reference-relative-adjunction/verification/v1',
          'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'status': 'PASS_BOUNDED_BASE_PRODUCER_AND_FROZEN_OPEN_NEXT_TARGET',
          'compiler_version': version, 'checks_count': len(checks), 'checks': checks,
          'owned_build_attempts': attempts, 'direct_supplier_receipts': supplier,
          'supplier_proof_pin_task_provided': '96d2cc560de1caa49975b85a525e8f620625b098',
          'supplier_report_pin_task_provided': '6d5a9fc5d',
          'gate_module_counts': counts, 'gate_all': 33,
          'current_status': {
              'Poincare4D.ActualReferenceRelativeAdjunction.originalBaseAdjunctionTarget': 'PROVED_STD3',
              'Poincare4D.ActualReferenceRelativeAdjunction.originalReferenceFaceUnionTarget': 'FROZEN_COMPILED_OPEN_NOT_PROVED',
              'fixed_reference_relative_adjunction': 'OPEN', 'N5': 'EXTERNAL_CONDITION',
              'remote_protection': 'SEPARATE_OPEN', 'original_theorem_complete': False},
          'freeze': {'path': str(ROOT / 'TARGET_FREEZE.json'), 'sha256': sha(ROOT / 'TARGET_FREEZE.json'),
                     'note': 'Historical PROOF_PENDING entry preserved; current status above reflects later producer.'},
          'limits': ['No rebuild during evidence recheck', 'No full import-bank hash or review',
                     'No supplier proof replay or broad semantic re-review',
                     'Receipt checks are local byte bindings, not independent theorem authorship review',
                     'Git supplier pins are task-provided; no Git was used by this verification script']}
(ROOT / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'checks': len(checks), 'all': 33,
                  'accepted_builds': 4, 'preserved_attempts': 6, 'next_target': 'OPEN_NOT_PROVED'}))
