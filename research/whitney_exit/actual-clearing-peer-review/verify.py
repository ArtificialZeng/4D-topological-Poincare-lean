#!/usr/bin/env python3
"""Independent scoped actual-exit/position/clearing/weak-move gate."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess, time

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOT = WORK.parents[1]
EV = HERE / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(parents=True, exist_ok=True)
if OBJ.exists(): shutil.rmtree(OBJ)
OBJ.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
EXPECTED = {
    'ActualBandExit': '229739a196f656d92bb1b81b83a802a065ae82c86f01e248274cde3762aa1686',
    'HalfDiskActualPosition': 'cc70133e441284b80dbf25dac985ec3842b0d1a8739ac984be3ecd92d3362dd9',
    'SingleDiskClearing': '98d3200d0fca40237fc10c3b6b7ed0dd63557dfc8bfec4e0c214316f4d0163b2',
    'HalfDiskActualClearing': '1d1189bb57f0b87c4c8306d145e3a4c607a95f124b95f1bf3a3b41f21dc8de9e',
    'HalfDiskWeakWhitneyMove': '32bcd6b0c0f90eb11b783e2f87bdeb1d9e235753499b5f81b2dce4442422d3ed',
}
PUBLIC = {
    'ActualBandExit': 'Poincare4D.WhitneyExit.exists_actual_band_exit',
    'HalfDiskActualPosition': 'Poincare4D.WhitneyExit.exists_halfDisk_actual_position',
    'SingleDiskClearing': 'Poincare4D.WhitneyExit.SingleDiskClearing.exists_single_disk_clearing',
    'HalfDiskActualClearing': 'Poincare4D.WhitneyExit.exists_halfDisk_actual_clearing',
    'HalfDiskWeakWhitneyMove': 'Poincare4D.WhitneyExit.exists_halfDisk_weak_whitney_move',
}
READY = WORK / 'actual-clearing-bundle-freeze-input.json'
freeze_records = [WORK / (m + '-source-freeze.json') for m in
                  ['HalfDiskActualPosition', 'SingleDiskClearing', 'HalfDiskWeakWhitneyMove']]
author_records = [WORK / p / 'verification.json' for p in
                  ['half-disk-actual-position-evidence', 'single-disk-evidence',
                   'half-disk-weak-move-evidence']]
for record in author_records:
    assert json.loads(record.read_text())['pass']
for freeze in freeze_records:
    for p, h in json.loads(freeze.read_text())['sources'].items(): assert sha(ROOT / p) == h
if READY.is_file():
    ready = json.loads(READY.read_text())
    assert ready['final_author_freezes_confirmed']
else:
    ready = None
sources = [WORK / (module + '.lean') for module in EXPECTED]
inventories = {}
for module, source in zip(EXPECTED, sources):
    assert sha(source) == EXPECTED[module]
    if ready is not None:
        assert ready['sources'][str(source.relative_to(ROOT))] == EXPECTED[module]
    body = re.sub(r'/\-.*?\-/', '', source.read_text(), flags=re.S)
    inventory = re.findall(r'^(?:theorem|lemma|def|abbrev|instance|structure)\s+(\w+)', body, re.M)
    assert inventory == [PUBLIC[module].split('.')[-1]], (module, inventory)
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    inventories[module] = inventory

BASE = WORK / 'environment.json'
prerequisites = [
    WORK / 'parameter-tangent-peer-review/evidence',
    WORK / 'local-boundary-lift-evidence',
    WORK / 'euclidean-start-evidence',
    ROOT / 'research/whitney_filling_position/whole-interior-peer-review/evidence',
    ROOT / 'research/whitney_boundary_consumer/peer_review/evidence_clearing_transfer',
]
for directory in prerequisites:
    record = json.loads((directory / 'verification.json').read_text())
    assert record['pass']
    for p, h in record.get('sources', {}).items(): assert sha(ROOT / p) == h
paths = [str(OBJ)] + [str(p / 'objects') for p in prerequisites]
for p in json.loads(BASE.read_text())['LEAN_PATH'].split(os.pathsep):
    directory = Path(p)
    if directory.resolve() == WORK: continue
    if any((directory / (module + '.olean')).exists() for module in EXPECTED): continue
    paths.append(p)
paths = list(dict.fromkeys(paths))
assert all(not (Path(p) / (module + '.olean')).exists()
           for p in paths[1:] for module in EXPECTED)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = os.pathsep.join(paths)

source_dirs = {
    'UpperArcExitParameter': 'research/whitney_exit',
    'BandExitTangent': 'research/whitney_exit',
    'LocalBoundaryLift': 'research/whitney_exit',
    'EuclideanDiskStartData': 'research/whitney_exit',
    'HalfDiskWholeInteriorFilling': 'research/whitney_filling_position',
    'FamilyPreClearingCapture': 'research/whitney_filling_position',
    'HalfDiskClearingInputs': 'research/whitney_boundary_consumer',
    'ClearedBoundaryTransfer': 'research/whitney_boundary_consumer',
    'ActualHalfDiskBoundaryData': 'research/whitney_boundary_consumer',
    'FiniteFamilyDiskClearing': 'research/core_reembedding',
    'FiniteActualDiskClearing': 'research/core_reembedding',
    'ActualFamilyEndpointClearing': 'research/core_reembedding',
    'ActualEndpointClearing': 'research/core_reembedding',
    'RelativeSmoothGerm': 'research/whitney_boundary_realization',
}
resolved = {}
tracked = sources + freeze_records + author_records + [BASE, Path(__file__).resolve()]
if ready is not None: tracked.append(READY)
for module, directory in source_dirs.items():
    source = ROOT / directory / (module + '.lean')
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    assert source.is_file()
    if module == 'RelativeSmoothGerm': assert obj == source.with_suffix('.olean')
    resolved[module] = str(obj.relative_to(ROOT))
    tracked += [source, obj]
tracked += [p / 'verification.json' for p in prerequisites]
audit = EV / 'AxiomAudit.lean'
queries = list(PUBLIC.values())
audit.write_text(''.join('import ' + m + '\n' for m in EXPECTED) +
                 ''.join('#print axioms ' + q + '\n' for q in queries))
effective = EV / 'environment.json'
effective.write_text(json.dumps({
    'LEAN_PATH': env['LEAN_PATH'], 'prerequisite_objects': resolved,
    'reviewed_module_author_fallbacks': [],
    'scope': 'Fresh own five reviewed modules only. Earlier independently reviewed parameter/tangent and whole-interior modules are cached; LocalBoundaryLift is reviewer-authored dependency, not self-reviewed here. All author object fallbacks for the five reviewed modules are excluded.'
}, indent=2) + '\n')
tracked += [audit, effective]
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes()
(EV / 'source-hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
runs = []
for stage, source in [(m, WORK / (m + '.lean')) for m in EXPECTED] + [('all-public-axioms', audit)]:
    command = [str(lean), '--root=' + str(source.parent), str(source)]
    if source != audit: command += ['-o', str(OBJ / (source.stem + '.olean'))]
    start = time.monotonic()
    result = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env,
                            capture_output=True, text=True)
    log = result.stdout + result.stderr
    (EV / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                 'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:'),
                 'seconds': round(time.monotonic() - start, 3)})
    print(stage, result.returncode, len(log.encode()), flush=True)
    if result.returncode:
        print(log, flush=True)
        break
log = (EV / 'all-public-axioms.log').read_text() if len(runs) == 6 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
(EV / 'source-hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
passed = len(runs) == 6 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and all(r['diagnostic_bytes'] == 0 for r in runs[:5]) and reported == queries \
    and before == after and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {
    'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_count': 5, 'sources': {str(s.relative_to(ROOT)): sha(s) for s in sources},
    'public_inventory': inventories, 'all_public_queries': queries, 'query_count': len(queries),
    'axioms': axioms, 'scope_hash_count': len(tracked), 'hashes_unchanged': before == after,
    'prerequisite_objects': resolved, 'reviewed_module_author_fallbacks': [],
    'forbidden_token_count': 0, 'runs': runs,
    'scope': 'Independent complete reviewed5 source rebuild and all5 public axiom queries under official4.35. Explicit immediate/critical source-object/config hashes; cached previously checked geometry and normal package/reference objects, no full transitive import-closure rebuild.',
    'own_authored_dependencies_not_independently_reviewed': ['LocalBoundaryLift'],
    'freeze_basis': 'Fixed five source SHA values; Position/Single/Weak final manifests and author passes checked. Parent author explicitly confirmed ActualBandExit and HalfDiskActualClearing final after direct official PASS; optional aggregate freeze cross-checked if present before this run.',
    'full_original_theorem_proved': False,
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip(),
}
(EV / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, 'sources', len(sources), 'queries', len(queries), 'hashes', len(tracked), flush=True)
raise SystemExit(0 if passed else 1)
