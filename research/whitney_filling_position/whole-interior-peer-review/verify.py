#!/usr/bin/env python3
"""Independent fresh three-source mixed-family/unit-interior terminal check."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOT = WORK.parents[1]
EVIDENCE = HERE / 'evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(parents=True, exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
EXPECTED = {
    'FamilyBoundaryCapture': '986c50370e0cee2a39753db516be59d53c0ff4ef164c16680e3edf91b45b1abd',
    'HalfDiskInteriorPositionTransport': 'e9dfc1137c9f5349fb94a0792258b72e8a59ca0fb7251be9c11c0348553fbdf8',
    'HalfDiskWholeInteriorFilling': '9219a62eb7e5a857cc7eed4ec1e262585ed5fa8ae86eafaa5a50e3d339cfea5d',
}
PUBLIC = {
    'FamilyBoundaryCapture': ['exists_boundary_disjoint_capture', 'exists_family_boundary_capture'],
    'HalfDiskInteriorPositionTransport': ['parameterized_interior_position'],
    'HalfDiskWholeInteriorFilling': ['exists_halfDisk_whole_interior_filling'],
}
queries = []
sources = [WORK / (m + '.lean') for m in EXPECTED]
for module, source in zip(EXPECTED, sources):
    assert sha(source) == EXPECTED[module]
    body = re.sub(r'/\-.*?\-/', '', source.read_text(), flags=re.S)
    assert re.findall(r'^theorem\s+(\w+)', body, re.M) == PUBLIC[module]
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    prefix = 'Poincare4D.WhitneyFillingPosition.'
    if module == 'HalfDiskInteriorPositionTransport': prefix += module + '.'
    queries += [prefix + name for name in PUBLIC[module]]
BASE_ENV = WORK / 'whole-interior-terminal-environment.json'
base = json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
PARAM = ROOT / 'research/whitney_boundary_consumer/parameter-peer-review/composition/evidence'
OLD = ROOT / 'research/whitney_boundary_consumer/peer_review/evidence'
prerequisite_reviews = [WORK / 'family-capture-peer-review/evidence',
    WORK / 'preclearing_peer_review/evidence', WORK / 'self-filling-peer-review/evidence',
    ROOT / 'research/compact_captured_ordinary_position_peer_review/evidence', PARAM, OLD]
for directory in prerequisite_reviews:
    record = json.loads((directory / 'verification.json').read_text()); assert record['pass']
    for p, h in record.get('sources', {}).items(): assert sha(ROOT / p) == h
paths = [str(OBJECTS)] + [str(p / 'objects') for p in prerequisite_reviews]
for p in base:
    directory = Path(p)
    if directory.resolve() in [WORK, ROOT / 'research/whitney_boundary_consumer']:
        continue
    if any((directory / (module + '.olean')).exists() for module in EXPECTED):
        continue
    paths.append(p)
paths = list(dict.fromkeys(paths))
assert all(not (Path(p) / (module + '.olean')).exists()
           for p in paths[1:] for module in EXPECTED)
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join(paths)
tracked = sources + [BASE_ENV, Path(__file__).resolve(),
    WORK / 'whole-interior-bundle-source-freeze.json']
tracked += [p / 'verification.json' for p in prerequisite_reviews]
resolved = {}
deps = ['HalfDiskSelfFilling', 'FamilyPreClearingCapture', 'PreClearingBoundaryCapture',
        'HalfDiskSourceGeometry', 'CompactCapturedOrdinaryPosition', 'StableInteriorCapture',
        'CompactWhitneySelfPosition', 'CompactSimultaneousPosition', 'CompactOrdinaryPosition',
        'HalfDiskClearingInputs', 'HalfDiskCollarDomain', 'RelativeSmoothGerm']
for module in deps:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    resolved[module] = str(obj.relative_to(ROOT))
    if module == 'RelativeSmoothGerm':
        assert obj == ROOT / 'research/whitney_boundary_realization/RelativeSmoothGerm.olean'
        source = obj.with_suffix('.lean')
    elif module in ['HalfDiskClearingInputs', 'HalfDiskCollarDomain']:
        source = ROOT / 'research/whitney_boundary_consumer' / (module + '.lean')
    else: source = WORK / (module + '.lean')
    assert source.is_file()
    tracked += [source, obj]
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import HalfDiskWholeInteriorFilling\n' +
                 ''.join('#print axioms ' + query + '\n' for query in queries))
effective = EVIDENCE / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'prerequisite_objects': resolved,
    'author_fallback_for_reviewed_modules': False,
    'scope': 'Fresh reviewed three sources only; previous independently checked prerequisites plus exact normal cache. Every directory containing an author object for any reviewed module is excluded.'}, indent=2) + '\n')
tracked += [audit, effective]
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [(m, WORK / (m + '.lean')) for m in EXPECTED] + [('all-public-axioms', audit)]:
    command = [str(lean), '--root=' + str(source.parent), str(source)]
    if source != audit: command += ['-o', str(OBJECTS / (source.stem + '.olean'))]
    result = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env,
                            capture_output=True, text=True)
    log = result.stdout + result.stderr
    (EVIDENCE / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                 'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:')})
    print(stage, result.returncode, len(log.encode()), flush=True)
    if result.returncode:
        print(log, flush=True)
        break
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == 4 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == 4 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and all(r['diagnostic_bytes'] == 0 for r in runs[:3]) and reported == queries \
    and before == after and all(sha(WORK / (m + '.lean')) == h for m, h in EXPECTED.items()) \
    and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': 'Independent full-source semantic review and fresh own3/all4 official4.35. Exact prior reviewed dependencies/caches reused, no own-author object fallback for the three modules. Explicit small-scope hashes, not a full recursive import rebuild.',
    'sources': {str((WORK / (m + '.lean')).relative_to(ROOT)): h for m, h in EXPECTED.items()},
    'source_count': 3, 'all_public_queries': queries, 'query_count': len(queries), 'axioms': axioms,
    'prerequisite_objects': resolved, 'before': before, 'after': after,
    'scope_hash_count': len(tracked), 'hashes_unchanged': before == after,
    'forbidden_token_count': 0, 'author_fallback_for_reviewed_modules': False, 'runs': runs,
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, len(queries), 'queries;', len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
