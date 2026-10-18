#!/usr/bin/env python3
"""Independent finite-family raw-band capture gate, including every field."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOT = WORK.parents[1]
SOURCE = WORK / 'FamilyPreClearingCapture.lean'
EXPECTED = '922c586396bf903dd67adfd868593c403d8d7cbdebe18a93736c80d1670e0230'
EVIDENCE = HERE / 'evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(parents=True, exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SOURCE) == EXPECTED
body = re.sub(r'/\-.*?\-/', '', SOURCE.read_text(), flags=re.S)
assert re.findall(r'^(?:structure|theorem)\s+(\w+)', body, re.M) == [
    'PreClearingBandData', 'exists_family_preclearing_capture']
fields = re.findall(r'^  (\w+)\s*:', body, re.M)
assert fields == ['closedMap', 'a', 'χ', 'S', 'smoothχ', 'smoothS', 'movingClean',
    'stationaryClean', 'cornerMinus', 'cornerPlus', 'target', 'formula', 'J',
    'openJ', 'intervalJ', 'shared', 'fullFiber', 'diameterAvoid'], fields
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
P = 'Poincare4D.WhitneyFillingPosition.'
queries = [P + 'PreClearingBandData', P + 'exists_family_preclearing_capture',
           P + 'PreClearingBandData.mk'] + [P + 'PreClearingBandData.' + f for f in fields]
BASE_ENV = WORK / 'environment.json'
base = json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
PRIOR = WORK / 'preclearing_peer_review/evidence'
PARAM = ROOT / 'research/whitney_boundary_consumer/parameter-peer-review/composition/evidence'
OLD = ROOT / 'research/whitney_boundary_consumer/peer_review/evidence'
prior_record = json.loads((PRIOR / 'verification.json').read_text()); assert prior_record['pass']
for p, h in prior_record['sources'].items(): assert sha(ROOT / p) == h
paths = [str(OBJECTS), str(PRIOR / 'objects'), str(PARAM / 'objects'), str(OLD / 'objects')]
paths += [p for p in base if Path(p).resolve() not in
          [WORK, ROOT / 'research/whitney_boundary_consumer']]
paths = list(dict.fromkeys(paths))
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join(paths)
tracked = [SOURCE, BASE_ENV, Path(__file__).resolve(),
    WORK / 'FamilyPreClearingCapture-source-freeze.json', PRIOR / 'verification.json']
resolved = {}
for module in ['PreClearingBoundaryCapture', 'HalfDiskSourceGeometry',
               'HalfDiskParameterGeometry', 'HalfDiskCollarDomain', 'ActualBoundaryBands',
               'RelativeSmoothGerm']:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    resolved[module] = str(obj.relative_to(ROOT))
    if module == 'RelativeSmoothGerm':
        assert obj == ROOT / 'research/whitney_boundary_realization/RelativeSmoothGerm.olean'
    if module in ['PreClearingBoundaryCapture', 'HalfDiskSourceGeometry']:
        source = WORK / (module + '.lean')
    elif module in ['HalfDiskParameterGeometry', 'HalfDiskCollarDomain']:
        source = ROOT / 'research/whitney_boundary_consumer' / (module + '.lean')
    else: source = obj.with_suffix('.lean')
    assert source.is_file()
    tracked += [source, obj]
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import FamilyPreClearingCapture\n' +
                 ''.join('#print axioms ' + query + '\n' for query in queries))
effective = EVIDENCE / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'prerequisite_objects': resolved,
    'scope': 'Fresh own source, previous independent pre-clearing objects, exact supplied legacy/reference caches. Author own directory excluded.'}, indent=2) + '\n')
tracked += [audit, effective]
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [('whole-source', SOURCE), ('all-public-and-field-axioms', audit)]:
    command = [str(lean), '--root=' + str(source.parent), str(source)]
    if source == SOURCE: command += ['-o', str(OBJECTS / (source.stem + '.olean'))]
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
log = (EVIDENCE / 'all-public-and-field-axioms.log').read_text() if len(runs) == 2 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == 2 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and runs[0]['diagnostic_bytes'] == 0 and reported == queries and before == after \
    and sha(SOURCE) == EXPECTED and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': 'Independent complete source semantic review and fresh own1, two primary declarations plus constructor/every raw field (21 queries), official4.35. Explicit source/object/config hashes, prior independent prerequisites reused, no recursive-closure rebuild.',
    'sources': {str(SOURCE.relative_to(ROOT)): EXPECTED}, 'source_count': 1,
    'primary_count': 2, 'constructor_count': 1, 'field_count': len(fields),
    'all_public_queries': queries, 'query_count': len(queries), 'axioms': axioms,
    'prerequisite_objects': resolved, 'before': before, 'after': after,
    'scope_hash_count': len(tracked), 'hashes_unchanged': before == after,
    'forbidden_token_count': 0, 'runs': runs,
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, EXPECTED, len(queries), 'queries;', len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
