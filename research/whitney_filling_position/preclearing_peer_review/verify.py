#!/usr/bin/env python3
"""Independent focused check of source geometry and pre-clearing capture."""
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
modules = ['HalfDiskSourceGeometry', 'PreClearingBoundaryCapture']
expected = [
    ['circle_parameter_of_upper', 'isCompact_closedHalfDisk', 'isOpen_openHalfDisk',
     'openHalfDisk_subset_closedHalfDisk', 'closedHalfDisk_diff_openHalfDisk',
     'halfBoundary_subset_two_curve_ranges', 'isCompact_halfBoundary'],
    ['exists_preclearing_boundary_capture'],
]
sources = [WORK / (name + '.lean') for name in modules]
initial = {str(p.relative_to(ROOT)): sha(p) for p in sources}
queries = []
for source, names in zip(sources, expected):
    body = re.sub(r'/\-.*?\-/', '', source.read_text(), flags=re.S)
    assert re.findall(r'^theorem\s+(\w+)', body, re.M) == names
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    queries += ['Poincare4D.WhitneyFillingPosition.' + name for name in names]
BASE_ENV = WORK / 'environment.json'
base = json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
PARAM = ROOT / 'research/whitney_boundary_consumer/parameter-peer-review/composition/evidence'
OLD = ROOT / 'research/whitney_boundary_consumer/peer_review/evidence'
assert json.loads((PARAM / 'verification.json').read_text())['pass']
assert json.loads((OLD / 'verification.json').read_text())['pass']
paths = [str(OBJECTS), str(PARAM / 'objects'), str(OLD / 'objects')]
paths += [p for p in base if Path(p).resolve() not in
          [WORK, ROOT / 'research/whitney_boundary_consumer']]
paths = list(dict.fromkeys(paths))
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join(paths)
tracked = sources + [BASE_ENV, Path(__file__).resolve()]
resolved = {}
for module in ['HalfDiskParameterMap', 'HalfDiskParameterGeometry', 'HalfDiskCollarDomain',
               'ActualBoundaryBands', 'CleanOpenBandMap', 'RelativeSmoothGerm']:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    resolved[module] = str(obj.relative_to(ROOT))
    if module == 'RelativeSmoothGerm':
        assert obj == ROOT / 'research/whitney_boundary_realization/RelativeSmoothGerm.olean'
    source = ROOT / 'research/whitney_boundary_consumer' / (module + '.lean') \
        if module in ['HalfDiskParameterMap', 'HalfDiskParameterGeometry', 'HalfDiskCollarDomain'] \
        else obj.with_suffix('.lean')
    assert source.is_file()
    tracked += [source, obj]
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import PreClearingBoundaryCapture\n' +
                 ''.join('#print axioms ' + query + '\n' for query in queries))
effective = EVIDENCE / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'prerequisite_objects': resolved,
    'scope': 'Fresh reviewed two modules, previous independent source-geometry consumer objects and supplied reference caches; author output paths excluded for both new modules.'}, indent=2) + '\n')
tracked += [audit, effective]
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [(m, s) for m, s in zip(modules, sources)] + [('all-public-axioms', audit)]:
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
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == 3 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == 3 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and all(r['diagnostic_bytes'] == 0 for r in runs[:2]) and reported == queries \
    and before == after and all(sha(ROOT / p) == h for p, h in initial.items()) \
    and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': 'Independent whole-source semantic review plus fresh own2/all8 official4.35. Prior independent parameter/source consumer objects and normal reference caches reused; explicit small-scope source/object/config hashes, not a recursive-closure rebuild.',
    'sources': initial, 'source_count': 2, 'all_public_queries': queries,
    'query_count': len(queries), 'axioms': axioms, 'prerequisite_objects': resolved,
    'before': before, 'after': after, 'scope_hash_count': len(tracked),
    'hashes_unchanged': before == after, 'forbidden_token_count': 0, 'runs': runs,
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, initial, len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
