#!/usr/bin/env python3
"""Independent three-source parameterized-clearing consumer check, Lean 4.35."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, shutil, subprocess

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
ROOT = WORK.parents[1]
EVIDENCE = HERE / 'evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(parents=True, exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
names_by_module = {
    'HalfDiskParameterComposition': ['phi_mem_corners_iff', 'contDiffOn_comp_phi'],
    'HalfDiskClearingInputs': ['exceptionalParameters', 'finite_exceptionalParameters',
        'parameterized_filling_data', 'boundary_and_interior_images', 'finite_parameterized_hits'],
    'ParameterizedClearingBoundaryData': ['exists_boundaryData_and_move_of_parameterized_clearing'],
}
deps = ['HalfDiskParameterMap', 'HalfDiskParameterGeometry', 'HalfDiskParameterDerivative']
parser_path = ROOT / 'research/build435stable/verify-current.py'
spec = importlib.util.spec_from_file_location('header_parser', parser_path)
parser = importlib.util.module_from_spec(spec); spec.loader.exec_module(parser)
sources = {name: WORK / (name + '.lean') for name in names_by_module}
initial = {str(p.relative_to(ROOT)): sha(p) for p in sources.values()}
queries = []
for module, source in sources.items():
    body = parser.without_comments(source.read_text())
    public = re.findall(r'^\s*(?:theorem|def|abbrev|instance)\s+([^\s({:]+)', body, re.M)
    assert public == names_by_module[module], (module, public)
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    prefix = 'Poincare4D.WhitneyBoundaryConsumer.'
    if module != 'ParameterizedClearingBoundaryData': prefix += 'HalfDiskParameter.'
    queries += [prefix + name for name in public]
assert len(queries) == 8

BASE_ENV = WORK / 'clearing-environment.json'
base = json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
reference = str(ROOT / 'research/manifold_arc_realization/reference_objects')
assert base.index(reference) < base.index(str(ROOT / 'research/core_reembedding'))
assert base.index(reference) < base.index(str(ROOT / 'stable435/differential-geometry/.lake/build/lib/lean'))
prior_transfer = WORK / 'peer_review/evidence_clearing_transfer'
prior_three = WORK / 'peer_review/evidence'
for prior in [prior_transfer, prior_three]:
    record = json.loads((prior / 'verification.json').read_text()); assert record['pass']
    for path, expected in record['sources'].items(): assert sha(ROOT / path) == expected
paths = [str(OBJECTS), str(prior_transfer / 'objects'), str(prior_three / 'objects')]
paths += [p for p in base if Path(p).resolve() != WORK]
paths = list(dict.fromkeys(paths))
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join(paths)
tracked = list(sources.values()) + [WORK / (name + '.lean') for name in deps]
tracked += [BASE_ENV, Path(__file__).resolve(), parser_path]
resolved = {}
for module in ['ClearedBoundaryTransfer', 'HalfDiskCollarDomain', 'MovingSourcePatch',
               'ActualHalfDiskBoundaryData', 'FiniteFamilyDiskClearing',
               'ActualArcRelativeDiskMove', 'RelativeSmoothGerm']:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    resolved[module] = str(obj.relative_to(ROOT))
    if module == 'RelativeSmoothGerm':
        assert obj == ROOT / 'research/whitney_boundary_realization/RelativeSmoothGerm.olean'
    source = WORK / (module + '.lean') if module in [
        'ClearedBoundaryTransfer', 'HalfDiskCollarDomain', 'MovingSourcePatch',
        'ActualHalfDiskBoundaryData'] else obj.with_suffix('.lean')
    assert source.is_file(), (module, source)
    tracked.append(source)
    for ext in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']:
        companion = obj.with_name(module + ext)
        if companion.is_file(): tracked.append(companion)
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import ParameterizedClearingBoundaryData\n' +
                 ''.join('#print axioms ' + query + '\n' for query in queries))
effective_env = EVIDENCE / 'environment.json'
effective_env.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'direct_and_major_prerequisite_objects': resolved,
    'scope': 'Fresh three prerequisites and independent own three sources; prior independent consumer objects and original clearing/reference caches reused. Author consumer directory excluded.'}, indent=2) + '\n')
tracked += [audit, effective_env]
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
stages = [(name, WORK / (name + '.lean')) for name in deps + list(sources)]
stages += [('all-public-axioms', audit)]
for stage, source in stages:
    command = [str(lean), '--root=' + str(source.parent), str(source)]
    if source != audit: command += ['-o', str(OBJECTS / (source.stem + '.olean'))]
    result = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env,
                            text=True, capture_output=True)
    log = result.stdout + result.stderr
    (EVIDENCE / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                 'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:')})
    print(stage, result.returncode, len(log.encode()), flush=True)
    if result.returncode:
        print(log, flush=True)
        break
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == len(stages) else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == len(stages) and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and all(r['diagnostic_bytes'] == 0 for r in runs[:-1]) and reported == queries \
    and before == after and all(sha(ROOT / p) == h for p, h in initial.items()) \
    and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'scope': 'Independent full-source semantic review and fresh official4.35 own3/all8; Map, Geometry and Derivative also freshly recompiled as prerequisites only. Previously independent consumer objects and supplied family/reference caches reused; explicit small-scope source/object/config hashes, not a recursive-closure rebuild.',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'sources': initial, 'source_count': 3,
    'fresh_dependencies': {str((WORK / (name + '.lean')).relative_to(ROOT)): sha(WORK / (name + '.lean')) for name in deps},
    'all_public_queries': queries, 'query_count': len(queries), 'axioms': axioms,
    'scope_hash_count': len(tracked), 'before': before, 'after': after,
    'hashes_unchanged': before == after, 'forbidden_token_count': 0,
    'direct_and_major_prerequisite_objects': resolved, 'runs': runs,
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, 'source 3; public queries 8;', len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
