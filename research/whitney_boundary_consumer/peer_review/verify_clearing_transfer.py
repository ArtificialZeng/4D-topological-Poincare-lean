#!/usr/bin/env python3
"""Independent fresh check of the clearing-to-boundary consumer."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, shutil, subprocess

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOT = WORK.parents[1]
EVIDENCE = HERE / 'evidence_clearing_transfer'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
SOURCE = WORK / 'ClearedBoundaryTransfer.lean'
EXPECTED = '190d76bbc85544030aeb37af5eb26d9a98af86cd0dd086094a6fe4a162d6225c'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SOURCE) == EXPECTED
parser_path = ROOT / 'research/build435stable/verify-current.py'
spec = importlib.util.spec_from_file_location('header_parser', parser_path)
parser = importlib.util.module_from_spec(spec); spec.loader.exec_module(parser)
body = parser.without_comments(SOURCE.read_text())
names = re.findall(r'^\s*(?:theorem|def|abbrev|instance)\s+([^\s({:]+)', body, re.M)
assert names == ['exists_stationary_chart_of_boundary_agreement',
                 'exists_boundaryData_and_move_of_family_clearing']
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b', body)
assert re.findall(r'^import\s+([\w.]+)', body, re.M) == [
    'ActualHalfDiskBoundaryData', 'FiniteFamilyDiskClearing']
queries = ['Poincare4D.WhitneyBoundaryConsumer.' + name for name in names]
BASE_ENV = WORK / 'clearing-environment.json'
base = json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
reference = str(ROOT / 'research/manifold_arc_realization/reference_objects')
assert reference in base and base.index(reference) < base.index(str(ROOT / 'research/core_reembedding'))
assert base.index(reference) < base.index(str(ROOT / 'stable435/differential-geometry/.lake/build/lib/lean'))
prior = HERE / 'evidence/verification.json'
prior_record = json.loads(prior.read_text()); assert prior_record['pass']
for p, h in prior_record['sources'].items(): assert sha(ROOT / p) == h
paths = [str(OBJECTS), str(HERE / 'evidence/objects')]
paths += [p for p in base if Path(p).resolve() != WORK]
env = os.environ.copy(); env['LEAN_PATH'] = ':'.join(dict.fromkeys(paths))
tracked = [SOURCE, Path(__file__).resolve(), parser_path, BASE_ENV, prior]
resolved = {}
modules = ['HalfDiskCollarDomain', 'MovingSourcePatch', 'ActualHalfDiskBoundaryData',
           'FiniteFamilyDiskClearing', 'ActualArcRelativeDiskMove', 'RelativeSmoothGerm']
for module in modules:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    resolved[module] = str(obj.relative_to(ROOT))
    if module == 'RelativeSmoothGerm':
        assert obj == ROOT / 'research/whitney_boundary_realization/RelativeSmoothGerm.olean'
    source = WORK / (module + '.lean') if module in modules[:3] else obj.with_suffix('.lean')
    assert source.is_file(), (module, source)
    tracked.append(source)
    for ext in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']:
        p = obj.with_name(module + ext)
        if p.is_file(): tracked.append(p)
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import ClearedBoundaryTransfer\n' + ''.join('#print axioms ' + q + '\n' for q in queries))
tracked.append(audit)
environment = EVIDENCE / 'environment.json'
environment.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'direct_and_major_prerequisite_objects': resolved,
    'scope': 'Fresh reviewed module, prior independent three-source objects, then the supplied clearing environment with its legacy/reference object order retained.'}, indent=2) + '\n')
tracked.append(environment)
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [('whole-source', SOURCE), ('all-public-axioms', audit)]:
    command = [str(lean), '--root=' + str(source.parent), str(source)]
    if source == SOURCE: command += ['-o', str(OBJECTS / 'ClearedBoundaryTransfer.olean')]
    result = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env,
                            text=True, capture_output=True)
    log = result.stdout + result.stderr
    (EVIDENCE / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                 'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:')})
    print(stage, result.returncode, len(log.encode()), flush=True)
    if result.returncode: break
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == 2 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == 2 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and runs[0]['diagnostic_bytes'] == 0 and reported == queries and before == after \
    and sha(SOURCE) == EXPECTED and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'scope': 'Independent full-source semantic review and fresh Lean4.35 own1/all2. Prior independent three-source consumer objects plus supplied family/reference caches reused; explicit direct/major dependency hashes, no full recursive-closure rebuild.',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'sources': {str(SOURCE.relative_to(ROOT)): EXPECTED}, 'source_count': 1,
          'all_public_queries': queries, 'query_count': 2, 'axioms': axioms,
          'scope_hash_count': len(tracked), 'before': before, 'after': after,
          'hashes_unchanged': before == after, 'forbidden_token_count': 0,
          'direct_and_major_prerequisite_objects': resolved, 'runs': runs,
          'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, 'source 1; public queries 2;', len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
