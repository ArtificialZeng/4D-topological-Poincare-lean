#!/usr/bin/env python3
"""Independent fresh check of the three actual half-disk consumer sources."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, shutil, subprocess

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOT = WORK.parents[1]
EVIDENCE = HERE / 'evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
MODULES = ['HalfDiskCollarDomain', 'MovingSourcePatch', 'ActualHalfDiskBoundaryData']
EXPECTED = [
    '044f1126739657d10f2289f8af1f2f39302b882bb5c2f1690fc221de60629417',
    '230f90c72bd3079396db353f2f8586cdc80ac6b07992daaf1b00fb99573a0a82',
    'b70dea93c786bffb91a33558e6b5097e3cc507350143046da3cbf532fec3325a']
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
SOURCES = [WORK / (m + '.lean') for m in MODULES]
assert [sha(p) for p in SOURCES] == EXPECTED
parser_path = ROOT / 'research/build435stable/verify-current.py'
spec = importlib.util.spec_from_file_location('header_parser', parser_path)
parser = importlib.util.module_from_spec(spec); spec.loader.exec_module(parser)
prefix = 'Poincare4D.WhitneyBoundaryConsumer.'
queries, private_helpers, imports, counts = [], {}, [], []
for source in SOURCES:
    body = parser.without_comments(source.read_text())
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b', body)
    names = re.findall(r'^\s*(?:def|theorem|abbrev|instance)\s+([^\s({:]+)', body, re.M)
    queries += [prefix + n for n in names]
    counts.append(len(names))
    private_helpers[source.stem] = re.findall(
        r'^\s*private\s+(?:def|theorem|abbrev)\s+([^\s({:]+)', body, re.M)
    imports += re.findall(r'^import\s+([\w.]+)', body, re.M)
assert counts == [2, 5, 1] and len(queries) == 8
BASE_ENV = WORK / 'environment.json'
base = json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
# Remove all author objects for these three sources, preserving the supplied
# legacy boundary module order, especially its homonymous RelativeSmoothGerm.
paths = [str(OBJECTS)] + [p for p in base if Path(p).resolve() != WORK]
env = os.environ.copy(); env['LEAN_PATH'] = ':'.join(dict.fromkeys(paths))
cached = sorted(set(imports) - set(MODULES)) + ['RelativeSmoothGerm']
tracked = SOURCES + [Path(__file__).resolve(), parser_path, BASE_ENV]
resolved = {}
for module in cached:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    resolved[module] = str(obj.relative_to(ROOT))
    if module == 'RelativeSmoothGerm':
        assert obj == ROOT / 'research/whitney_boundary_realization/RelativeSmoothGerm.olean'
    source = obj.with_suffix('.lean')
    assert source.is_file(), (module, source)
    tracked.append(source)
    for ext in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']:
        p = obj.with_name(module + ext)
        if p.is_file(): tracked.append(p)
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import ActualHalfDiskBoundaryData\n' + ''.join(
    '#print axioms ' + q + '\n' for q in queries))
tracked.append(audit)
environment = EVIDENCE / 'environment.json'
environment.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'cached_direct_and_homonymous_objects': resolved,
    'scope': 'Fresh own three modules first; author consumer directory removed. Original legacy boundary dependency order retained.'}, indent=2) + '\n')
tracked.append(environment)
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [(p.stem, p) for p in SOURCES] + [('all-public-axioms', audit)]:
    command = [str(lean), '--root=' + str(source.parent), str(source)]
    if source != audit: command += ['-o', str(OBJECTS / (source.stem + '.olean'))]
    result = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env,
                            text=True, capture_output=True)
    log = result.stdout + result.stderr
    (EVIDENCE / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                 'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:')})
    print(stage, result.returncode, len(log.encode()), flush=True)
    if result.returncode: break
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == 4 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == 4 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and all(r['diagnostic_bytes'] == 0 for r in runs[:3]) and reported == queries \
    and before == after and [sha(p) for p in SOURCES] == EXPECTED \
    and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'scope': 'Independent complete-source semantic review and fresh Lean4.35 three-source/all-eight-public check. Legacy boundary tree and geometry caches reused; explicit direct source/object/config hashes, not a full recursive-closure rebuild.',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'sources': {str(p.relative_to(ROOT)): h for p, h in zip(SOURCES, EXPECTED)},
          'source_count': 3, 'public_counts_by_source': dict(zip(MODULES, counts)),
          'all_public_queries': queries, 'query_count': 8, 'axioms': axioms,
          'private_helpers_read': private_helpers, 'scope_hash_count': len(tracked),
          'before': before, 'after': after, 'hashes_unchanged': before == after,
          'forbidden_token_count': 0, 'cached_direct_and_homonymous_objects': resolved,
          'runs': runs, 'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, 'sources 3; public queries 8;', len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
