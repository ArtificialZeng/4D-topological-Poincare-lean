#!/usr/bin/env python3
"""Independent scoped official435 whole-source/all-public review of two sources."""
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
    'UpperArcExitParameter': 'aa6654395f5548cc465374aa895cd25ee7a5cf2c405ad11ff3eb69c4865645a9',
    'BandExitTangent': '25869721ea9e5545502c8fe04a2227d0abae0c1ec32507cc1bbf33902fcd3b4d',
}
PUBLIC = {
    'UpperArcExitParameter': ['circle_data', 'exitParameter', 'exitParameter_data',
                              'exists_avoiding_exceptional'],
    'BandExitTangent': ['third_column_not_mem_derivative_range',
                       'parametrization_tangentPlane_at', 'band_exit_tangent_noncontainment'],
}
sources = [WORK / (module + '.lean') for module in EXPECTED]
queries, inventories, freezes, author_records = [], {}, [], []
for module, source in zip(EXPECTED, sources):
    assert sha(source) == EXPECTED[module]
    freeze = WORK / (module + '-source-freeze.json')
    record = json.loads(freeze.read_text())
    assert record['sources'][str(source.relative_to(ROOT))] == EXPECTED[module]
    assert record['public_count'] == len(PUBLIC[module])
    freezes.append(freeze)
    body = re.sub(r'/\-.*?\-/', '', source.read_text(), flags=re.S)
    names = re.findall(r'^(?:theorem|lemma|def|abbrev|instance|structure)\s+(\w+)', body, re.M)
    assert names == PUBLIC[module], (module, names)
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    inventories[module] = names
    queries += ['Poincare4D.WhitneyExit.' + module + '.' + name for name in names]
    evidence_name = 'upper-arc-evidence' if module == 'UpperArcExitParameter' else 'band-tangent-evidence'
    author = WORK / evidence_name / 'verification.json'
    author_record = json.loads(author.read_text())
    assert author_record['pass']
    assert author_record['sources'][str(source.relative_to(ROOT))] == EXPECTED[module]
    author_records.append(author)

BASE = WORK / 'environment.json'
prerequisite_reviews = [
    ROOT / 'research/whitney_filling_position/family-capture-peer-review/evidence',
    ROOT / 'research/whitney_filling_position/preclearing_peer_review/evidence',
    ROOT / 'research/whitney_boundary_consumer/parameter-peer-review/composition/evidence',
    ROOT / 'research/whitney_boundary_consumer/peer_review/evidence',
]
for directory in prerequisite_reviews:
    record = json.loads((directory / 'verification.json').read_text())
    assert record['pass']
    for p, h in record.get('sources', {}).items(): assert sha(ROOT / p) == h
paths = [str(OBJ)] + [str(p / 'objects') for p in prerequisite_reviews]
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
    'HalfDiskSourceGeometry': 'research/whitney_filling_position',
    'FamilyPreClearingCapture': 'research/whitney_filling_position',
    'HalfDiskClearingInputs': 'research/whitney_boundary_consumer',
    'HalfDiskParameterDerivative': 'research/whitney_boundary_consumer',
    'CleanDiskExitArc': 'research/core_reembedding',
    'ActualEndpointClearing': 'research/core_reembedding',
    'EndpointTangentRange': 'research/ordinary_endpoint_source',
    'UpperArcCoordinates': 'research/whitney_boundary_realization',
    'MovingBoundaryChart': 'research/whitney_boundary_realization',
    'RelativeSmoothGerm': 'research/whitney_boundary_realization',
}
resolved, tracked = {}, sources + freezes + author_records + [BASE, Path(__file__).resolve()]
for module, directory in source_dirs.items():
    source = ROOT / directory / (module + '.lean')
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    assert source.is_file()
    if module == 'RelativeSmoothGerm': assert obj == source.with_suffix('.olean')
    resolved[module] = str(obj.relative_to(ROOT))
    tracked += [source, obj]
tracked += [p / 'verification.json' for p in prerequisite_reviews]
audit = EV / 'AxiomAudit.lean'
audit.write_text('import UpperArcExitParameter\nimport BandExitTangent\n' +
                 ''.join('#print axioms ' + q + '\n' for q in queries))
effective = EV / 'environment.json'
effective.write_text(json.dumps({
    'LEAN_PATH': env['LEAN_PATH'], 'prerequisite_objects': resolved,
    'reviewed_module_author_fallbacks': [],
    'scope': 'Independent fresh reviewed2 only, with earlier independently checked prerequisite caches and normal existing package/reference caches. Every directory containing a reviewed author object is excluded.'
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
log = (EV / 'all-public-axioms.log').read_text() if len(runs) == 3 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
(EV / 'source-hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
passed = len(runs) == 3 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and all(r['diagnostic_bytes'] == 0 for r in runs[:2]) and reported == queries \
    and before == after and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {
    'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'independent_scope': 'Only UpperArcExitParameter and BandExitTangent are new independent-review sources. Own earlier HalfDiskParameterDerivative is cached prerequisite, not self-reviewed here.',
    'source_count': 2, 'sources': {str(s.relative_to(ROOT)): sha(s) for s in sources},
    'public_inventory': inventories, 'all_public_queries': queries, 'query_count': len(queries),
    'axioms': axioms, 'scope_hash_count': len(tracked), 'hashes_unchanged': before == after,
    'prerequisite_objects': resolved, 'reviewed_module_author_fallbacks': [],
    'forbidden_token_count': 0, 'runs': runs,
    'scope': 'Independent complete own2 source rebuild and all7 public axiom queries under official4.35. Explicit immediate/critical source-object/config hashes; reused earlier checked caches, no full transitive import-closure rebuild.',
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip(),
}
(EV / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, 'sources', len(sources), 'queries', len(queries), 'hashes', len(tracked), flush=True)
raise SystemExit(0 if passed else 1)
