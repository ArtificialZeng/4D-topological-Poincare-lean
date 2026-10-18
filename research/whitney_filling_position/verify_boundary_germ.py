#!/usr/bin/env python3
"""Focused official 4.35 author check; existing prerequisite caches reused."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
SOURCE = WORK / 'BoundaryGermInstallation.lean'
BASE_ENV = ROOT / 'research/core_reembedding/mixed-triple-environment.json'
EVIDENCE = WORK / 'boundary-germ-evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
initial = sha(SOURCE)
names = ['exists_boundary_germ_installation', 'exists_immersed_filling_with_boundary_germ']
assert re.findall(r'^theorem\s+(\w+)', SOURCE.read_text(), re.M) == names
body = re.sub(r'/\-.*?\-/', '', SOURCE.read_text(), flags=re.S)
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
queries = ['Poincare4D.WhitneyFillingPosition.BoundaryGermInstallation.' + name for name in names]
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env.update(json.loads(BASE_ENV.read_text()))
paths = [str(OBJECTS)] + env['LEAN_PATH'].split(':')
env['LEAN_PATH'] = ':'.join(paths)
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import BoundaryGermInstallation\n' +
                 ''.join('#print axioms ' + q + '\n' for q in queries))
tracked = [SOURCE, BASE_ENV, Path(__file__).resolve(), audit]
resolved = {}
for module in ['ContinuousWhitneyFilling', 'RelativeWhitneyFilling',
               'RelativeWhitneyImmersion', 'WhitneyFinitePatchPosition']:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    source = obj.with_suffix('.lean'); assert source.is_file()
    resolved[module] = str(obj.relative_to(ROOT))
    tracked += [source, obj]
environment = EVIDENCE / 'environment.json'
environment.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'prerequisite_objects': resolved,
    'scope': 'Fresh whole own source and every public query; exact supplied mixed-triple prerequisite caches reused.'}, indent=2) + '\n')
tracked.append(environment)
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [('whole-source', SOURCE), ('all-public-axioms', audit)]:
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
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == 2 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == 2 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and runs[0]['diagnostic_bytes'] == 0 and reported == queries and before == after \
    and sha(SOURCE) == initial and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': 'Author fresh complete own1/all2 official4.35. Explicit 13-source/object/config/checker/query hashes; cached prior prerequisites reused, not a full import-closure rebuild or peer review.',
    'sources': {str(SOURCE.relative_to(ROOT)): initial}, 'source_count': 1,
    'all_public_queries': queries, 'query_count': 2, 'axioms': axioms,
    'prerequisite_objects': resolved, 'before': before, 'after': after,
    'scope_hash_count': len(tracked), 'hashes_unchanged': before == after,
    'forbidden_token_count': 0, 'runs': runs,
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
(WORK / 'BoundaryGermInstallation-freeze.json').write_text(json.dumps({
    'status': 'final_author_pass_frozen' if passed else 'incomplete',
    'sources': record['sources'], 'public_count': 2,
    'all_public_queries': queries}, indent=2) + '\n')
print('FINAL', passed, initial, len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
