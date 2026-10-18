#!/usr/bin/env python3
"""Fresh author check of the half-disk parameter derivative consumer."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
EVIDENCE = WORK / 'parameter-derivative-evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
SOURCE = WORK / 'HalfDiskParameterDerivative.lean'
MAP = WORK / 'HalfDiskParameterMap.lean'
BASE_ENV = ROOT / 'research/mathlib_foundations/environment.json'
QUERY = 'Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter.injective_fderiv_phi'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
initial_sha = sha(SOURCE)
body = SOURCE.read_text()
assert re.findall(r'^theorem\s+(\w+)', body, re.M) == ['injective_fderiv_phi']
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b', body)
paths = [p for p in json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
         if p and not Path(p).resolve().is_relative_to(ROOT / 'research/mathlib_foundations')]
assert all('differential-geometry' not in p and '/core_reembedding' not in p
           and '/whitney_boundary_realization' not in p for p in paths)
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join([str(OBJECTS)] + paths)
environment = EVIDENCE / 'environment.json'
environment.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'scope': 'Fresh Map dependency and own derivative source; only normal Mathlib packages and official toolchain objects reused.'}, indent=2) + '\n')
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import HalfDiskParameterDerivative\n#print axioms ' + QUERY + '\n#check @' + QUERY + '\n')
tracked = [SOURCE, MAP, Path(__file__).resolve(), BASE_ENV, environment, audit]
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [('HalfDiskParameterMap', MAP), ('HalfDiskParameterDerivative', SOURCE),
                      ('all-public-axioms', audit)]:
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
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == 3 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == 3 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and all(r['diagnostic_bytes'] == 0 for r in runs[:2]) and reported == [QUERY] \
    and before == after and sha(SOURCE) == initial_sha \
    and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'scope': 'Author fresh complete own source/all one public query. The exact Map dependency snapshot also freshly compiled; normal Mathlib caches reused, not a full dependency closure rebuild.',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'sources': {str(SOURCE.relative_to(ROOT)): initial_sha}, 'source_count': 1,
          'fresh_dependencies': {str(MAP.relative_to(ROOT)): sha(MAP)},
          'all_public_queries': [QUERY], 'query_count': 1, 'axioms': axioms,
          'scope_hash_count': len(tracked), 'before': before, 'after': after,
          'hashes_unchanged': before == after, 'forbidden_token_count': 0,
          'runs': runs, 'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
(WORK / 'HalfDiskParameterDerivative-freeze.json').write_text(json.dumps({
    'status': 'final_author_pass_frozen' if passed else 'gate_incomplete',
    'sources': {str(SOURCE.relative_to(ROOT)): initial_sha},
    'dependency': {str(MAP.relative_to(ROOT)): sha(MAP)},
    'public_count': 1, 'all_public_queries': [QUERY]}, indent=2) + '\n')
print('FINAL', passed, initial_sha, len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
