#!/usr/bin/env python3
"""Author fresh whole-source/all-public check with explicit small scope."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EVIDENCE = HERE / 'evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
SOURCE = ROOT / 'research/core_reembedding/CorneredSmoothFilling.lean'
BASE_ENV = ROOT / 'research/core_reembedding/mixed-triple-environment.json'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
initial_sha = sha(SOURCE)
body = SOURCE.read_text()
names = re.findall(r'^theorem\s+(\w+)', body, re.M)
assert names == ['exists_smooth_relative_filling_off_closed_set']
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b', body)
assert re.findall(r'^import (\w+)', body, re.M) == ['ContinuousWhitneyFilling']
query = 'Poincare4D.CoreReembedding.CorneredSmoothFilling.' + names[0]
paths = [str(OBJECTS), str(ROOT / 'research/mathlib_foundations/verification-435-proper/objects')]
paths += json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
paths = list(dict.fromkeys(paths))
env = os.environ.copy(); env['LEAN_PATH'] = ':'.join(paths)
tracked = [SOURCE, BASE_ENV, Path(__file__).resolve()]
dependencies = {}
for module in ['ContinuousWhitneyFilling', 'RelativeWhitneyFilling']:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    dependencies[module] = str(obj.relative_to(ROOT))
    tracked.append(ROOT / 'research/core_reembedding' / (module + '.lean'))
    for ext in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']:
        p = obj.with_name(module + ext)
        if p.is_file(): tracked.append(p)
environment = EVIDENCE / 'environment.json'
environment.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'direct_and_major_prerequisite_objects': dependencies}, indent=2) + '\n')
tracked.append(environment)
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import CorneredSmoothFilling\n#print axioms ' + query + '\n#check @' + query + '\n')
tracked.append(audit)
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [('whole-source', SOURCE), ('all-public-axioms', audit)]:
    command = [str(lean), '--root=' + str(source.parent), str(source)]
    if source == SOURCE: command += ['-o', str(OBJECTS / 'CorneredSmoothFilling.olean')]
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
    and runs[0]['diagnostic_bytes'] == 0 and reported == [query] and before == after \
    and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} and sha(SOURCE) == initial_sha
record = {'pass': passed, 'scope': 'Author fresh complete own source/all one public query. Explicit source, major prerequisite object and configuration hashes; normal geometry and Mathlib caches reused, not a full dependency-closure rebuild.',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'sources': {str(SOURCE.relative_to(ROOT)): initial_sha}, 'source_count': 1,
          'all_public_queries': [query], 'query_count': 1, 'axioms': axioms,
          'scope_hash_count': len(tracked), 'before': before, 'after': after,
          'hashes_unchanged': before == after, 'forbidden_token_count': 0,
          'direct_and_major_prerequisite_objects': dependencies, 'runs': runs,
          'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
(HERE / 'source-freeze.json').write_text(json.dumps({
    'status': 'final_author_pass_frozen' if passed else 'gate_incomplete',
    'sources': {str(SOURCE.relative_to(ROOT)): initial_sha},
    'public_count': 1, 'all_public_queries': [query]}, indent=2) + '\n')
print('FINAL', passed, initial_sha, len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
