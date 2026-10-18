#!/usr/bin/env python3
"""Strict Mathlib-only official4.35 author gate for LocalBoundaryLift."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
SOURCE = WORK / 'LocalBoundaryLift.lean'
BASE_ENV = ROOT / 'research/mathlib_foundations/environment.json'
MATHLIB = ROOT / 'stable435/formal/.lake/packages/mathlib'
EVIDENCE = WORK / 'local-boundary-lift-evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
initial = sha(SOURCE)
body = re.sub(r'/\-.*?\-/', '', SOURCE.read_text(), flags=re.S)
names = ['exists_global_real_parameter', 'exists_local_boundary_lift']
assert re.findall(r'^theorem\s+(\w+)', body, re.M) == names
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
imports = re.findall(r'^import\s+([\w.]+)', body, re.M)
assert len(imports) == 5 and all(name.startswith('Mathlib.') for name in imports)
queries = ['Poincare4D.WhitneyExit.LocalBoundaryLift.' + name for name in names]
paths = [p for p in json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
         if p and not Path(p).resolve().is_relative_to(ROOT / 'research/mathlib_foundations')]
assert all('/research/' not in p and 'differential-geometry' not in p for p in paths)
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join([str(OBJECTS)] + paths)
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import LocalBoundaryLift\n' +
                 ''.join('#print axioms ' + query + '\n' for query in queries))
effective = EVIDENCE / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'scope': 'Fresh own source and queries; only normal official Mathlib/package/toolchain objects. No DG, Poincare or other research object directory.'}, indent=2) + '\n')
tracked = [SOURCE, BASE_ENV, Path(__file__).resolve(), audit, effective]
for module in imports + ['Mathlib.Analysis.Calculus.ContDiff.Defs']:
    source = MATHLIB / (module.replace('.', '/') + '.lean')
    obj = MATHLIB / '.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')
    assert source.is_file() and obj.is_file()
    tracked += [source, obj]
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
    'scope': 'Author fresh complete own1/all2 official4.35 with strict Mathlib-only imports and cache paths. Direct Mathlib source/object/config hashes; not a full import-closure rebuild or independent review.',
    'sources': {str(SOURCE.relative_to(ROOT)): initial}, 'source_count': 1,
    'all_public_queries': queries, 'query_count': len(queries), 'axioms': axioms,
    'before': before, 'after': after, 'scope_hash_count': len(tracked),
    'hashes_unchanged': before == after, 'forbidden_token_count': 0,
    'imports': imports, 'mathlib_only': True, 'runs': runs,
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
(WORK / 'LocalBoundaryLift-source-freeze.json').write_text(json.dumps({
    'status': 'final_author_pass_frozen' if passed else 'incomplete',
    'sources': record['sources'], 'public_count': 2,
    'all_public_queries': queries}, indent=2) + '\n')
print('FINAL', passed, initial, len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
