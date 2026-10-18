#!/usr/bin/env python3
"""Focused isolated author check of the actual half-disk self-filling theorem."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
SOURCE = WORK / 'HalfDiskSelfFilling.lean'
BASE_ENV = WORK / 'self-filling-environment.json'
EVIDENCE = WORK / 'self-filling-evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
initial = sha(SOURCE)
body = re.sub(r'/\-.*?\-/', '', SOURCE.read_text(), flags=re.S)
assert re.findall(r'^theorem\s+(\w+)', body, re.M) == ['exists_halfDisk_self_filling']
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
QUERY = 'Poincare4D.WhitneyFillingPosition.exists_halfDisk_self_filling'
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env.update(json.loads(BASE_ENV.read_text()))
paths = [str(OBJECTS)] + env['LEAN_PATH'].split(':')
assert str(WORK) not in paths
env['LEAN_PATH'] = ':'.join(paths)
tracked = [SOURCE, BASE_ENV, Path(__file__).resolve()]
resolved = {}
for module in ['BoundaryGermInstallation', 'CompactWhitneySelfPosition', 'HalfDiskSourceGeometry']:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    source = WORK / (module + '.lean'); assert source.is_file()
    resolved[module] = str(obj.relative_to(ROOT))
    tracked += [source, obj]
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import HalfDiskSelfFilling\n#print axioms ' + QUERY + '\n')
effective = EVIDENCE / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'prerequisite_objects': resolved,
    'scope': 'Fresh own module in an isolated object directory. Exact cached prerequisites reused; no shared author output overwritten.'}, indent=2) + '\n')
tracked += [audit, effective]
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
    and runs[0]['diagnostic_bytes'] == 0 and reported == [QUERY] and before == after \
    and sha(SOURCE) == initial and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': 'Author fresh own1/all1 official4.35, isolated environment/output. Direct dependency/source/object/config hashes only; exact prerequisite caches reused, not an import-closure rebuild or independent review.',
    'sources': {str(SOURCE.relative_to(ROOT)): initial}, 'source_count': 1,
    'all_public_queries': [QUERY], 'query_count': 1, 'axioms': axioms,
    'prerequisite_objects': resolved, 'before': before, 'after': after,
    'scope_hash_count': len(tracked), 'hashes_unchanged': before == after,
    'forbidden_token_count': 0, 'runs': runs,
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
(WORK / 'HalfDiskSelfFilling-source-freeze.json').write_text(json.dumps({
    'status': 'final_author_pass_frozen' if passed else 'incomplete',
    'sources': record['sources'], 'public_count': 1,
    'all_public_queries': [QUERY]}, indent=2) + '\n')
print('FINAL', passed, initial, len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
