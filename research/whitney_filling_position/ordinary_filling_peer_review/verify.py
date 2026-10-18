#!/usr/bin/env python3
"""Independent fresh one-source half-disk ordinary-filling consumer gate."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOT = WORK.parents[1]
SOURCE = WORK / 'HalfDiskOrdinaryFilling.lean'
EVIDENCE = HERE / 'evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(parents=True, exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
initial = sha(SOURCE)
body = re.sub(r'/\-.*?\-/', '', SOURCE.read_text(), flags=re.S)
assert re.findall(r'^theorem\s+(\w+)', body, re.M) == ['exists_halfDisk_ordinary_filling']
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
QUERY = 'Poincare4D.WhitneyFillingPosition.exists_halfDisk_ordinary_filling'
BASE_ENV = WORK / 'environment.json'
base = json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
PARAM = ROOT / 'research/whitney_boundary_consumer/parameter-peer-review/composition/evidence'
PRIOR = WORK / 'preclearing_peer_review/evidence'
paths = [str(OBJECTS), str(PRIOR / 'objects'), str(PARAM / 'objects'),
         str(ROOT / 'research/whitney_boundary_consumer/peer_review/evidence/objects'),
         str(WORK / 'boundary-germ-evidence/objects'),
         str(WORK / 'compact-simultaneous-evidence/objects'),
         str(WORK / 'compact-ordinary-evidence/objects')]
paths += [p for p in base if Path(p).resolve() not in
          [WORK, ROOT / 'research/whitney_boundary_consumer']]
paths = list(dict.fromkeys(paths))
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join(paths)
tracked = [SOURCE, BASE_ENV, Path(__file__).resolve()]
resolved = {}
for module in ['BoundaryGermInstallation', 'CompactSimultaneousPosition',
               'CompactOrdinaryPosition', 'CompactWhitneySelfPosition',
               'HalfDiskSourceGeometry', 'HalfDiskClearingInputs', 'HalfDiskCollarDomain', 'RelativeCurveAvoidance',
               'RelativeSmoothGerm']:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    resolved[module] = str(obj.relative_to(ROOT))
    if module == 'RelativeSmoothGerm':
        assert obj == ROOT / 'research/whitney_boundary_realization/RelativeSmoothGerm.olean'
    if module in ['BoundaryGermInstallation', 'CompactSimultaneousPosition',
                  'CompactOrdinaryPosition', 'CompactWhitneySelfPosition', 'HalfDiskSourceGeometry']:
        source = WORK / (module + '.lean')
    elif module in ['HalfDiskClearingInputs', 'HalfDiskCollarDomain']:
        source = ROOT / 'research/whitney_boundary_consumer' / (module + '.lean')
    elif module == 'RelativeCurveAvoidance':
        source = WORK / 'RelativeCurveAvoidance.lean'
    else: source = obj.with_suffix('.lean')
    assert source.is_file()
    tracked += [source, obj]
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import HalfDiskOrdinaryFilling\n#print axioms ' + QUERY + '\n')
effective = EVIDENCE / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'prerequisite_objects': resolved,
    'scope': 'Fresh reviewed one-source consumer, explicit frozen prerequisite caches. Author HalfDiskOrdinaryFilling directory excluded.'}, indent=2) + '\n')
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
    'scope': 'Independent whole-source semantic review plus fresh own1/all1 official4.35. Prior compact-position modules semantically reviewed, cached exact objects reused; the reviewer-authored BoundaryGermInstallation is a prerequisite only. Explicit small-scope hashes, not a recursive-closure rebuild.',
    'sources': {str(SOURCE.relative_to(ROOT)): initial}, 'source_count': 1,
    'all_public_queries': [QUERY], 'query_count': 1, 'axioms': axioms,
    'prerequisite_objects': resolved, 'before': before, 'after': after,
    'scope_hash_count': len(tracked), 'hashes_unchanged': before == after,
    'forbidden_token_count': 0, 'runs': runs,
    'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, initial, len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
