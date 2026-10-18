"""Author fresh single-disk source/all-public check with cached prerequisites."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
SOURCE = WORK / 'SingleDiskClearing.lean'
BASE = WORK / 'single-disk-environment.json'
FREEZE = WORK / 'SingleDiskClearing-source-freeze.json'
EV = WORK / 'single-disk-evidence'
OBJ = EV / 'objects'
OBJ.mkdir(parents=True, exist_ok=True)
assert not any(OBJ.iterdir()), 'Fresh object directory must be empty.'
cfg = json.loads(BASE.read_text())
paths = [p for p in cfg['LEAN_PATH'].split(os.pathsep) if p != str(WORK)]
assert not any((Path(p) / 'SingleDiskClearing.olean').exists() for p in paths)
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(OBJ)] + paths)
lean = cfg['lean']
names = ['exists_single_disk_clearing']
queries = ['Poincare4D.WhitneyExit.SingleDiskClearing.' + n for n in names]
audit = EV / 'AxiomAudit.lean'
audit.write_text('import SingleDiskClearing\n\n' +
                 ''.join('#print axioms ' + q + '\n' for q in queries))
snapshot = EV / 'environment.json'
snapshot.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'lean': lean, 'author_new_objects_excluded': True}, indent=2) + '\n')
tracked = [SOURCE, BASE, FREEZE, Path(__file__).resolve(), audit, snapshot, Path(lean)]
prerequisites = []
for module in ['FiniteFamilyDiskClearing', 'FiniteActualDiskClearing',
               'ProtectedUnitDiskClearing']:
    source = ROOT / 'research' / 'core_reembedding' / (module + '.lean')
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).exists())
    tracked.extend([source, obj])
    prerequisites.append({'module': module,
        'source': str(source.relative_to(ROOT)), 'object': str(obj.relative_to(ROOT))})

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def hashes():
    return {str(p.relative_to(ROOT)): sha(p) for p in tracked}

before = hashes()
(EV / 'hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
assert json.loads(FREEZE.read_text())['sources'][str(SOURCE.relative_to(ROOT))] == sha(SOURCE)
body = SOURCE.read_text()
assert re.findall(r'^\s*(?:def|theorem|lemma|abbrev|instance)\s+([^\s({:]+)',
                  body, re.M) == names
forbidden = re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b', body)
assert not forbidden
runs = []
for label, path in [('whole-source', SOURCE), ('all-public-axioms', audit)]:
    cmd = [lean, '--root=' + str(path.parent), str(path)]
    if path == SOURCE:
        cmd += ['-o', str(OBJ / 'SingleDiskClearing.olean')]
    q = subprocess.run(cmd, cwd=ROOT / 'stable435' / 'formal', env=env,
                       capture_output=True, text=True)
    out = q.stdout + q.stderr
    (EV / (label + '.log')).write_text(out)
    runs.append({'label': label, 'command': cmd, 'exit_code': q.returncode,
                 'diagnostic_bytes': len(out.encode()), 'warnings': out.count('warning:')})
    print(label, q.returncode, len(out.encode()), flush=True)
    if q.returncode:
        print(out, flush=True)
        break
after = hashes()
(EV / 'hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
logpath = EV / 'all-public-axioms.log'
log = logpath.read_text() if logpath.exists() else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",
                      log, re.M)
axioms = sorted({a.strip() for group in re.findall(
    r'depends on axioms:\s*\[([^\]]*)\]', log) for a in group.split(',') if a.strip()})
passed = (len(runs) == 2 and all(r['exit_code'] == r['warnings'] == 0 for r in runs)
          and runs[0]['diagnostic_bytes'] == 0 and reported == queries
          and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
          and before == after)
v = {'pass': passed, 'source_count': 1,
     'sources': {str(SOURCE.relative_to(ROOT)): sha(SOURCE)},
     'public_count': len(queries), 'all_public_queries': queries,
     'axioms': axioms, 'runs': runs, 'hashes_unchanged': before == after,
     'tracked_hash_count': len(before), 'forbidden_tokens': forbidden,
     'author_new_objects_excluded': True, 'cached_prerequisites': prerequisites,
     'official_toolchain': subprocess.check_output([lean, '--version'], text=True).strip(),
     'scope': 'Author fresh complete own source/all1 public declaration. Three direct prerequisite sources/objects and explicit config/tool/checker hashes tracked. Earlier verified and historical dependency caches reused; no full transitive-source rebuild or independent review claimed.',
     'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV / 'verification.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps({k: v[k] for k in ['pass', 'sources', 'public_count', 'axioms',
                                  'tracked_hash_count', 'hashes_unchanged']}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
