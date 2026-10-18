"""Fresh whole-source/all-public author gate; old dependencies are cached."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
SOURCE = WORK / 'Nonvacuity.lean'
BASE = WORK / 'environment.json'
FREEZE = WORK / 'source-freeze.json'
EV = WORK / 'evidence'
OBJ = EV / 'objects'
OBJ.mkdir(parents=True, exist_ok=True)
assert not any(OBJ.iterdir()), 'Fresh output directory must be empty.'
cfg = json.loads(BASE.read_text())
paths = [p for p in cfg['LEAN_PATH'].split(os.pathsep)
         if p != str(WORK) and not (Path(p) / 'Nonvacuity.olean').exists()]
assert not any((Path(p) / 'Nonvacuity.olean').exists() for p in paths)
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(OBJ)] + paths)
lean = Path(cfg['lean'])
body = re.sub(r'/\-.*?\-/', '', SOURCE.read_text(), flags=re.S)
names = re.findall(r'^\s*(?:def|theorem|lemma|abbrev|instance)\s+([^\s({:]+)', body, re.M)
queries = ['Poincare4D.WhitneyBandNonvacuity.' + n for n in names]
private = re.findall(r'^\s*private\s+(?:def|theorem|lemma)\s+([^\s({:]+)', body, re.M)
assert len(names) == 21
assert json.loads(FREEZE.read_text())['all_public_queries'] == queries
forbidden = re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
assert not forbidden
audit = EV / 'AxiomAudit.lean'
audit.write_text('import Nonvacuity\n\n' + ''.join('#print axioms ' + q + '\n' for q in queries))
effective = EV / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'lean': str(lean), 'author_own_objects_excluded': True}, indent=2) + '\n')
tracked = [SOURCE, BASE, FREEZE, Path(__file__).resolve(), audit, effective, lean]
prerequisites = []
for module, src in [
    ('FamilyPreClearingCapture', 'research/whitney_filling_position/FamilyPreClearingCapture.lean'),
    ('UpperArcCoordinates', 'research/whitney_boundary_realization/UpperArcCoordinates.lean'),
    ('MovingBoundaryChart', 'research/whitney_boundary_realization/MovingBoundaryChart.lean'),
    ('VolumeComplement', 'research/clean_arc_realization/VolumeComplement.lean')]:
    source = ROOT / src
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).exists())
    tracked.extend([source, obj])
    prerequisites.append({'module': module, 'source': src, 'object': str(obj.relative_to(ROOT))})
mathlib = ROOT / 'stable435/formal/.lake/packages/mathlib'
for module in ['Mathlib.Analysis.Calculus.BumpFunction.InnerProduct',
               'Mathlib.Topology.Maps.Proper.CompactlyGenerated']:
    tracked.extend([mathlib / (module.replace('.', '/') + '.lean'),
                    mathlib / '.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')])

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def hashes():
    return {str(p.relative_to(ROOT)): sha(p) for p in tracked}

before = hashes()
assert json.loads(FREEZE.read_text())['sources'][str(SOURCE.relative_to(ROOT))] == sha(SOURCE)
(EV / 'hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
runs = []
for stage, source in [('whole-source', SOURCE), ('all-public-axioms', audit)]:
    cmd = [str(lean), '--root=' + str(source.parent), str(source)]
    if source == SOURCE:
        cmd += ['-o', str(OBJ / 'Nonvacuity.olean')]
    p = subprocess.run(cmd, cwd=ROOT / 'stable435/formal', env=env,
                       capture_output=True, text=True)
    output = p.stdout + p.stderr
    (EV / (stage + '.log')).write_text(output)
    runs.append({'stage': stage, 'command': cmd, 'exit_code': p.returncode,
                 'diagnostic_bytes': len(output.encode()), 'warnings': output.count('warning:')})
    print(stage, p.returncode, len(output.encode()), flush=True)
    if p.returncode:
        print(output, flush=True)
        break
after = hashes()
(EV / 'hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
ap = EV / 'all-public-axioms.log'
text = ap.read_text() if ap.exists() else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", text, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',
    text) for a in group.split(',') if a.strip()})
passed = (len(runs) == 2 and all(r['exit_code'] == r['warnings'] == 0 for r in runs)
          and runs[0]['diagnostic_bytes'] == 0 and reported == queries
          and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} and before == after)
v = {'pass': passed, 'sources': {str(SOURCE.relative_to(ROOT)): sha(SOURCE)},
     'source_count': 1, 'public_count': len(queries), 'all_public_queries': queries,
     'private_helpers_checked_by_whole_source': private, 'axioms': axioms,
     'runs': runs, 'hashes_unchanged': before == after, 'tracked_hash_count': len(before),
     'forbidden_tokens': forbidden, 'author_own_objects_excluded': True,
     'cached_prerequisites': prerequisites,
     'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip(),
     'scope': 'Fresh complete own source/all21 public declarations with explicit source/object/config/toolchain hashes. Prior band/filling/Mathlib caches reused, not a full transitive rebuild or independent review. Concrete already-clean witness, not arbitrary Whitney-boundary construction or nonempty-intersection deletion.',
     'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV / 'verification.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps({k: v[k] for k in ['pass', 'sources', 'public_count', 'axioms',
                                  'tracked_hash_count', 'hashes_unchanged']}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
