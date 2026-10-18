#!/usr/bin/env python3
"""Short official 4.35 author gate; existing dependency caches are reused."""
import hashlib, json, os, re, subprocess
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
BASE = Path(__file__).resolve().parent
EVIDENCE = BASE / 'half-disk-parameter-geometry-evidence'
OBJECTS = EVIDENCE / 'objects'
OBJECTS.mkdir(parents=True, exist_ok=True)
SOURCE = BASE / 'HalfDiskParameterGeometry.lean'
LEAN = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
env = os.environ.copy()
env.update(json.loads((BASE / 'environment.json').read_text()))
env['LEAN_PATH'] = str(OBJECTS) + ':' + env['LEAN_PATH']
public = re.findall(r'^(def|theorem|lemma)\s+([\w\u0080-\uffff]+)', SOURCE.read_text(), re.M)
names = ['Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter.' + n for _, n in public]
assert len(names) == 16, names
tracked = [SOURCE, BASE / 'environment.json', Path(__file__).resolve()]
for name in ['HalfDiskParameterMap', 'HalfDiskCollarDomain']:
    tracked += [BASE / (name + '.lean'), BASE / (name + '.olean')]
def hashes():
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in tracked}
before = hashes()
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import HalfDiskParameterGeometry\n' + ''.join('#print axioms ' + n + '\n' for n in names))
runs = []
for label, command in [
    ('whole-source', [str(LEAN), '--root=' + str(BASE), '-o', str(OBJECTS / 'HalfDiskParameterGeometry.olean'), str(SOURCE)]),
    ('all-public-axioms', [str(LEAN), '--root=' + str(EVIDENCE), str(audit)]),
]:
    result = subprocess.run(command, cwd=ROOT, env=env, text=True, capture_output=True)
    log = result.stdout + result.stderr
    (EVIDENCE / (label + '.log')).write_text(log)
    runs.append(dict(stage=label, command=command, exit_code=result.returncode, diagnostic_bytes=len(log.encode())))
    print(label, result.returncode, len(log.encode()), flush=True)
    if result.returncode:
        print(log, flush=True)
        break
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == 2 else ''
blocks = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", log, re.S)
by_name = {name: sorted(set(re.findall(r'[A-Za-z_][\w.]*', axioms))) for name, axioms in blocks}
standard = {'propext', 'Classical.choice', 'Quot.sound'}
after = hashes()
forbidden = re.findall(r'\b(?:sorry|admit|axiom|implemented_by|unsafe)\b', SOURCE.read_text())
passed = (len(runs) == 2 and all(r['exit_code'] == 0 for r in runs)
    and runs[0]['diagnostic_bytes'] == 0 and set(by_name) == set(names)
    and all(set(a) <= standard for a in by_name.values()) and before == after and not forbidden)
verification = dict(pass_=passed, source_count=1, public_count=len(names), public=public,
    all_public_queries=names, axioms_by_public=by_name, runs=runs,
    source_sha256=before[str(SOURCE.relative_to(ROOT))], before=before, after=after,
    hashes_unchanged=before == after, forbidden_tokens=forbidden,
    scope='Own source fresh official4.35 plus all16 public queries; actual frozen map and HalfDiskCollarDomain source/object caches reused; no full recursive dependency rebuild or independent peer claim.',
    toolchain=subprocess.check_output([str(LEAN), '--version'], text=True).strip())
verification['pass'] = verification.pop('pass_')
(EVIDENCE / 'verification.json').write_text(json.dumps(verification, indent=2) + '\n')
if passed:
    (BASE / 'half-disk-parameter-geometry-freeze.json').write_text(json.dumps(dict(
        status='final_author_pass_frozen', sources={str(SOURCE.relative_to(ROOT)): verification['source_sha256']},
        public_count=len(names), all_public_queries=names,
        verification=str((EVIDENCE / 'verification.json').relative_to(ROOT))), indent=2) + '\n')
print('FINAL', passed, verification['source_sha256'], flush=True)
raise SystemExit(0 if passed else 1)
