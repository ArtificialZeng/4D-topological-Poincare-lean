"""Independent fresh official435 check of two frozen non-reviewer sources."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess

REVIEW = Path(__file__).resolve().parent
WORK = REVIEW.parent
ROOT = WORK.parents[1]
EV = REVIEW / 'evidence'
OBJ = EV / 'objects'
OBJ.mkdir(parents=True, exist_ok=True)
assert not any(OBJ.iterdir()), 'Independent object directory must start empty.'
names = ['LocalBoundaryLift', 'EuclideanDiskStartData']
sources = [WORK / (name + '.lean') for name in names]
freezes = [WORK / (name + '-source-freeze.json') for name in names]
expected = {
    'LocalBoundaryLift': ['Poincare4D.WhitneyExit.LocalBoundaryLift.' + n for n in
                         ['exists_global_real_parameter', 'exists_local_boundary_lift']],
    'EuclideanDiskStartData': ['Poincare4D.WhitneyExit.' + n for n in
        ['tangentPlane_eq_range', 'disjoint_tangent_of_difference_injective',
         'exists_euclidean_start_data']]}
base = WORK / 'euclidean-start-environment.json'
mathbase = ROOT / 'research/mathlib_foundations/environment.json'
oldpaths = json.loads(base.read_text())['LEAN_PATH'].split(os.pathsep)
excluded = [p for p in oldpaths if any((Path(p) / (n + '.olean')).exists() for n in names)]
paths = [p for p in oldpaths if p and p not in excluded]
assert str(WORK) not in paths
assert not any((Path(p) / (n + '.olean')).exists() for p in paths for n in names)
purepaths = [p for p in json.loads(mathbase.read_text())['LEAN_PATH'].split(os.pathsep)
             if p and '/research/' not in p and 'differential-geometry' not in p]
assert all('/formal/.lake/build' not in p for p in purepaths)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = os.pathsep.join([str(OBJ)] + paths)
pure = env.copy()
pure['LEAN_PATH'] = os.pathsep.join([str(OBJ)] + purepaths)
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
audit = EV / 'AxiomAudit.lean'
queries = sum([expected[n] for n in names], [])
audit.write_text('import LocalBoundaryLift\nimport EuclideanDiskStartData\n\n' +
                 ''.join('#print axioms ' + q + '\n' for q in queries))
effective = EV / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'LocalBoundaryLift_LEAN_PATH': pure['LEAN_PATH'],
    'excluded_author_fallback_directories': excluded,
    'no_author_own_objects': True}, indent=2) + '\n')
tracked = sources + freezes + [base, mathbase, Path(__file__).resolve(), audit,
                               effective, lean]
prerequisites = []
for name, source in [
    ('ActualEndpointClearing', ROOT / 'research/core_reembedding/ActualEndpointClearing.lean'),
    ('WhitneyGeneralPosition', ROOT / 'research/core_reembedding/WhitneyGeneralPosition.lean'),
    ('FiniteActualDiskClearing', ROOT / 'research/core_reembedding/FiniteActualDiskClearing.lean'),
    ('EndpointTangentRange', ROOT / 'research/ordinary_endpoint_source/EndpointTangentRange.lean')]:
    obj = next(Path(p) / (name + '.olean') for p in paths
               if (Path(p) / (name + '.olean')).exists())
    tracked += [source, obj]
    prerequisites.append({'module': name, 'source': str(source.relative_to(ROOT)),
                          'object': str(obj.relative_to(ROOT))})
mathlib = ROOT / 'stable435/formal/.lake/packages/mathlib'
for module in [
    'Mathlib.Analysis.Calculus.BumpFunction.InnerProduct',
    'Mathlib.Analysis.Complex.RealDeriv',
    'Mathlib.Geometry.Manifold.ImmersionDiff',
    'Mathlib.Geometry.Manifold.MFDeriv.NormedSpace',
    'Mathlib.Tactic', 'Mathlib.Analysis.Calculus.ContDiff.Defs']:
    tracked += [mathlib / (module.replace('.', '/') + '.lean'),
                mathlib / '.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')]

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def hashes():
    return {str(p.relative_to(ROOT)): sha(p) for p in tracked}

inventory = {}
for source, freeze in zip(sources, freezes):
    manifest = json.loads(freeze.read_text())
    assert manifest['sources'][str(source.relative_to(ROOT))] == sha(source)
    body = re.sub(r'/\-.*?\-/', '', source.read_text(), flags=re.S)
    found = re.findall(r'^\s*(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)', body, re.M)
    assert found == [q.split('.')[-1] for q in expected[source.stem]]
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    assert not re.findall(r'^\s*private\s+', body, re.M)
    inventory[str(source.relative_to(ROOT))] = found
(EV / 'public-inventory.json').write_text(json.dumps(inventory, indent=2) + '\n')
before = hashes()
(EV / 'hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
runs = []
for label, source, useenv in [(names[0], sources[0], pure),
                              (names[1], sources[1], env),
                              ('all-public-axioms', audit, env)]:
    cmd = [str(lean), '--root=' + str(source.parent), str(source)]
    if source in sources:
        cmd += ['-o', str(OBJ / (source.stem + '.olean'))]
    p = subprocess.run(cmd, cwd=ROOT / 'stable435/formal', env=useenv,
                       capture_output=True, text=True)
    out = p.stdout + p.stderr
    (EV / (label + '.log')).write_text(out)
    runs.append({'stage': label, 'command': cmd, 'exit_code': p.returncode,
                 'diagnostic_bytes': len(out.encode()), 'warnings': out.count('warning:')})
    print(label, p.returncode, len(out.encode()), flush=True)
    if p.returncode:
        print(out, flush=True)
        break
after = hashes()
(EV / 'hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
ap = EV / 'all-public-axioms.log'
text = ap.read_text() if ap.exists() else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", text, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',
    text) for a in group.split(',') if a.strip()})
passed = (len(runs) == 3 and all(r['exit_code'] == r['warnings'] == 0 for r in runs)
          and all(r['diagnostic_bytes'] == 0 for r in runs[:2])
          and reported == queries and set(axioms) <= {'Classical.choice', 'Quot.sound', 'propext'}
          and before == after)
v = {'pass': passed, 'source_count': 2,
     'sources': {str(p.relative_to(ROOT)): sha(p) for p in sources},
     'all_public_queries': queries, 'public_count': len(queries), 'axioms': axioms,
     'runs': runs, 'hashes_unchanged': before == after,
     'tracked_hash_count': len(before), 'forbidden_tokens': [],
     'author_own_objects_excluded': True, 'cached_prerequisites': prerequisites,
     'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip(),
     'scope': 'Independent complete frozen two-source review/fresh compilation/all5 public declarations. LocalBoundaryLift additionally compiled in strict Mathlib-only environment. Explicit direct sources/objects/config/toolchain tracked; cached historical dependencies reused, not full transitive-source rebuild.',
     'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV / 'verification.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps({k: v[k] for k in ['pass', 'sources', 'public_count', 'axioms',
                                  'tracked_hash_count', 'hashes_unchanged']}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
