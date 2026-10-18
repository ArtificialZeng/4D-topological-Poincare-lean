from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import time
import traceback

W = Path(__file__).resolve().parent
ROOT = W.parents[3]
FORMAL = ROOT / 'stable435/formal'
CONFIG = ROOT / 'research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json'
C = json.loads(CONFIG.read_text())
EV = W / 'evidence/final'
OBJ = W / 'objects-final'
EV.mkdir(parents=True, exist_ok=True)
OBJ.mkdir(exist_ok=True)
MODS = ['ClaspSpanningDisk', 'ClaspFourIntersections', 'ClaspIntersectionSigns',
        'ClaspAmbientOrientation', 'ClaspZeroFraming', 'Audit004']
FROZEN_OBJ = W.parent / 'resume-003/objects-final'
BASE = [FROZEN_OBJ] + [Path(p) for p in C['LEAN_PATH'].split(':')]
assert Path(C['tool']) == ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
assert Path(C['cwd']) == FORMAL
assert all(not (p / (m + '.olean')).exists() for p in BASE for m in MODS)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = str(OBJ) + ':' + str(FROZEN_OBJ) + ':' + C['LEAN_PATH']
env['PATH'] = str(Path(C['tool']).parent) + ':' + env.get('PATH', '')

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def save(p, data):
    p.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')

DIRECT = [
    'Poincare4D.CircleHomologyAction',
    'Poincare4D.StandardDottedComplement',
    'Poincare4D.StandardKirbyReference',
    'Poincare4D.FiniteOuterCoordinates',
    'Poincare4D.FiniteOuterTorusTwist',
    'Poincare4D.FiniteCorrectedOuterMark',
    'Poincare4D.Freedman.Casson.FiniteCancellation.FiniteSingleCancellation',
    'Poincare4D.Freedman.Casson.FiniteCancellation.SingleKinkCancellation',
    'Poincare4D.Freedman.Casson.FiniteCancellation.ReferenceCancellation',
    'DifferentialGeometry.Topology.Attachment.Homeomorph',
]
reused = {}
for m in DIRECT:
    rel = Path(*m.split('.'))
    srcbase = ROOT / 'stable435/differential-geometry' if m.startswith('DifferentialGeometry.') else FORMAL
    src = srcbase / rel.with_suffix('.lean')
    obj = next(p / rel.with_suffix('.olean') for p in BASE if (p / rel.with_suffix('.olean')).is_file())
    reused[m] = dict(source=str(src), source_sha256=sha(src), selected_object=str(obj),
                     resolved_object=str(obj.resolve()), object_sha256=sha(obj))

frozen_baseline = json.loads((W / 'frozen-before.json').read_text())
frozen = {str(W.parent / f): h for f, h in frozen_baseline.items()}
assert all(sha(Path(f)) == h for f, h in frozen.items())
old_hashes = json.loads((W.parent / 'resume-003/source-sha256.json').read_text())
assert all(sha(W.parent / 'resume-003' / f) == h for f, h in old_hashes.items())
old_verification = json.loads((W.parent / 'resume-003/verification.json').read_text())
for m in ['SignedClaspCurve', 'SignedClaspTube', 'SignedClaspDiagram', 'SignedClaspConsumer', 'SignedClaspFraming']:
    src = W.parent / 'resume-003' / (m + '.lean')
    obj = FROZEN_OBJ / (m + '.olean')
    assert sha(obj) == old_verification['object_sha256'][m]
    reused[m] = dict(source=str(src), source_sha256=sha(src), selected_object=str(obj),
                    resolved_object=str(obj.resolve()), object_sha256=sha(obj))
tracked = [Path(__file__), CONFIG, Path(C['tool']), ROOT / 'research/sources/freedman1982.pdf']
tracked += [W / (m + '.lean') for m in MODS]
tracked += [Path(d[k]) for d in reused.values() for k in ['source', 'selected_object']]
tracked += [Path(p) for p in frozen]

def snapshot():
    return {str(p): sha(p) for p in sorted(set(tracked))}

before = snapshot()
save(EV / 'hashes-before.json', before)
save(EV / 'frozen-author-artifacts.json', frozen)
save(EV / 'direct-prerequisites.json', reused)
save(EV / 'environment.json', dict(tool=C['tool'], cwd=C['cwd'], LEAN_PATH=env['LEAN_PATH'],
    PATH_prefix=str(Path(C['tool']).parent), own_objects=str(OBJ), frozen_prerequisite_objects=str(FROZEN_OBJ),
    unused_missing_native_entries=[str(p) for p in BASE if not p.is_dir()],
    cache_scope='Own fresh objects plus exact frozen resume003 objects-final prerequisite and supplied native LEAN_PATH only; all prerequisites read-only'))
runs = []

def run(stage, args):
    start = time.monotonic()
    p = subprocess.run(args, cwd=C['cwd'], env=env, capture_output=True, text=True)
    log = p.stdout + p.stderr
    (EV / (stage + '.log')).write_text(log)
    runs.append(dict(stage=stage, command=args, exit_code=p.returncode,
                     seconds=time.monotonic()-start, diagnostic_bytes=len(log.encode())))
    save(EV / 'runs.json', runs)
    print(stage, p.returncode, len(log.encode()), flush=True)
    assert p.returncode == 0, log[-9000:]
    return log

try:
    run('lean-version', [C['tool'], '--version'])
    for m in MODS:
        source = (W / (m + '.lean')).read_text()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b', source)
        log = run(m, [C['tool'], '--root=' + str(W), str(W / (m + '.lean')),
                      '-o', str(OBJ / (m + '.olean'))])
        assert not log, log
    log = run('native-collectAxioms', [C['tool'], '--root=' + str(W), '--run', str(W / 'Audit004.lean')])
    assert 'warning:' not in log and 'error:' not in log
    loaded = {}
    declarations = []
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _, m, p = line.split('\t')
            loaded[m] = dict(selected=p, resolved=str(Path(p).resolve()))
            assert any(Path(p).is_relative_to(b) for b in [OBJ] + BASE), (m, p)
        elif line.startswith('DECL\t'):
            _, m, n, internal, private, axioms = line.split('\t')
            declarations.append(dict(module=m, name=n, internal=internal == 'true', private=private == 'true',
                axioms=[a.strip() for a in axioms.strip('[]').split(',') if a.strip()]))
        else:
            raise AssertionError('Unexpected audit output: ' + line)
    for m in MODS:
        assert Path(loaded[m]['selected']) == OBJ / (m + '.olean')
        assert any(d['module'] == m for d in declarations), m
    for m, d in reused.items():
        assert loaded[m]['resolved'] == d['resolved_object'], m
    assert any(d['module'] == 'Audit004' and d['internal'] for d in declarations)
    assert any(d['module'] == 'Audit004' and d['name'] == 'main' for d in declarations)
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    assert all(set(d['axioms']) <= allowed for d in declarations)
    after = snapshot()
    assert before == after, 'Scoped sources or prerequisite objects changed during verification'
    save(EV / 'hashes-after.json', after)
    save(EV / 'actual-loader.json', loaded)
    save(EV / 'compiled-declarations.json', declarations)
    source_hashes = {m + '.lean': sha(W / (m + '.lean')) for m in MODS}
    save(W / 'source-sha256.json', source_hashes)
    counts = {m: dict(all_compiled=sum(d['module'] == m for d in declarations),
                     generated_or_private=sum(d['module'] == m and (d['internal'] or d['private']) for d in declarations))
              for m in MODS}
    result = dict(status='verified_actual_four_intersection_certificate_intrinsic_zero_framing_pending',
        model='gpt-6-astra', model_reasoning_effort='ultra',
        bounded_geometric_producer='Exhaustive actual spanning-disk-map/frozen-parallel intersections in original S3, real derivatives, positive outward sphere chart, signed sum zero for both signs'
        ,intrinsic_zero_framing_theorem_proved=False, whitehead_component_convention='Deleted dotted component D differs from retained reference meridian R',
        claimed_whitehead_recognition=False, claimed_zero_linking=False, claimed_casson_standardness=False,
        original_poincare_theorem_complete=False, fresh_whole_sources=MODS,
        module_counts=counts, all_own_compiled_declarations=len(declarations),
        allowed_axioms=sorted(allowed), actual_axioms=sorted({a for d in declarations for a in d['axioms']}),
        source_sha256=source_hashes, object_sha256={m: sha(OBJ / (m + '.olean')) for m in MODS},
        own_targets_resolve_to_fresh_objects=True, whole_source_compile_zero_diagnostics=True,
        native_collectAxioms_pass=True, self_auditor_included=True,
        actual_loader_modules=len(loaded), scoped_hashes_unchanged=True, frozen_author_artifacts_unchanged=True,
        hash_scope='Own six Lean sources and final runner; official tool/config; primary PDF; ten direct native source/object pairs; five frozen resume003 source/object pairs; eleven resume003 artifacts; verification interval only',
        checked_direct_prerequisites=len(reused),
        cache_scope='Native accepted objects and exact frozen resume003 prerequisites reused read-only; no canonical rebuild or new audit of all canonical or frozen declarations claimed',
        evidence_dir=str(EV), environment=str(EV / 'environment.json'), runs=runs,
        recorded_utc=datetime.now(timezone.utc).isoformat())
    result['pass'] = True
    save(W / 'verification.json', result)
    print('FINAL PASS', counts, flush=True)
except Exception:
    save(W / 'verification.json', {'pass': False, 'runs': runs, 'error': traceback.format_exc(),
        'claimed_whitehead_recognition': False, 'claimed_zero_linking': False,
        'original_poincare_theorem_complete': False})
    raise
