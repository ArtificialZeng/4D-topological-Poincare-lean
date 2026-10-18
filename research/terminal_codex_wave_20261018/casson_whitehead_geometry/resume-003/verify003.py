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
MODS = ['SignedClaspCurve', 'SignedClaspTube', 'SignedClaspDiagram',
        'SignedClaspConsumer', 'SignedClaspFraming', 'Audit003']
BASE = [Path(p) for p in C['LEAN_PATH'].split(':')]
assert Path(C['tool']) == ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
assert Path(C['cwd']) == FORMAL
assert all(not (p / (m + '.olean')).exists() for p in BASE for m in MODS)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = str(OBJ) + ':' + C['LEAN_PATH']
env['PATH'] = str(Path(C['tool']).parent) + ':' + env.get('PATH', '')

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def save(p, data):
    p.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')

DIRECT = [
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

FROZEN_NAMES = ['ContractCheck.lean', 'Audit.lean', 'verify.py', 'DECISION.md',
                'HANDOFF.md', 'progress.json', 'verification.json', 'source-sha256.json']
frozen = {str(W.parent / f): sha(W.parent / f) for f in FROZEN_NAMES}
old_hashes = json.loads((W.parent / 'source-sha256.json').read_text())
assert all(sha(W.parent / f) == h for f, h in old_hashes.items())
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
    PATH_prefix=str(Path(C['tool']).parent), own_objects=str(OBJ),
    unused_missing_native_entries=[str(p) for p in BASE if not p.is_dir()],
    cache_scope='Own fresh objects plus exact supplied native LEAN_PATH only; accepted dependencies read-only; no research object prefixes'))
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
    log = run('native-collectAxioms', [C['tool'], '--root=' + str(W), '--run', str(W / 'Audit003.lean')])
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
    assert any(d['module'] == 'Audit003' and d['internal'] for d in declarations)
    assert any(d['module'] == 'Audit003' and d['name'] == 'main' for d in declarations)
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
    result = dict(status='verified_independent_signed_annular_clasp_model_recognition_and_zero_linking_pending',
        model='gpt-6-astra', model_reasoning_effort='ultra',
        bounded_geometric_producer='Independent explicit signed embedded solid torus in the original K, with complete corrected parameter formulas and embedded disjoint parallel',
        claimed_whitehead_recognition=False, claimed_zero_linking=False, claimed_casson_standardness=False,
        original_poincare_theorem_complete=False, fresh_whole_sources=MODS,
        module_counts=counts, all_own_compiled_declarations=len(declarations),
        allowed_axioms=sorted(allowed), actual_axioms=sorted({a for d in declarations for a in d['axioms']}),
        source_sha256=source_hashes, object_sha256={m: sha(OBJ / (m + '.olean')) for m in MODS},
        own_targets_resolve_to_fresh_objects=True, whole_source_compile_zero_diagnostics=True,
        native_collectAxioms_pass=True, self_auditor_included=True,
        actual_loader_modules=len(loaded), scoped_hashes_unchanged=True, frozen_author_artifacts_unchanged=True,
        hash_scope='Own six Lean sources and final runner; official tool/config; primary PDF; nine direct accepted source/object pairs; eight frozen author artifacts; verification interval only',
        checked_direct_prerequisites=len(reused),
        cache_scope='Accepted native objects reused read-only; no canonical rebuild or new audit of every canonical declaration claimed',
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
