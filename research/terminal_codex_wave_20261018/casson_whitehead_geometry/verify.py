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
ROOT = W.parents[2]
FORMAL = ROOT / 'stable435/formal'
CONFIG = ROOT / 'research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json'
C = json.loads(CONFIG.read_text())
EV = W / 'evidence/final'
OBJ = W / 'objects-final'
EV.mkdir(parents=True, exist_ok=True)
OBJ.mkdir(exist_ok=True)
MODS = ['ContractCheck', 'Audit']
BASE = [Path(p) for p in C['LEAN_PATH'].split(':')]
assert Path(C['tool']) == ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
assert Path(C['cwd']) == FORMAL
# Preserve the supplied search path exactly, including unused absent entries.
# The configured Cli build directory is absent; none of these imports uses it.
missing_native_entries = [str(p) for p in BASE if not p.is_dir()]
assert (FORMAL / '.lake/build/lib/lean').is_dir()
assert all(not (p / (m + '.olean')).exists() for p in BASE for m in MODS)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = str(OBJ) + ':' + C['LEAN_PATH']
# findSysroot in the native auditor must resolve this same official Lean.
env['PATH'] = str(Path(C['tool']).parent) + ':' + env.get('PATH', '')

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')

CHECKED_MODULES = [
    'Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient',
    'Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation',
    'Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockCover',
    'Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions',
    'Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps',
    'Poincare4D.Freedman.Casson.TreeRealization.ArbitraryChildReplacement',
    'Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPair',
    'Poincare4D.Freedman.Casson.FiniteCancellation.FiniteSingleCancellation',
    'Poincare4D.Freedman.Casson.FiniteCancellation.SingleKinkCancellation',
    'Poincare4D.Freedman.Casson.FiniteCancellation.CoreExplicitCancellation',
    'Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorHopfBand',
    'Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorSeifertSurface',
    'Poincare4D.FiniteCorrectedOuterMark',
    'Poincare4D.FiniteKinkBoundaryAtlas',
    'Poincare4D.BoundaryPeriodicLocal',
    'Poincare4D.ExplicitFiniteGeneratorTubes',
    'Poincare4D.StandardDottedComplement',
    'DifferentialGeometry.Topology.Attachment.Homeomorph',
]
reused = {}
for m in CHECKED_MODULES:
    rel = Path(*m.split('.'))
    srcbase = ROOT / 'stable435/differential-geometry' if m.startswith('DifferentialGeometry.') else FORMAL
    src = srcbase / rel.with_suffix('.lean')
    obj = next(p / rel.with_suffix('.olean') for p in BASE if (p / rel.with_suffix('.olean')).is_file())
    reused[m] = dict(source=str(src), source_sha256=sha(src), selected_object=str(obj),
                     resolved_object=str(obj.resolve()), object_sha256=sha(obj))

report_source = ROOT / 'research/parallel_codex/casson_design_realization/arbitrary_finite/NEXT_GEOMETRIC_CERTIFICATION.md'
primary = ROOT / 'research/sources/freedman1982.pdf'
tracked = [Path(__file__), CONFIG, Path(C['tool']), report_source, primary]
tracked += [W / (m + '.lean') for m in MODS]
tracked += [Path(d[k]) for d in reused.values() for k in ['source', 'selected_object']]

def snapshot():
    return {str(p): sha(p) for p in sorted(set(tracked))}

before = snapshot()
save(EV / 'hashes-before.json', before)
save(EV / 'direct-prerequisites.json', reused)
save(EV / 'environment.json', dict(tool=C['tool'], cwd=C['cwd'], LEAN_PATH=env['LEAN_PATH'],
    PATH_prefix=str(Path(C['tool']).parent), own_objects=str(OBJ),
    unused_missing_native_entries=missing_native_entries,
    cache_scope='Only own fresh objects plus the exact supplied native LEAN_PATH; accepted native dependencies reused read-only; no research prefixes added'))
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
    assert p.returncode == 0, log[-6000:]
    return log

try:
    for m in MODS:
        source = (W / (m + '.lean')).read_text()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b', source)
        log = run(m, [C['tool'], '--root=' + str(W), str(W / (m + '.lean')),
                      '-o', str(OBJ / (m + '.olean'))])
        assert not log, log
    log = run('native-collectAxioms', [C['tool'], '--root=' + str(W), '--run', str(W / 'Audit.lean')])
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
    for m, d in reused.items():
        assert loaded[m]['resolved'] == d['resolved_object'], m
    assert sum(d['module'] == 'ContractCheck' for d in declarations) == 7
    assert any(d['module'] == 'Audit' and d['internal'] for d in declarations)
    assert any(d['module'] == 'Audit' and d['name'] == 'main' for d in declarations)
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
    result = dict(pass_=True, status='verified_source_level_decision_no_geometric_producer',
        model='gpt-6-astra', model_reasoning_effort='ultra',
        mathematical_producers=0, contract_regression_checks=7,
        claimed_whitehead_recognition=False, claimed_casson_standardness=False,
        original_poincare_theorem_complete=False, fresh_whole_sources=MODS,
        module_counts=counts, all_own_compiled_declarations=len(declarations),
        allowed_axioms=sorted(allowed), actual_axioms=sorted({a for d in declarations for a in d['axioms']}),
        source_sha256=source_hashes, object_sha256={m: sha(OBJ / (m + '.olean')) for m in MODS},
        own_targets_resolve_to_fresh_objects=True, whole_source_compile_zero_diagnostics=True,
        native_collectAxioms_pass=True, self_auditor_included=True,
        actual_loader_modules=len(loaded), scoped_hashes_unchanged=True,
        hash_scope='Own Lean sources, runner, official tool/config, primary PDF, proposed certification report, and 18 direct accepted source/object pairs; verification interval only',
        checked_direct_prerequisites=len(reused),
        cache_scope='Accepted native objects reused read-only; no canonical rebuild or new audit of all canonical declarations claimed',
        evidence_dir=str(EV), environment=str(EV / 'environment.json'), runs=runs,
        recorded_utc=datetime.now(timezone.utc).isoformat())
    result['pass'] = result.pop('pass_')
    save(W / 'verification.json', result)
    print('FINAL PASS', counts, flush=True)
except Exception:
    save(W / 'verification.json', {'pass': False, 'runs': runs, 'error': traceback.format_exc(),
        'mathematical_producers': 0, 'original_poincare_theorem_complete': False})
    raise
