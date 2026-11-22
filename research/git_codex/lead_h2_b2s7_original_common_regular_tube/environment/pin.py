#!/usr/bin/env python3
"""Bind selected supplier modules to their actual sources and successful receipts."""
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
worktree = root.parents[2]
worktrees = worktree.parent
config = json.loads((root / 'environment/environment.json').read_text())
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
codex = worktrees / 'codex/research/git_codex'
original = codex / 'lead_h2_b2_spike'
native = codex / 'native_relative_critical_swap'
normal = codex / 'native_normal_chart_interior'
orbit = root.parent / 'lead_h2_b2s7_protected_collar_obstruction'
escape = root.parent / 'lead_h2_b2s7_original_crossing_escape'
swept = root.parent / 'lead_h2_b2s7_original_swept_clearance'
two = root.parent / 'lead_h2_b2s7_original_two_chart_localization'
lower_tube = root.parent / 'lead_h2_b2s7_original_lower_model_tube'
lower = root.parent / 'lead_h2_b2s7_original_lower_normal_potential'
upper = worktrees / 'codex-3/research/git_codex/lead_h2_b2s7_original_upper_model_lift'
primary = Path(config['lean']).parents[3]
dg = primary / 'stable435/differential-geometry'
uniqueness = primary / 'research/terminal_codex_wave_20261018/proper_joint_handles/resume-004'
peer = primary / 'research/parallel_codex/proper_morse_handle_charts_peer_review/evidence'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(repo, commit, name):
    return subprocess.check_output(['git', '-C', str(repo), 'show', commit + ':' + str(name)])

def bind(module, source, receipt, repo=None, commit=None, rel=None, hashes=None):
    record = json.loads(receipt.read_text())
    if isinstance(record, list):
        record = next(row for row in record if row['stage'] == module)
        assert hashes is not None
        record['source_sha256'] = json.loads(hashes.read_text())[str(source.relative_to(primary))]
    path = Path(*module.split('.')).with_suffix('.olean')
    resolved = next(base / path for base in paths if (base / path).is_file())
    author_obj = Path(record.get('olean_path', record['command'][-1]))
    assert record['exit_code'] == 0 and record.get('watchdog_kill') is None, receipt
    assert record['source_sha256'] == digest(source), source
    assert record.get('source_sha256_after', digest(source)) == digest(source), receipt
    if 'source_snapshot' in record:
        assert digest(Path(record['source_snapshot'])) == record['source_sha256'], receipt
        assert record['source_snapshot_sha256'] == record['source_sha256'], receipt
    assert digest(resolved) == digest(author_obj) == record.get('olean_sha256', digest(author_obj)), resolved
    if repo is not None:
        assert digest(source) == sha_bytes(git_blob(repo, commit, rel)), source
    return {
        'module': module, 'source': str(source), 'source_sha256': digest(source),
        'object': str(resolved), 'olean_sha256': digest(resolved),
        'author_object': str(author_obj), 'receipt': str(receipt),
        'receipt_sha256': digest(receipt), 'commit': commit, 'commit_path': str(rel) if rel else None,
        **({'source_hash_manifest': str(hashes), 'source_hash_manifest_sha256': digest(hashes)} if hashes else {}),
    }

def project(module, author, receipt, commit, prefix='source'):
    path = Path(prefix) / (module + '.lean')
    return bind(module, author / path, author / 'build' / receipt, worktree, commit,
        author.relative_to(author.parents[2]) / path)

original_commit = '1cca3d4883e41301dd4d890642d01b614a230ac2'
orbit_commit = 'a1f5945c92ced74efbe770326e8b355c62318691'
escape_commit = 'e15e164172b326964040b6e3c71baebfd9034820'
native_commit = '4852636ff04237b0797f7ca9b058712eaa1f99bf'
lower_commit = '601130a9e8e4501d3779fee487696a7165e3798a'
lower_tube_commit = 'f82e31e8d1f52efe007c67e4da5a6ab45b454800'
upper_tube_commit = 'dc17c55f7325fd7f91f8fd28e44a0ba2119855d3'
swept_commit = '96eddfbcc6'
two_commit = '1420ac19a2'
normal_commit = 'ed0c88d929700f9172c6018cd8cbfc4e0dd72c1c'
baseline = '611ef5cffea2c42b666ac9d690cf3b0d47e70126'
dg_commit = 'fd2f07fba4c6c102ba626c59153ad98da8f0d442'

def dg_source(module):
    return Path(*module.split('.')).with_suffix('.lean')

model_field = 'DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField'
gradient = 'DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike'
strip = 'DifferentialGeometry.Topology.Morse.Strip.StripFlow'
transport = 'DifferentialGeometry.Topology.Morse.ModelTransport'
flow_unique = 'NativeFlowUniqueness'
ref = dg / 'DifferentialGeometry/Topology/Morse/Cancellation/Crossing/CrossFieldBand.lean'
assert digest(ref) == sha_bytes(git_blob(dg, dg_commit, ref.relative_to(dg)))
result = [
    project('B2SData', original, 'B2SData-003.json', original_commit),
    project('B2SStatements', original, 'B2SStatements-001.json', original_commit),
    project('B2SCollarCrossingOrbit', orbit, 'B2SCollarCrossingOrbit-003.json', orbit_commit),
    project('B2SCrossingNoReturn', escape, 'B2SCrossingNoReturn-003.json', escape_commit),
    project('B2SCrossingEscape', escape, 'B2SCrossingEscape-004.json', escape_commit),
    project('B2SCrossingEscapeConsumer', escape, 'B2SCrossingEscapeConsumer-002.json', escape_commit),
    project('B2SLowerPotentialTarget', lower, 'B2SLowerPotentialTarget-003.json', lower_commit),
    project('B2SLowerTail', lower, 'B2SLowerTail-004.json', lower_commit),
    project('B2SLowerPotential', lower, 'B2SLowerPotential-003.json', lower_commit),
    project('B2SLowerPotentialConsumer', lower, 'B2SLowerPotentialConsumer-003.json', lower_commit),
    project('NativeRegularFlowDomain', native, 'NativeRegularFlowDomain-003.json', native_commit, ''),
    project('NativeGradientRegularTransport', native, 'NativeGradientRegularTransport-005.json', native_commit, ''),
    project('NativeRelativeGradientFlow', native, 'NativeRelativeGradientFlow-002.json', native_commit, ''),
    project('NativeGradientFlowLaws', native, 'NativeGradientFlowLaws-003.json', native_commit, ''),
    project('NativeFlowChartCalculus', native, 'NativeFlowChartCalculus-001.json', native_commit, ''),
    project('NativeModelFlowConfinement', native, 'NativeModelFlowConfinement-002.json', native_commit, ''),
    project('NativeFieldModelTransport', native, 'NativeFieldModelTransport-004.json', native_commit, ''),
    project('NativeNormalChartInterior', normal, 'NativeNormalChartInterior-001.json', normal_commit),
    bind(flow_unique, uniqueness / (flow_unique + '.lean'), uniqueness / 'logs/NativeFlowUniqueness.json',
        worktree, baseline, (uniqueness / (flow_unique + '.lean')).relative_to(primary)),
    bind(model_field, native / 'reference_compat' / dg_source(model_field),
        native / 'build/Reference-ModelField-Compat.json'),
    bind(gradient, dg / dg_source(gradient), native / 'build/Reference-GradientLike-Compat.json',
        dg, dg_commit, dg_source(gradient)),
    bind(strip, dg / dg_source(strip), native / 'build/Reference-StripFlow.json',
        dg, dg_commit, dg_source(strip)),
    bind(transport, primary / 'research/parallel_codex/proper_morse_handle_charts/ported' / dg_source(transport),
        peer / 'runs.json', hashes=peer / 'hashes-after.json'),
]
lower_modules = {
    'B2SLowerModelLift': '003', 'B2SOriginalLowerModelLift': '001',
    'B2SOriginalLowerModelCoordinates': '001', 'B2SOriginalLowerModelOverlap': '002',
    'B2SOriginalLowerModelSection': '002', 'B2SOriginalLowerModelTube': '003',
}
result.extend(project(name, lower_tube, f'{name}-{attempt}.json', lower_tube_commit)
              for name, attempt in lower_modules.items())

upper_modules = [
    'B2SUpperModelLift', 'B2SOriginalUpperModelLift', 'B2SOriginalUpperModelCoordinates',
    'B2SOriginalUpperModelSection', 'B2SOriginalUpperModelGlue',
    'B2SOriginalUpperModelSupplier', 'B2SOriginalUpperModelRegularValue',
]
result.extend(project(name, upper, f'{name}-001.json', upper_tube_commit)
              for name in upper_modules)
result.extend([
    project('B2SSweptClearanceTarget', swept, 'B2SSweptClearanceTarget-001.json', swept_commit),
    project('B2SSweptClearance', swept, 'B2SSweptClearance-002.json', swept_commit),
    project('B2STwoChartTarget', two, 'B2STwoChartTarget-003.json', two_commit),
])
overlay_manifest = upper / 'environment/ORIGINAL-BINDINGS.json'
for row in json.loads(overlay_manifest.read_text())['shared_dg_bindings']:
    if row['module'].endswith('.NegDual'):
        result.append(bind(row['module'], Path(row['source']), Path(row['receipt']),
                           dg, dg_commit, dg_source(row['module'])))
        break
else:
    raise AssertionError('Missing NegDual provenance')

print(json.dumps({'suppliers': result, 'reference': {
    'source': str(ref), 'source_sha256': digest(ref), 'commit': dg_commit}}, indent=2))
