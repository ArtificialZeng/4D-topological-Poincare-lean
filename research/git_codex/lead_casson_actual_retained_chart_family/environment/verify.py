"""Verify the exact scoped official builds and the pinned original suppliers."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

scope = Path(__file__).resolve().parents[1]
workspace = scope.parents[2]
config = scope / 'environment/environment.json'
roots = [Path(p) for p in json.loads(config.read_text())['LEAN_PATH'].split(':')]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def sha(path):
    return digest(path.read_bytes())

def load_receipt(package, module):
    artifact = sorted((package / 'build').glob(module + '-[0-9][0-9][0-9].json'))[-1]
    return artifact, json.loads(artifact.read_text())

def verify_controlled(path, receipt):
    assert receipt['exit_code'] == 0 and receipt['guard'] is None, path
    assert 0 < receipt['peak_rss_bytes'] < 8 * 1024**3, path
    assert receipt['elapsed_seconds'] <= 240 and receipt['live_rss_samples'] > 0, path
    assert '-DmaxHeartbeats=8000000' in receipt['command'], path

sources = sorted((scope / 'source').glob('*.lean'))
assert len(sources) == 4
for source in sources:
    module = source.stem
    path, manifest = load_receipt(scope, module)
    verify_controlled(path, manifest)
    snapshot = path.with_suffix('.source.lean.txt')
    log = path.with_suffix('.log')
    obj = scope / 'objects' / (module + '.olean')
    assert sha(source) == sha(snapshot) == manifest['source_sha256'] == manifest['source_sha256_after']
    assert sha(log) == manifest['log_sha256'] and sha(obj) == manifest['olean_sha256']
    assert not re.search(r'\bwarning:', log.read_text()), log
    if sha(config) != manifest['environment_sha256']:
        archived = config.parent / 'archive' / (manifest['environment_sha256'] + '.json')
        assert sha(archived) == manifest['environment_sha256']
    body = re.sub(r'/-(?s:.*?)-/|--[^\n]*|"(?:\\.|[^"\\])*"', '', source.read_text())
    assert not re.search(r'\b(sorry|admit|sorryAx|unsafe|axiom)\b', body), source
    print('OFFICIAL_SOURCE_BINDING', path.name, module, sha(source), sha(obj))

pins = {
    'ActualExplicitDefining': '6a1aecb656',
    'ActualStableChartTransport': '6a1aecb656',
    'ActualStableStageCompat': '6a1aecb656',
    'ActualRetainedQuotient': '588b68c545',
    'ActualRetainedStableBoundary': '588b68c545',
    'CorrectedQuotient': 'b1c3ac342a',
    'CorrectedCarrier': 'b1c3ac342a',
}
bound = []
for module, commit in pins.items():
    relobj = module + '.olean'
    selected = next(root / relobj for root in roots if (root / relobj).is_file())
    obj = selected.resolve()
    package = obj.parent.parent
    path, manifest = load_receipt(package, module)
    source = package / 'source' / (module + '.lean')
    relsource = Path('research/git_codex') / package.name / 'source' / source.name
    ref = subprocess.check_output(['git', 'show', f'{commit}:{relsource}'], cwd=workspace)
    assert manifest['exit_code'] == 0
    assert sha(obj) == manifest['olean_sha256']
    assert digest(ref) == sha(source) == manifest['source_sha256'] == manifest['source_sha256_after']
    bound.append(dict(module=module, git=commit, source=str(relsource), source_sha256=sha(source),
                      object_path=str(selected), olean_sha256=sha(obj), receipt=str(path), receipt_sha256=sha(path)))
    print('PINNED_SUPPLIER', module, commit, sha(source), sha(obj))
log = scope / 'build/ActualRetainedBoundaryAudit-001.log'
assert 'ActualRetainedBoundaryAudit PASS owned=33 closure=85573 axioms=[Quot.sound, Classical.choice, propext]' in log.read_text()
(scope / 'environment/supplier-bindings.json').write_text(json.dumps(bound, indent=2) + '\n')
