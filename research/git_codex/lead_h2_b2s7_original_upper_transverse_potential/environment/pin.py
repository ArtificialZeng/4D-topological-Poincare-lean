from pathlib import Path
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parent.parent
prior = root.parent / 'lead_h2_b2s7_original_upper_model_lift'
author = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap')
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):
    return json.loads(p.read_text())
def write(p, value):
    p.write_text(json.dumps(value, indent=2) + '\n')

cfg = read(prior / 'environment/environment.json')
cfg['LEAN_PATH'] = str(root / 'objects') + ':' + cfg['LEAN_PATH']
write(root / 'environment/environment.json', cfg)
manifest = read(prior / 'environment/ORIGINAL-BINDINGS.json')
old = prior / 'environment/ORIGINAL-BINDINGS.json'
for name in ('environment.json', 'ORIGINAL-BINDINGS.json', 'NATIVE-DEPENDENCIES.json'):
    path = prior / 'environment' / name
    manifest['author_environments'].append(dict(path=str(path), sha256=sha(path)))
seen = {x['module'] for x in manifest['bindings'] + manifest['shared_dg_bindings']}
for b in read(prior / 'environment/NATIVE-DEPENDENCIES.json'):
    if b['module'] in seen:
        continue
    if '.' in b['module']:
        manifest['shared_dg_bindings'].append(b)
    else:
        manifest['bindings'].append(b)
for receipt in sorted((prior / 'build').glob('B2S*-001.json')):
    r = read(receipt)
    name = r['module']
    source = prior / 'source' / (name + '.lean')
    obj = prior / 'objects' / (name + '.olean')
    snap = Path(r['source_snapshot'])
    assert r['exit_code'] == 0 and r['command'][0] == cfg['lean']
    assert r['original_bindings_sha256'] == sha(old)
    assert r['source_sha256'] == sha(source) == sha(snap) and r['olean_sha256'] == sha(obj)
    revision = 'c41572b96bc39bfa6541308f5dd2f71e81355f67'
    rel = source.relative_to(root.parents[2])
    assert subprocess.check_output(['git', '-C', str(root.parents[2]), 'show', f'{revision}:{rel}']) == source.read_bytes()
    manifest['bindings'].append(dict(module=name, source=str(source), source_sha256=sha(source),
        source_snapshot=str(snap), source_snapshot_sha256=sha(snap), receipt=str(receipt),
        receipt_sha256=sha(receipt), olean=str(obj), resolved_olean=str(obj.resolve()), olean_sha256=sha(obj)))
for name, number in [('NativeModelFlowConfinement', 2), ('NativeModelFlowExits', 1)]:
    source = author / (name + '.lean')
    receipt = author / 'build' / f'{name}-{number:03d}.json'
    obj = Path(cfg['LEAN_PATH'].split(':')[-1]) / (name + '.olean')
    r = read(receipt)
    assert r['exit_code'] == 0 and r['source_sha256'] == r['source_sha256_after'] == sha(source)
    assert r['command'][0] == cfg['lean'] and str(source) in r['command'] and r['command'][-1] == str(obj.resolve())
    manifest['bindings'].append(dict(module=name, source=str(source), source_sha256=sha(source),
        receipt=str(receipt), receipt_sha256=sha(receipt), olean=str(obj),
        resolved_olean=str(obj.resolve()), olean_sha256=sha(obj)))
ref = Path(manifest['euclidean_port']['source'])
for source in (ref, ref.with_name('CrossFieldBand.lean')):
    dg = ref.parents[5]
    rel = source.relative_to(dg)
    commit = manifest['euclidean_port']['commit']
    assert subprocess.check_output(['git', '-C', str(dg), 'show', f'{commit}:{rel}']) == source.read_bytes()
    manifest['author_environments'].append(dict(path=str(source), sha256=sha(source)))
write(root / 'environment/ORIGINAL-BINDINGS.json', manifest)
