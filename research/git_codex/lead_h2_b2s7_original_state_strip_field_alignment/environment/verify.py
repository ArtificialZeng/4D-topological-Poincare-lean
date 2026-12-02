#!/usr/bin/env python3
"""Verify the official objects, source snapshots, and original supplier paths."""
from datetime import datetime
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from build import config, config_path, digest, root, verify_bindings

modules = (
    'B2SOriginalFieldSplice', 'B2SOriginalStripAlignment', 'B2SOriginalAlignmentRates',
    'B2SOriginalCalibratedStateSplice', 'B2SOriginalTransitDescent',
    'B2SOriginalAlignedCancellation', 'B2SOriginalEndpointFieldGerm', 'B2SOriginalFieldAlignmentAudit',
)

def load(path):
    return json.loads(path.read_text())

verify_bindings()
manifest = root / 'environment/ORIGINAL-BINDINGS.json'
search = [Path(p) for p in config['LEAN_PATH'].split(':')]

central_manifest=Path('/Users/zeng/Lean4D-worktrees/integration/research/git_codex/lead_h2_b2s7_original_central_lyapunov_gap/environment/supplier-bindings.json')
central_suppliers=load(central_manifest)['suppliers']
for supplier in central_suppliers:
    relative=Path(*supplier['module'].split('.')).with_suffix('.olean')
    candidates=[path/relative for path in search if (path/relative).is_file()]
    assert candidates == [Path(supplier['selected_object'])], supplier['module']
    assert digest(candidates[0])==supplier['olean_sha256']
    assert digest(Path(supplier['source']))==supplier['source_sha256']
    if 'receipt' in supplier:
        assert digest(Path(supplier['receipt']))==supplier['receipt_sha256']
print(f'Central manifest checked against local path: {len(central_suppliers)} suppliers')


integration = root.parents[2].parent / 'integration'
for binding in load(manifest)['bindings']:
    if 'commit' not in binding:
        continue
    module = binding['module']
    commit = binding['commit']
    source = Path(binding['source'])
    accepted = subprocess.check_output(['git','-C',str(integration),'show',f"{commit}:{binding['commit_path']}"])
    assert source.read_bytes() == accepted
    receipt = load(Path(binding['receipt']))
    assert receipt['exit_code'] == 0 and receipt['watchdog_kill'] is None and not receipt.get('probe', False)
    duration = (datetime.fromisoformat(receipt['finished_at'])
                - datetime.fromisoformat(receipt['started_at'])).total_seconds()
    assert 0 < receipt['peak_rss_kb'] <= 8 * 1024 * 1024 and 0 < duration <= 240
    assert receipt['command'][:5] == [config['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','-M','8192']
    assert receipt['source_sha256'] == receipt['source_sha256_after'] == binding['source_sha256']
    assert Path(receipt['olean_path']).resolve() == Path(binding['olean']).resolve()
    assert receipt['olean_sha256'] == binding['olean_sha256']
    assert digest(Path(receipt['log_path'])) == receipt['log_sha256']
    print(f'{commit} {module} {binding["receipt"]} {binding["source_sha256"]}')

bindings = {b['module']: b for b in load(manifest)['bindings']}
for module in ('B2SData', 'B2SStatements', 'B2SSweptClearanceTarget',
               'B2SSweptClearance', 'B2SSweptCalibration', 'B2SSweptCalibrationConsumer'):
    binding = bindings[module]
    src = Path(binding['source'])
    commit = '1cca3d4883' if module in ('B2SData','B2SStatements') else '96eddfbcc6'
    rel = src.relative_to(src.parents[4])
    accepted = subprocess.check_output(['git','-C',str(integration),'show',f'{commit}:{rel}'])
    assert src.read_bytes() == accepted, module
    print(f'{commit} {module} {binding["receipt"]} {binding["source_sha256"]}')

native_modules = ('NativeCancelInterpolation', 'NativeCancelTimeCalculus',
    'NativeRelativeCancelScalar', 'NativeRelativeCancelTransit', 'NativeCancelFieldAssembly',
    'NativeCancelInteriorBadSet', 'NativeCancelChosenTransit')
for module in native_modules:
    candidates = [p / f'{module}.olean' for p in search if (p / f'{module}.olean').is_file()]
    assert len(candidates) == 1, (module, candidates)
    selected = candidates[0]
    obj = selected.resolve()
    owner = obj.parent.parent
    source = owner / 'source' / f'{module}.lean'
    records = sorted((owner / 'build').glob(f'{module}-*.json'), reverse=True)
    for receipt_path in records:
        receipt = load(receipt_path)
        if (receipt['exit_code'] == 0 and receipt['source_sha256'] == digest(source)
                and receipt.get('olean_sha256') == digest(obj)):
            break
    else:
        raise ValueError(f'No source/object official receipt for {module}')
    assert receipt['source_sha256_after'] == receipt['source_sha256']
    assert not receipt.get('timed_out', False) and not receipt.get('probe', False)
    assert Path(receipt['olean_path']).resolve() == obj
    assert receipt['command'][0] == config['lean']
    if 'source_snapshot' in receipt:
        assert digest(Path(receipt['source_snapshot'])) == receipt['source_sha256']
    assert digest(Path(receipt['log_path'])) == receipt['log_sha256']
    print(f'{module} {selected} -> {obj} {receipt_path} {receipt["source_sha256"]}')

lower_reference=load(manifest)['lower_piece_reference']
ref=Path(lower_reference['path'])
assert digest(ref)==lower_reference['sha256']
blob=subprocess.check_output(['git','-C',str(ref.parents[5]),'show',
    f"{lower_reference['commit']}:{lower_reference['commit_path']}"])
assert blob==ref.read_bytes()
print(f"{lower_reference['commit']} {ref.name} {lower_reference['sha256']}")

for reference in load(manifest)['ascent_reference']:
    upstream = Path(reference['source'])
    assert digest(upstream) == reference['sha256']
    git_dir = upstream.parents[4]
    accepted = subprocess.check_output(
        ['git','-C',str(git_dir),'show',f"{reference['commit']}:{reference['commit_path']}"])
    assert upstream.read_bytes() == accepted
    if 'local_source' in reference:
        local = Path(reference['local_source'])
        assert digest(local) == reference['local_sha256']
        before = upstream.read_text()
        after = local.read_text().replace(
            "\n          fderiv ℝ a y w = a y ∧ fderiv ℝ b y w = -b y ∧", "", 1
        ).replace("  refine ⟨w, hwN, hwa, hwb, ?_, ?_⟩", "  refine ⟨w, hwN, ?_, ?_⟩", 1)
        assert before == after
    print(f"{reference['commit']} {upstream.name} {reference['sha256']}")

for item in load(manifest)['renamed_upper']:
    original = Path(item['source'])
    local = Path(item['local_source'])
    projected = original.read_text().replace('import B2SOriginalUpperRay', 'import B2SProfileUpperRay').replace(
        'crossing_height_strictAnti', 'upper_crossing_height_strictAnti')
    assert local.read_text() == projected and digest(local) == item['local_source_sha256']
    assert not any((p / (item['module'] + '.olean')).is_file() for p in search)
    print(f"{item['module']} -> {item['local_module']} {item['source_sha256']} {item['local_source_sha256']}")

port = load(manifest)['euclidean_port']
upstream = Path(port['source'])
local = Path(port['local_source'])
assert digest(upstream) == port['source_sha256'] and digest(local) == port['local_source_sha256']
body = b''.join(upstream.read_bytes().splitlines(keepends=True)[port['first_line']-1:port['last_line']])
assert body in local.read_bytes()

version = subprocess.check_output([config['lean'], '--version'], text=True).strip()
assert '4.35.0' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
print(version)
print('environment', digest(config_path))
print('original bindings', digest(manifest))
for module in modules:
    attempts = sorted((root / 'build').glob(f'{module}-*.json'))
    assert 1 <= len(attempts) <= 3
    r = load(attempts[-1])
    source = root / 'source' / f'{module}.lean'
    assert r['exit_code'] == 0 and r['watchdog_kill'] is None and not r['probe']
    assert r['source_sha256'] == r['source_sha256_after'] == digest(source)
    assert digest(Path(r['source_snapshot'])) == r['source_sha256']
    assert digest(Path(r['log_path'])) == r['log_sha256']
    assert r['build_script_sha256'] == digest(root / 'environment/build.py')
    assert r['environment_sha256'] == digest(config_path)
    assert r['original_bindings_sha256'] == digest(manifest)
    assert 0 < r['peak_rss_kb'] <= 8 * 1024 * 1024 and r['elapsed_seconds'] <= 240
    assert r['command'][1:5] == ['-DautoImplicit=false', '-DmaxHeartbeats=8000000', '-M', '8192']
    obj = root / 'objects' / f'{module}.olean'
    assert [p / obj.name for p in search if (p / obj.name).is_file()] == [obj]
    assert digest(obj) == r['olean_sha256'] and Path(r['olean_path']) == obj
    probes = sorted((root / 'dev/runs').glob(f'{module}-*.json'))
    matches = []
    for probe in probes:
        pr = load(probe)
        if (pr['exit_code'] == 0 and pr['source_sha256'] == r['source_sha256']
                and pr['original_bindings_sha256'] == r['original_bindings_sha256']
                and pr['environment_sha256'] == r['environment_sha256']):
            assert pr['probe'] and Path(pr['source_snapshot']).read_bytes() == source.read_bytes()
            assert pr['original_bindings_sha256'] == r['original_bindings_sha256']
            assert pr['environment_sha256'] == r['environment_sha256']
            matches.append(probe.name)
    assert matches
    print(f'{module}: {attempts[-1].name}, {len(attempts)} official, {len(probes)} probes, '
          f'{matches[-1]}, {r["elapsed_seconds"]:.2f} s, {r["peak_rss_kb"]:,} KiB')
    print(f'  source {r["source_sha256"]}\n  object {r["olean_sha256"]}\n  stdout {r["log_sha256"]}')

audit = Path(r['log_path']).read_text()
assert 'STATE_STRIP_ALIGNMENT_EXACT_TYPES_AND_BINDINGS_PASS' in audit and 'STATE_STRIP_ALIGNMENT_AUDIT_PASS' in audit
assert (root / 'build/EXACT-TYPES.txt').read_text() == audit
for line in audit.splitlines():
    if 'STATE_STRIP_ALIGNMENT_' in line:
        print(line)
print('STATE_STRIP_ALIGNMENT_RECEIPTS_AND_LOCAL_BINDINGS_PASS')
