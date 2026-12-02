#!/usr/bin/env python3
"""Recheck source identities, scoped imports, and the official build receipts."""
from datetime import datetime
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
workspace = root.parents[2]
environment = root / 'environment/environment.json'
config = json.loads(environment.read_bytes())
digest = lambda data: hashlib.sha256(data).hexdigest()
sha = lambda path: digest(path.read_bytes())
git_at = lambda repo, revision, rel: subprocess.check_output(
    ['git', '-C', str(repo), 'show', f'{revision}:{rel}']
)

assert sha(Path(config['lean'])) == config['lean_binary']['sha256']
assert subprocess.check_output([config['lean'], '--version'], text=True).strip() == config['lean_version']
assert (config['max_seconds'], config['max_rss_gb'], config['max_heartbeats']) == (240, 8, 8000000)
assert config['max_official_attempts_per_module'] == 3
resolution = config['import_resolution']
data = gzip.decompress((root / 'environment' / resolution['archive']).read_bytes())
assert digest(data) == resolution['sha256']
module_paths = dict(json.loads(data))
assert len(module_paths) == resolution['module_count']
lean_lib = Path(config['lean']).parents[1] / 'lib/lean'
for name, path in module_paths.items():
    obj = Path(path)
    if obj.is_relative_to(lean_lib):
        continue
    module = Path(*name.split('.')).with_suffix('.olean')
    prefix = root / 'objects' if name.startswith('DifferentialGeometry.') else root / 'objects/imports'
    assert (prefix / module).resolve(strict=True) == obj.resolve(strict=True)
print(f'IMPORT_LINKS_PASS {len(module_paths)} entries {resolution["sha256"]}')

frozen = config['supplier_bindings']['B2SLocalStatements']
frozen_path = 'research/git_codex/lead_h2_b2_spike/source/B2SLocalStatements.lean'
assert git_at(workspace, config['accepted_source_commit'], frozen_path) == Path(frozen['source']['path']).read_bytes()
for name in ('B2SGraphTangentExtension', 'B2SRadialAmbientVelocity'):
    binding = config['supplier_bindings'][name]
    for kind in ('source', 'source_snapshot'):
        witness = binding[kind]
        path = Path(witness['path'])
        assert sha(path) == witness['sha256']
        assert path.read_bytes() == git_at(workspace, binding['source_commit'], path.relative_to(workspace))
    receipt = Path(binding['receipt'])
    assert sha(receipt) == binding['receipt_sha256']
    assert receipt.read_bytes() == git_at(workspace, binding['source_commit'], receipt.relative_to(workspace))
    assert sha(Path(binding['olean']['path'])) == binding['olean']['sha256']
    print(f'ACCEPTED_SUPPLIER_PASS {name} {binding["olean"]["sha256"]}')
for name, legacy in config['legacy_flow_receipts'].items():
    assert all(sha(Path(item['path'])) == item['sha256'] for item in legacy.values() if isinstance(item, dict))
    receipt = json.loads(Path(legacy['receipt']['path']).read_bytes())
    assert receipt['exit_code'] == 0 and receipt['module'] == name
    assert receipt['source_sha256'] == config['canonical_libraries'][name]['source']['sha256']
    assert legacy['receipt_output_olean']['sha256'] == config['canonical_libraries'][name]['olean']['sha256']
print(f'EARLIER_RECEIPTS_PASS {len(config["legacy_flow_receipts"])}')

probes = {
    'Suspension': '003-Suspension',
    'CompactSupportFlow': '004-CompactSupportFlow',
    'B2SAmbientFlowExtension': '006-B2SAmbientFlowExtension',
    'B2SAmbientFlowExtensionAudit': '007-B2SAmbientFlowExtensionAudit',
}
for name in [*config['vendor_wrappers'], 'B2SAmbientFlowExtension', 'B2SAmbientFlowExtensionAudit']:
    module = Path(*name.split('.'))
    source = root / 'source' / module.with_suffix('.lean')
    probe = root / 'dev/probe/runs' / probes[module.name]
    assert (probe / (source.name + '.txt')).read_bytes() == source.read_bytes()
    assert 'exit=0 killed=None' in (probe / 'log.txt').read_text()
    assert not re.search(r'\b(?:sorry|admit|sorryAx|unsafe)\b|^\s*(?:private\s+)?axiom\b',
                         source.read_text(), re.MULTILINE)
    if name in config['vendor_wrappers']:
        wrapper = config['vendor_wrappers'][name]
        assert sha(source) == wrapper['sha256']
        assert source.read_bytes() == git_at(Path(config['differential_geometry_checkout']),
                                            config['differential_geometry_commit'], wrapper['git_path'])
    receipt_file = root / 'build' / f'{name}-001.json'
    receipt = json.loads(receipt_file.read_bytes())
    assert list((root / 'build').glob(f'{name}-*.json')) == [receipt_file]
    assert receipt['module'] == name
    assert receipt['exit_code'] == 0 and receipt['watchdog_kill'] is None
    assert 0 < receipt['peak_rss_kb'] <= config['max_rss_gb'] * 1048576
    elapsed = datetime.fromisoformat(receipt['finished_at']) - datetime.fromisoformat(receipt['started_at'])
    assert elapsed.total_seconds() <= config['max_seconds']
    output = root / 'objects' / module.with_suffix('.olean')
    assert receipt['command'] == [
        config['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
        '--root=' + str(root / 'source'), str(source), '-o', str(output),
    ]
    assert receipt['source_sha256'] == receipt['source_sha256_after'] == sha(source)
    for kind, path in [('source_snapshot', receipt['source_snapshot']), ('log', receipt['log_path']),
                       ('environment', str(environment)), ('olean', str(output))]:
        assert sha(Path(path)) == receipt[f'{kind}_sha256']
    assert Path(receipt['source_snapshot']).read_bytes() == source.read_bytes()
    official = Path(receipt['log_path']).read_text()
    assert not re.search(r'\b(?:warning|error):', official)
    if name == 'B2SAmbientFlowExtensionAudit':
        for item in ('EXACT_TYPE_PASS', 'FLOW_ANCESTRY_PASS', 'CLOSURE_PASS target', 'CLOSURE_PASS owned'):
            assert item in official
    print(f'OFFICIAL_PASS {name} elapsed={elapsed.total_seconds():.3f}s '
          f'rss={receipt["peak_rss_kb"]}KiB source={sha(source)} '
          f'olean={sha(output)} receipt={sha(receipt_file)}')
