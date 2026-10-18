"""Verify the saved complete builds and write a source/object evidence manifest.

This script performs read-only verification outside its own evidence directory.
Compilation is performed by compile.py and build_dependencies.py.
"""
from pathlib import Path
import datetime
import hashlib
import json
import re

w = Path(__file__).resolve().parent
cfg = json.loads((w / 'environment.json').read_text())
modules = ['TangentMicrobundle', 'MicrobundleGerms', 'ActualPunctureTangent',
           'SmoothingDependency', 'ActualSmoothingConsumer', 'AxiomAudit',
           'DependencyAxiomAudit']


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


records = []
for name in modules:
    rec = json.loads((w / 'evidence' / (name + '.json')).read_text())
    assert rec['exit_code'] == 0, name
    assert rec['source_sha256'] == sha(w / (name + '.lean')), name
    assert rec['object_sha256'] == sha(w / 'objects' / (name + '.olean')), name
    log = w / 'evidence' / (name + '.log')
    assert 'error:' not in log.read_text(), name
    rec['log_sha256'] = sha(log)
    records.append(rec)

deps = json.loads((w / 'evidence/dependency-build.json').read_text())
assert len(deps) == 24
for rec in deps:
    assert rec['exit_code'] == 0, rec['module']
    assert rec['source_sha256'] == sha(rec['snapshot']), rec['module']
    obj = w / 'objects' / (rec['module'].replace('.', '/') + '.olean')
    assert rec['object_sha256'] == sha(obj), rec['module']
    log = w / 'evidence/dependencies' / (rec['module'] + '.log')
    assert 'error:' not in log.read_text(), rec['module']
    rec['log_sha256'] = sha(log)
    rec['original_still_matches_snapshot'] = sha(rec['source']) == rec['source_sha256']

allowed = {'propext', 'Classical.choice', 'Quot.sound'}
audit = {}
for name, raw in re.findall(r'AUDIT\|([^|\n]+)\|\[([^\]]*)\]',
                            (w / 'evidence/AxiomAudit.log').read_text()):
    axioms = [x.strip() for x in raw.split(',') if x.strip()]
    assert set(axioms) <= allowed, name
    audit[name] = axioms
assert len(audit) == 96
(w / 'evidence/axioms-by-declaration.json').write_text(json.dumps(audit, indent=2) + '\n')
dep_audit = {}
for mod, name, raw in re.findall(r'DEPENDENCY_AUDIT\|([^|\n]+)\|([^|\n]+)\|\[([^\]]*)\]',
                                 (w / 'evidence/DependencyAxiomAudit.log').read_text()):
    axioms = [x.strip() for x in raw.split(',') if x.strip()]
    assert set(axioms) <= allowed, name
    dep_audit[name] = {'module': mod, 'axioms': axioms}
assert len(dep_audit) == 223
(w / 'evidence/dependency-axioms-by-declaration.json').write_text(
    json.dumps(dep_audit, indent=2) + '\n')

headers = {}
srcs = [w / (n + '.lean') for n in modules] + [Path(r['snapshot']) for r in deps]
for src in srcs:
    for name in re.findall(r'^import\s+(\S+)', src.read_text(), flags=re.M):
        rel = name.replace('.', '/') + '.olean'
        obj = next((Path(p) / rel for p in cfg['LEAN_PATH'].split(':')
                    if (Path(p) / rel).is_file()), None)
        assert obj is not None, name
        headers[name] = {'object': str(obj), 'object_sha256': sha(obj)}

sources = {}
for p in sorted((w / 'sources').iterdir()):
    if p.is_file():
        sources[str(p.relative_to(w))] = {'bytes': p.stat().st_size, 'sha256': sha(p)}
root = w.parents[2]
for name in ['freedman1982.txt', 'freedman1982.pdf']:
    p = root / 'research/sources' / name
    sources[str(p)] = {'bytes': p.stat().st_size, 'sha256': sha(p), 'read_only_reference': True}

manifest = {
    'checked_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'tool': cfg['tool'], 'tool_sha256': sha(cfg['tool']),
    'new_module_builds': records,
    'research_dependency_builds': deps,
    'direct_import_objects': headers,
    'new_namespace_declarations_audited': len(audit),
    'research_dependency_declarations_audited': len(dep_audit),
    'allowed_axioms': sorted(allowed),
    'primary_source_and_page_evidence': sources,
    'smoothing_discharged': False,
    'original_endpoint_unconditional': False,
}
(w / 'evidence/manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('PASS: 7 complete new modules; 24 locally rebuilt research modules.')
print('PASS: 96 new declarations and 223 dependency declarations; standard three axioms only.')
print('PASS: current source, object, import, log, tool and primary-source hashes saved.')
print('Residual smoothing and proper-product theorem inputs remain explicit.')
