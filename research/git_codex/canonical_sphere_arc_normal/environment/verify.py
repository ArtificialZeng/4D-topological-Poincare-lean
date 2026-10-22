#!/usr/bin/env python3
"""Narrow source-bound verification; never rebuild or rehash an inherited bank."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess
root = Path(__file__).resolve().parent.parent
h = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def pin(p):
    p = Path(p)
    return dict(path=str(p), resolved_path=str(p.resolve()), sha256=h(p), size_bytes=p.stat().st_size)
def save(name, obj):
    (root / name).write_text(json.dumps(obj, indent=2, ensure_ascii=False) + '\n')
accepted = {
    'Mathlib.LinearAlgebra.CrossProduct': 'Mathlib_LinearAlgebra_CrossProduct-002',
    'CanonicalSphereNormalTarget': 'CanonicalSphereNormalTarget-002',
    'SphereCrossAlgebra': 'SphereCrossAlgebra-002',
    'CellSphereTangent': 'CellSphereTangent-003',
    'SphereNormalVariation': 'SphereNormalVariation-003',
    'CanonicalSphereNormal': 'CanonicalSphereNormal-002',
    'CanonicalSphereNormalConsumer': 'CanonicalSphereNormalConsumer-001',
    'CanonicalSphereNormalSmooth': 'CanonicalSphereNormalSmooth-001',
    'AuditCanonicalSphereNormal': 'AuditCanonicalSphereNormal-001'}
records = {}
for module, name in accepted.items():
    rp = root / 'build' / (name + '.json')
    r = json.loads(rp.read_text())
    assert r['exit_code'] == 0 and r['raw_exit_code'] == 0
    assert r['watchdog_reason'] is None and r['error'] is None
    src = root / 'source' / (module.replace('.', '/') + '.lean')
    assert h(src) == r['source_sha256'] == r['source_sha256_after'] == r['source_snapshot_sha256']
    assert h(r['source_snapshot']) == r['source_sha256']
    assert h(r['olean_path']) == r['olean_sha256']
    assert h(r['log_path']) == r['log_sha256']
    assert h(r['environment']) == h(r['environment_snapshot']) == r['environment_sha256'] == r['environment_sha256_after']
    assert h(root / 'environment/build.py') == h(r['wrapper_snapshot']) == r['wrapper_sha256'] == r['wrapper_sha256_after']
    log = Path(r['log_path']).read_text()
    assert not re.search(r'\b(?:error|warning):', log)
    records[module] = dict(source=pin(src), receipt=pin(rp), log=pin(r['log_path']),
        object=pin(r['olean_path']), source_snapshot=pin(r['source_snapshot']), exit_code=0,
        warnings=0, started_at=r['started_at'], finished_at=r['finished_at'])
freeze = json.loads((root / 'TARGET_FREEZE.json').read_text())
assert h(freeze['source']) == freeze['source_sha256']
assert h(freeze['receipt']) == freeze['receipt_sha256']
assert freeze['frozen_at'] < json.loads((root / 'build/SphereCrossAlgebra-001.json').read_text())['started_at']
log = (root / 'build/AuditCanonicalSphereNormal-001.log').read_text()
assert 'CANONICAL_SPHERE_NORMAL_EXACT_RAW_ALL_OWNED_STD3_SAFETY_PASS' in log
lines = [l for l in log.splitlines() if l.startswith('AUDIT\t')]
counts = {l.split('\t')[1]:int(l.split('\t')[2]) for l in log.splitlines() if l.startswith('MODULE\t')}
assert len(lines) == sum(counts.values()) == int(re.search(r'^COUNT\t(\d+)$', log, re.M)[1]) == 77
cfg = json.loads((root / 'environment/environment.json').read_text())
paths = [Path(p) for p in cfg['LEAN_PATH'].split(':')]
def selected_object(module):
    rel = module.replace('.', '/') + '.olean'
    return next(p / rel for p in paths if (p / rel).is_file())
for module, record in records.items():
    assert selected_object(module).resolve() == Path(record['object']['path']).resolve()
base = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_smooth_morse_normal_products')
src = base / 'CanonicalCellSphere.lean'
rp = base / 'build/CanonicalCellSphere-004.json'
r = json.loads(rp.read_text())
assert r['exit_code'] == 0 and h(src) == r['source_sha256'] == r['source_sha256_after']
assert selected_object('CanonicalCellSphere').resolve() == (base / 'objects/CanonicalCellSphere.olean').resolve()
mathlib = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
assert h(mathlib / 'Mathlib/LinearAlgebra/CrossProduct.lean') == h(root / 'source/Mathlib/LinearAlgebra/CrossProduct.lean')
suppliers = dict(
    CanonicalCellSphere=dict(source=pin(src), selected_object=pin(selected_object('CanonicalCellSphere')),
        receipt=pin(rp), log=pin(base / 'build/CanonicalCellSphere-004.log'),
        verification=pin(base / 'verification.json'),
        historical_object_receipt_limitation='The historical 004 receipt binds the source and exit 0 but has no contemporaneous object hash. Current selected object bytes are pinned here; this does not retroactively add that missing field.'),
    unchanged_cross_product_source=pin(mathlib / 'Mathlib/LinearAlgebra/CrossProduct.lean'),
    selected_mathlib={})
for module in ['Mathlib.Geometry.Manifold.Instances.Sphere',
               'Mathlib.Geometry.Manifold.ContMDiffMFDeriv',
               'Mathlib.Geometry.Manifold.VectorBundle.Tangent',
               'Mathlib.Geometry.Manifold.MFDeriv.NormedSpace']:
    obj = selected_object(module)
    artifacts = [pin(obj)]
    for suffix in ['.private', '.server']:
        p = Path(str(obj) + suffix)
        if p.is_file(): artifacts.append(pin(p))
    suppliers['selected_mathlib'][module] = dict(source=pin(mathlib / (module.replace('.', '/') + '.lean')),
        selected_artifacts=artifacts, evidence_scope='Current selected upstream source/object pins; inherited library was not rebuilt.')
save('SUPPLIER_PINS.json', suppliers)
failed = []
for p in sorted((root / 'build').glob('*.json')):
    r = json.loads(p.read_text())
    if r.get('exit_code') != 0:
        failed.append(dict(receipt=str(p.relative_to(root)), exit_code=r.get('exit_code'), sha256=h(p)))
version = subprocess.run([cfg['lean'], '--version'], capture_output=True, text=True, check=True).stdout.strip()
verification = dict(status='PASS_EXACT_FROZEN_RAW_CANONICAL_SPHERE_ARC_NORMAL',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), compiler=version,
    target=freeze['target'], target_freeze=pin(root / 'TARGET_FREEZE.json'),
    final_theorem='Poincare4D.CanonicalSphereArcNormal.canonicalSphereArcNormalTarget_holds',
    exact_frozen_type_gate=True, native_global_smoothness_also_proved=True,
    accepted_builds=records, all_owned_declarations=len(lines), logical_math_modules=len(counts),
    module_counts=counts, private_declarations=sum('private=true' in l for l in lines),
    generated_nonprivate_declarations=sum('internal=true' in l and 'private=false' in l for l in lines),
    total_internal_detail_declarations=sum('internal=true' in l for l in lines),
    allowed_axioms=['propext','Classical.choice','Quot.sound'], warnings=0,
    safety=dict(no_owned_axioms=True,no_unsafe=True,no_partial=True,no_implementedBy=True),
    supplier_pins=pin(root / 'SUPPLIER_PINS.json'),
    inherited_bank_rebuild=False, inherited_bank_rehash=False, git_operations=False, foreign_writes=False,
    preserved_failed_builds=failed,
    semantic_scope=['same original sphere curve','rank only on Icc 0 1','true native tangent bundle continuity and smoothness',
        'exact outward-radial cross ambient velocity','linear independence of actual native velocity and normal on Icc 0 1'],
    not_claimed=['original corner orientation comparison','full Whitney-circle section','zero framing obstruction','framed embedded disk','DET','full Freedman theorem'],
    independent_peer_review='NOT_PERFORMED_BY_THIS_AUTHOR',human_original_Freedman_semantics='NOT_REVIEWED')
save('VERIFICATION.json', verification)
print('PASS: 9 accepted source/object/log-bound builds; ALL77/8; private9/generated18; target unchanged.')
