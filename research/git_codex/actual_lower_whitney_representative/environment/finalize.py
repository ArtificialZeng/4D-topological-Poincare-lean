#!/usr/bin/env python3
"""Seal actual current math sources, raw consumer, own kernel gate and suppliers."""
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
accepted=[]
for src in sorted((root/'source').glob('*.lean')):
    candidates=[]
    for receipt in sorted((root/'build').glob(src.stem+'-*.json')):
        j=json.loads(receipt.read_text())
        if j.get('exit_code')==0 and not j.get('watchdog_reason') and j.get('source_sha256')==h(src) and j.get('source_sha256_after')==h(src):
            candidates.append((receipt,j))
    assert candidates, f'No current source-bound successful build: {src}'
    receipt,j=candidates[-1]
    checks={'exit':j['exit_code']==0,'watchdog':not j.get('watchdog_reason'),'source':h(src)==j['source_sha256']==j['source_sha256_after']}
    for pk,hk in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('olean_path','olean_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:
        q=Path(j[pk]);checks[pk]=q.is_file() and h(q)==j[hk]
    assert all(checks.values()),(src,checks)
    assert 'warning:' not in Path(j['log_path']).read_text(),src
    if src.stem!='AuditLowerWhitney':
        assert not re.search(r'\bsorry\b|\badmit\b|\bsorryAx\b|(?m:^\s*(?:axiom|unsafe|partial)\b)',src.read_text()),src
    accepted.append(dict(module=src.stem,source=str(src),source_sha256=h(src),receipt=str(receipt),receipt_sha256=h(receipt),object=j['olean_path'],object_sha256=j['olean_sha256'],log=j['log_path'],log_sha256=j['log_sha256'],checks=checks))
gate=next(x for x in accepted if x['module']=='AuditLowerWhitney')
log=Path(gate['log']).read_text()
rows=[x.split('\t') for x in log.splitlines() if x.startswith('AUDIT\t')]
modules={a:int(b) for _,a,b in (x.split('\t') for x in log.splitlines() if x.startswith('MODULE\t'))}
count=int(re.findall(r'(?m)^COUNT\t(\d+)$',log)[-1])
assert len(rows)==count and len(modules)==len(accepted)-1
assert set(modules)=={x['module'] for x in accepted if x['module']!='AuditLowerWhitney'}
frozen=json.loads((root/'TARGET_FREEZE.json').read_text())
assert h(root/frozen['source'])==frozen['source_sha256']
assert h(root/frozen['receipt'])==frozen['receipt_sha256']
pins=[]
def pin(p):
    p=Path(p);assert p.is_file(),p
    if str(p) not in {x['path'] for x in pins}:pins.append(dict(path=str(p),sha256=h(p),size=p.stat().st_size))
p0=root.parent/'actual_open_edge_whitney_class'
for x in json.loads((p0/'VERIFICATION.json').read_text())['accepted']:
    if x['module']=='AuditOpenEdgeWhitney':continue
    for k in ['source','object']:pin(x[k])
for n in ['VERIFICATION.json','SOURCE_PINS.json','MANIFEST.json','READY_FOR_COMMIT.json']:pin(p0/n)
g=root.parent/'canonical_sphere_arc_normal'
gv=json.loads((g/'VERIFICATION.json').read_text())
for m in ['Mathlib.LinearAlgebra.CrossProduct','CanonicalSphereNormalTarget','SphereCrossAlgebra','CellSphereTangent','SphereNormalVariation','CanonicalSphereNormal']:
    x=gv['accepted_builds'][m]
    for k in ['source','object','receipt']:pin(x[k]['path'])
for n in ['VERIFICATION.json','TARGET_FREEZE.json','READY_FOR_COMMIT.json','HANDOFF.md']:pin(g/n)
(root/'SOURCE_PINS.json').write_text(json.dumps(dict(method='Exact sealed actual open-edge and canonical-sphere supplier sources/used objects only; no dependency rebuild or whole-library census.',pins=pins),indent=2)+'\n')
status='PASS_ORIGINAL_RAW_LOWER_CANONICAL_WHITNEY_CLASS_AND_ZERO_CORNER_NONZERO_COEFFICIENT'
verification=dict(status=status,verified_at=now,lean_version='Lean 4.35.0 official darwin_aarch64',accepted=accepted,gate=dict(count=count,logical_math_modules=len(modules),modules=modules,private=sum('private=true' in x[2] for x in rows),internal=sum('internal=true' in x[3] for x in rows),standard_axioms=['propext','Classical.choice','Quot.sound'],rejects=['custom axioms','sorryAx','unsafe','partial','implementedBy']),target='Poincare4D.ActualLowerWhitneyRepresentative.actualLowerWhitneyRepresentativeTarget',final='Poincare4D.ActualLowerWhitneyRepresentative.actualLowerWhitneyRepresentativeTarget_holds',original_target_unchanged=True,original_raw_target_proved=True,original_A_only_wrapper_proved=True,fully_expanded_raw_consumer_proved=True,canonical_success_premise_discharged=True,remaining_explicit_success_premises=[],zero_corner_unique_nonzero_coefficient_proved=True,coefficient_sign_asserted=False,honest_limits=['One-corner coefficient separately assigned, not claimed here','Zero determinant-ratio formula separately assigned, not claimed here','No continuous coefficient/sign/opposite-intersection-sign bridge','No whole-circle prescribed section/orientation/extension/framing/boundary twist','No DET/Whitney move/2-3 cancellation/full Poincare'],git_run=False,foreign_writes=False,new_models=False,dependency_rebuild=False,failed_builds_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
files=[]
for p in sorted(root.rglob('*')):
    if not p.is_file() or p.name in {'MANIFEST.json','READY_FOR_COMMIT.json'} or 'objects' in p.relative_to(root).parts or '__pycache__' in p.parts:continue
    files.append(dict(path=str(p.relative_to(root)),sha256=h(p),size=p.stat().st_size))
(root/'MANIFEST.json').write_text(json.dumps(dict(scope=str(root),status=status,gate_count=count,files=files),indent=2)+'\n')
(root/'READY_FOR_COMMIT.json').write_text(json.dumps(dict(scope=str(root),manifest=str(root/'MANIFEST.json'),manifest_sha256=h(root/'MANIFEST.json'),files=len(files),git_run=False),indent=2)+'\n')
print(json.dumps(dict(status=status,gate_count=count,logical_modules=len(modules),private=verification['gate']['private'],internal=verification['gate']['internal'],files=len(files),manifest_sha256=h(root/'MANIFEST.json'))))
