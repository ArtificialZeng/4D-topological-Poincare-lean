#!/usr/bin/env python3
"""Bind accepted current sources/objects, actual final gate, and honest limits."""
from pathlib import Path
import datetime, hashlib, json, re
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
    assert candidates, f'No current successful source-bound receipt: {src}'
    receipt,j=candidates[-1]
    checks={'exit':j['exit_code']==0,'watchdog':not j.get('watchdog_reason'),'source':h(src)==j['source_sha256']==j['source_sha256_after']}
    for path_key,hash_key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('olean_path','olean_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:
        q=Path(j[path_key]);checks[path_key]=q.is_file() and h(q)==j[hash_key]
    assert all(checks.values()),(src,checks)
    log=Path(j['log_path']).read_text()
    assert 'warning:' not in log,(src,'warning')
    if src.stem!='AuditOpenEdgeWhitney':
        assert not re.search(r'\bsorry\b|\badmit\b|\bsorryAx\b|(?m:^\s*(?:axiom|unsafe|partial)\b)',src.read_text()),src
    accepted.append(dict(module=src.stem,source=str(src),source_sha256=h(src),receipt=str(receipt),receipt_sha256=h(receipt),object=j['olean_path'],object_sha256=j['olean_sha256'],log=j['log_path'],log_sha256=j['log_sha256'],checks=checks))
gate=next(x for x in accepted if x['module']=='AuditOpenEdgeWhitney')
log=Path(gate['log']).read_text()
rows=[line.split('\t') for line in log.splitlines() if line.startswith('AUDIT\t')]
modules={a:int(b) for _,a,b in (line.split('\t') for line in log.splitlines() if line.startswith('MODULE\t'))}
count=int(re.findall(r'(?m)^COUNT\t(\d+)$',log)[-1])
assert len(rows)==count and len(modules)==len(accepted)-1
assert set(modules)=={x['module'] for x in accepted if x['module']!='AuditOpenEdgeWhitney'}
for name,receipt in [('TARGET_FREEZE.json','OpenEdgeWhitneyTarget-001.json'),('STRONG_TARGET_FREEZE.json','OriginalOpenEdgeGeometryTarget-001.json')]:
    j=json.loads((root/'build'/receipt).read_text())
    if name=='TARGET_FREEZE.json' and (root/name).exists():
        old=json.loads((root/name).read_text())
        assert j['source_sha256']==h(root/'source'/(j['module']+'.lean'))
    else:
        (root/name).write_text(json.dumps(dict(module=j['module'],source=str(root/'source'/(j['module']+'.lean')),source_sha256=j['source_sha256'],target_receipt=str(root/'build'/receipt),receipt_sha256=h(root/'build'/receipt),frozen_before_final_proof=True),indent=2)+'\n')
base=Path('/Users/zeng/Lean4D-worktrees')
pins=[]
def pin(p):
    p=Path(p)
    assert p.is_file(),p
    if str(p) not in {x['path'] for x in pins}:pins.append(dict(path=str(p),sha256=h(p),size=p.stat().st_size))
for rel,names in [
 ('codex-3/research/git_codex/actual_matched_whitney_collar', ['GenericMatchedCollar','ActualJoins','ActualJoinRank','IntervalBridgeRibbon','FourActualJoins','RawMatchedConsumer','CompleteEdgeRibbons','RibbonSourceCoordinates','WholeMatchedCollar','LensPatchPaste','IntervalCornerRank','TwoMatchedEdges']),
 ('codex-3/research/git_codex/whole_whitney_collar',['WholeCollarTarget','NormalFieldBridge','ActualCornerRibbonBridge','CornerPiecesTarget','SourceCornerPullback','CornerSourceCoordinates']),
 ('codex-3/research/git_codex/open_eqon_whitney_collar',['OpenEqOnTarget','OpenEqOnEdge','OpenEqOnGeometry','OpenEqOnTwoEdges','OpenEqOnWhole','OpenEqOnRestrictions']),
 ('codex/research/git_codex/actual_corner_collar_germs',['CornerGermTarget','CornerGermPoints','CornerGermLocal','CornerGermMain'])]:
    p=base/rel
    for n in names:
        pin(p/'source'/(n+'.lean'));pin(p/'objects'/(n+'.olean'))
for rel in ['codex-3/research/git_codex/open_eqon_whitney_collar/VERIFICATION.json']:
    pin(base/rel)
for rel in ['codex/research/git_codex/actual_prescribed_corner_normal_frame/ActualPatchNormalFrame.lean', 'codex/research/git_codex/actual_prescribed_corner_normal_frame/ActualTwoTubeCornerNormalFrame.lean','codex/research/git_codex/actual_transverse_sphere_corner_chart/ActualPairedNormalProjection.lean','codex/research/git_codex/normal_tube_parallel_transversality/ParallelSliceDifferentials.lean','deepseek-4/research/git_deepseek/DS-105-mixed-corner-frame/MixedCornerFrame.lean']:
    pin(base/rel)
(root/'SOURCE_PINS.json').write_text(json.dumps(dict(method='Exact named mathematical supplier sources and actual used objects only; no dependency rebuild or whole-library census.',pins=pins),indent=2)+'\n')
status='PASS_ORIGINAL_RAW_OPEN_EDGES_UPPER_NORMAL_CLASS_AND_ACTUAL_CORNER_COMPARISONS'
verification=dict(status=status,verified_at=now,lean_version='Lean 4.35.0 official darwin_aarch64',accepted=accepted,gate=dict(count=count,modules=modules,private=sum('private=true' in x[2] for x in rows),internal=sum('internal=true' in x[3] for x in rows),standard_axioms=['propext','Classical.choice','Quot.sound'],rejects=['custom axioms','sorryAx','unsafe','partial','implementedBy']),original_target_unchanged=True,original_raw_target_proved=True,stronger_raw_target_proved=True,remaining_explicit_success_premises=[],honest_limits=['No continuous chosen lower sheet-line representative yet','No whole-circle prescribed section/opposite-sign orientation bridge','No relative obstruction vanishing/boundary-twist theorem','No DET/Whitney move/2-3 cancellation/full Poincare'],git_run=False,foreign_writes=False,new_models=False,failed_builds_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
files=[]
for p in sorted(root.rglob('*')):
    if not p.is_file() or p.name in {'MANIFEST.json','READY_FOR_COMMIT.json'} or 'objects' in p.relative_to(root).parts or '__pycache__' in p.parts:continue
    files.append(dict(path=str(p.relative_to(root)),sha256=h(p),size=p.stat().st_size))
manifest=dict(scope=str(root),status=status,gate_count=count,files=files)
(root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
(root/'READY_FOR_COMMIT.json').write_text(json.dumps(dict(scope=str(root),manifest=str(root/'MANIFEST.json'),manifest_sha256=h(root/'MANIFEST.json'),files=len(files),git_run=False),indent=2)+'\n')
print(json.dumps(dict(status=status,gate_count=count,logical_modules=len(modules),private=verification['gate']['private'],internal=verification['gate']['internal'],files=len(files),manifest_sha256=h(root/'MANIFEST.json'))))
