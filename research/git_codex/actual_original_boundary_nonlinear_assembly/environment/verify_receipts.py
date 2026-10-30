#!/usr/bin/env python3
"""Bind exact SAME-normalization nonlinear assembly, without rebuilding providers."""
from pathlib import Path
import hashlib,json,re,subprocess

root=Path(__file__).resolve().parent.parent
gitroot=root.parents[2]
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root/'environment/PARENT_ENVIRONMENT.json').read_text())
assert cfg['LEAN_PATH']==str(root/'objects')+':'+parent['LEAN_PATH']
assert cfg['watchdog']==parent['watchdog']
assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==8589934592
assert cfg['explicit_module_aliases']==parent['explicit_module_aliases']
assert "'-DmaxHeartbeats=8000000'" in (root/'environment/build.py').read_text()

modules=['OriginalBoundaryNonlinearTarget','OriginalBoundaryNonlinearCore',
         'OriginalBoundaryNonlinearMain','OriginalBoundaryNonlinearAudit']
final=[]
for m in modules:
    p=sorted((root/'build').glob(m+'-*.json'))[-1];d=json.loads(p.read_text())
    assert d['exit_code']==0 and not d.get('watchdog_reason'),m
    for key,f in [('source_sha256',root/'source'/(m+'.lean')),
                  ('source_sha256_after',root/'source'/(m+'.lean')),
                  ('source_snapshot_sha256',Path(d['source_snapshot'])),
                  ('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),
                  ('environment_sha256',root/'environment/environment.json'),
                  ('environment_sha256_after',root/'environment/environment.json'),
                  ('environment_sha256',Path(d['environment_snapshot'])),
                  ('wrapper_sha256',root/'environment/build.py')]:assert h(f)==d[key],(m,key)
    assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text()),m
    final.append(dict(module=m,receipt=str(p),source_sha256=d['source_sha256'],
                      olean_sha256=d['olean_sha256'],warnings=0))
raw='4fd2193f74faa55b316e5ae6213c20018567e2c9'
f=root/'source/OriginalBoundaryNonlinearTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+str(f.relative_to(gitroot))],cwd=gitroot)==f.read_bytes()
generic=root.parent/'actual_original_marked_boundary_nonlinear_overlap/source/SameGMarkedOverlapTarget.lean'
assert subprocess.check_output(['git','show','49286b4c35bc09bdd5edb41762057d6f4a4d78ea:'+str(generic.relative_to(gitroot))],cwd=gitroot)==generic.read_bytes()

# Every old normalization field/cut/comparison remains literally present.
canonical=root.parent/'actual_original_canonical_boundary_jet/source/OriginalCanonicalBoundaryJetTarget.lean'
oldNorm=canonical.read_text().split('def NormalizedRealizedWithBoundaryJet',1)[1].split('/-- ENTIRE same-original ledger',1)[0].split(': Prop :=\n',1)[1].rstrip()
newNorm=f.read_text().split('def NormalizedRealizedWithNonlinearOverlap',1)[1].split('/-- ENTIRE same-original ledger',1)[0].split(': Prop :=\n',1)[1].rstrip()
k=oldNorm.index('      ∀ M : MarkedBoundaryFrame')
newTail='''      ('''+oldNorm[k:].lstrip()+''') ∧
      ∀ (S : MarkedBoundarySolidTorus cap c β a)
        (R : MarkedBoundaryRefinement cap g C c β a S),
        Nonempty (SameGMarkedOverlap cap g C P G' c β a S R U)'''
assert newNorm==oldNorm[:k]+newTail

# The ONLY Ready change is the normalization's same-witness strengthening.
oldsource=root.parent/'actual_original_boundary_placement_assembly/source/OriginalBoundaryPlacementTarget.lean'
oldReady=oldsource.read_text().split('def OriginalBoundaryPlacementReady',1)[1].split('/-- Original-only ready upgrade',1)[0]
newReady=f.read_text().split('def OriginalBoundaryNonlinearReady',1)[1].split('/-- Original-only upgrade',1)[0]
oldField='''NormalizedRealizedWithBoundaryJet cap Pcap Gcap
                                    (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                    sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) (ieMarkedChart T v hT j) (β:ℂ)'''
newField='''NormalizedRealizedWithNonlinearOverlap cap g (closedBall (0:ℂ) r) Pcap Gcap
                                    (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                    sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) (ieMarkedChart T v hT j) (β:ℂ) (a/2)'''
assert oldReady.count(oldField)==1 and newReady.count(newField)==1
assert newReady.replace(newField,oldField).strip()==oldReady.strip()
assert '(hFH.trans hH.symm)' in (root/'source/OriginalBoundaryNonlinearCore.lean').read_text()

providers=['SameGMarkedOverlapTarget','OriginalBoundaryPlacementConsumer',
           'OriginalBoundaryPlacementTarget','OriginalBoundaryPlacementCore','OriginalBoundaryPlacementMain',
           'OriginalCanonicalBoundaryJetTarget','SupportedTwoStageSDRTarget','SupportedSourceCoreTarget',
           'GlobalPlumbingTarget']
bindings=[]
for m in providers:
    obj=next(Path(p)/(m+'.olean') for p in cfg['LEAN_PATH'].split(':') if (Path(p)/(m+'.olean')).exists())
    scope=obj.parent.parent
    source=next((p for p in [scope/'source'/(m+'.lean'),scope/(m+'.lean')] if p.exists()),None)
    origin=None
    if source is None:
        assert m in ['OriginalBoundaryPlacementTarget','OriginalBoundaryPlacementCore','OriginalBoundaryPlacementMain'],m
        scope=root.parent/'actual_original_boundary_placement_assembly'
        source=scope/'source'/(m+'.lean');origin=scope/'objects'/(m+'.olean')
        assert h(obj)==h(origin),(m,'pre-existing effective/origin object mismatch')
    candidates=[]
    for p in (scope/'build').glob(m+'-*.json'):
        d=json.loads(p.read_text())
        if d.get('exit_code')==0 and d.get('source_sha256')==h(source) and d.get('olean_sha256')==h(obj):candidates.append((p,d))
    assert candidates,(m,'no accepted current source/object receipt')
    p,d=sorted(candidates)[-1]
    for key,path in [('source_snapshot_sha256',Path(d['source_snapshot'])),
                     ('log_sha256',Path(d['log_path'])),
                     ('environment_sha256',Path(d.get('environment_snapshot',d['environment'])))]:assert h(path)==d[key],(m,key)
    assert d['source_sha256_after']==h(source)
    if 'environment_sha256_after' in d:assert d['environment_sha256_after']==d['environment_sha256']
    log=Path(d['log_path']).read_text()
    assert not re.search(r'error:|sorryAx',log),m
    warnings=len(re.findall(r'^.*\.lean:\d+:\d+: warning:',log,re.M))
    bindings.append(dict(module=m,source=str(source),source_sha256=h(source),
                         object=str(obj),olean_sha256=h(obj),receipt=str(p),receipt_sha256=h(p),
                         environment_bound_path=d.get('environment_snapshot',d['environment']),
                         preexisting_origin=str(origin) if origin else None,
                         legacy_missing_fields=[k for k in ['environment_snapshot','environment_sha256_after','wrapper_sha256'] if k not in d],
                         inherited_warning_count=warnings))

gate=Path(json.loads(sorted((root/'build').glob('OriginalBoundaryNonlinearAudit-*.json'))[-1].read_text())['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate)
assert g and len(re.findall(r'^EXACT_RAW ',gate,re.M))==4
assert len(re.findall(r'^USES ',gate,re.M))==21
assert 'CONDITIONAL_ORIGINAL_SAME_G_ASSEMBLY_ONLY' in gate
v=dict(status='AUTHOR_COMPILED_CONDITIONAL_SAME_NORMALIZATION_ORIGINAL_NONLINEAR_ASSEMBLY',
       raw_freeze=raw,gate=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',
       final_zero_warning_modules=final,typed_exact_raws=4,actual_supplier_edges=21,
       provider_bindings=bindings,old_normalization_body_preserved_literally=True,
       old_ready_preserved_except_same_witness_normalization_extension=True,
       all_old_placement_isolation_marker_callbacks_preserved=True,
       callback_for_every_same_caller_S_and_R_on_that_normalized_Gprime=True,
       actual_Gfree_identity_from_both_endpoint_equalities=True,same_literal_sdr_U=True,
       sdr_open_core_facts_derived_internally=True,sole_conditional_input='sameGMarkedOverlapTarget',
       full_pair_inputs='ONLY T/hT/w',independent_semantic_review='PENDING',
       generic_geometric_overlap_producer_supplied=False,
       unconditional_original_nonlinear_overlap_supplied=False,original_theorem_complete=False)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['gate'],'4 owned ZERO-warning modules; 4 exact raws/21 actual suppliers;',len(bindings),'bound providers; SAME Norm/old Ready literal checks PASS; CONDITIONAL ONLY')
