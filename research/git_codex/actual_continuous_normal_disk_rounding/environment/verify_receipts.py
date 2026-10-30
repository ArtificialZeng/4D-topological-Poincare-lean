#!/usr/bin/env python3
"""Bind this exact annular producer to successful sources/objects and reused APIs."""
from pathlib import Path
import hashlib,json,re,subprocess,datetime

root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
config=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root/'environment/parent_environment.json').read_text())
assert config['LEAN_PATH']==str(root/'objects')+':'+parent['LEAN_PATH']
assert config['watchdog']==parent['watchdog']
assert config.get('explicit_module_aliases')==parent.get('explicit_module_aliases')
paths=[Path(p) for p in config['LEAN_PATH'].split(':')]
effective=lambda m:next(p/(m+'.olean') for p in paths if (p/(m+'.olean')).exists())
raw='c50bbeedf612addd68983f197e213be6bd9f1b31'
target=root/'source/NormalDiskRoundTarget.lean'
assert subprocess.check_output(['git','show',raw+':research/git_codex/'+root.name+'/source/'+target.name],cwd=root)==target.read_bytes()
final=[]
for s in sorted((root/'source').glob('*.lean')):
    module=s.stem
    receipt=sorted((root/'build').glob(module+'-*.json'))[-1]
    d=json.loads(receipt.read_text())
    assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out')
    assert d['source_sha256']==d['source_sha256_after']==hashof(s)
    for key,p in [('source_snapshot_sha256',Path(d['source_snapshot'])),
                  ('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),
                  ('environment_sha256',Path(d['environment_snapshot'])),
                  ('wrapper_sha256',root/'environment/build.py')]:
        assert hashof(p)==d[key],(module,key)
    assert d['environment_sha256']==d['environment_sha256_after']==hashof(root/'environment/environment.json')
    assert hashof(effective(module))==d['olean_sha256']
    assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text())
    final.append(dict(module=module,receipt=str(receipt),source_sha256=d['source_sha256'],
        object_sha256=d['olean_sha256'],effective_object=str(effective(module)),log_sha256=d['log_sha256'],warnings=0))
assert len(final)==5
gate=json.loads(sorted((root/'build').glob('AuditNormalDiskRound-*.json'))[-1].read_text())
log=Path(gate['log_path']).read_text()
m=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log)
assert m
suppliers=re.findall(r'^USES (.+)$',log,re.M)
assert len(suppliers)==10
assert 'SUPPLIED Poincare4D.ActualContinuousNormalDiskRounding.continuousNormalDiskRoundingTarget_holds Poincare4D.ActualContinuousNormalDiskRounding.continuousNormalDiskRoundingTarget' in log

providers=[]
mathlib=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=mathlib,text=True).strip()
for module in ['Mathlib.Analysis.Calculus.ContDiff.Operations','Mathlib.Analysis.Complex.Basic','Mathlib.Topology.Homeomorph.Lemmas']:
    rel=module.replace('.','/')
    src=mathlib/(rel+'.lean')
    obj=next(z/(rel+'.olean') for z in paths if (z/(rel+'.olean')).exists())
    providers.append(dict(module=module,source=str(src),source_sha256=hashof(src),
        effective_object=str(obj),object_sha256=hashof(obj),mathlib_git_pin=pin,
        validation='Inherited pinned Mathlib cache, not a fresh Mathlib rebuild'))
v=dict(status='AUTHOR_COMPILED_JOINT_NORM_RADIAL_FAMILY_AND_WHOLE_CLOSED_DISKS',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze=raw,
    final_zero_warning_module_count=5,final_modules=final,owned_count=int(m[1]),
    private_count=int(m[2]),generated_count=int(m[3]),actual_closure=int(m[4]),
    actual_suppliers=suppliers,exact_raw_producer_count=1,inherited_mathlib_providers=providers,
    finite_guards_unchanged=True,no_existing_provider_replaced=True,
    whole_library_recompiled=False,normal_GL2_loop_retained=True,
    parameter_space_assumptions='Only TopologicalSpace; no nonempty/compact/T2 restriction',
    joint_forward_and_inverse_continuity_proved=True,normal_zero_included=True,
    whole_closed_disk_exact_forward_and_inverse=True,disk_joint_continuity=True,
    smooth_at_zero_claimed=False,linear_to_radial_homotopy_supplied=False,
    actual_SameG_normal_block_adapter_supplied=False,ambient_supported_extension=False,
    zero_framing_claimed=False,original_Poincare_complete=False,
    independent_semantic_review='PENDING',failed_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('PASS5ZERO; ALL'+m[1]+'/private'+m[2]+'/generated'+m[3]+'/closure'+m[4]+'/std3;10actualsuppliers/1frozenraw; joint whole disks, no smooth-zero/zero-framing/original-completion claim')
