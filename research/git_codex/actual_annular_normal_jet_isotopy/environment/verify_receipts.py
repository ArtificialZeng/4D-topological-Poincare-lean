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
raw='fb8427c0e0f838b8ec5489067d230dd82041d8df'
target=root/'source/AnnularJetTarget.lean'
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
gate=json.loads(sorted((root/'build').glob('AuditAnnularJet-*.json'))[-1].read_text())
log=Path(gate['log_path']).read_text()
m=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log)
assert m
suppliers=re.findall(r'^USES (.+)$',log,re.M)
assert len(suppliers)==10
assert 'SUPPLIED Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget_holds Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget' in log

providers=[]
for scope,modules in [
    ('actual_original_full_foot_normal_linearization',['NativeNormalJetCore','NativeNormalSmoothCore','NativeNormalInterpolationTarget','UniformNativeRoomCore']),
    ('actual_uniform_zero_family_room',['ZeroFamilyRoomCore','ZeroFamilyRoomTarget','ZeroFamilyJetCore'])]:
    for module in modules:
        src=root.parent/scope/'source'/(module+'.lean')
        obj=effective(module)
        candidates=[]
        for receipt in (root.parent/scope/'build').glob(module+'-*.json'):
            d=json.loads(receipt.read_text())
            if d.get('exit_code')==0 and d.get('source_sha256')==hashof(src) and d.get('olean_sha256')==hashof(obj):
                candidates.append((receipt,d))
        assert candidates,(module,'no matching successful source/object receipt')
        receipt,d=sorted(candidates,key=lambda x:x[0])[-1]
        assert hashof(Path(d['log_path']))==d['log_sha256']
        rel='research/git_codex/'+scope+'/source/'+src.name
        commit=subprocess.check_output(['git','log','-1','--format=%H','--',rel],cwd=root.parents[2],text=True).strip()
        assert commit
        assert subprocess.check_output(['git','show',commit+':'+rel],cwd=root)==src.read_bytes()
        providers.append(dict(module=module,source=str(src),source_sha256=hashof(src),
            receipt=str(receipt),effective_object=str(obj),object_sha256=hashof(obj),fixed_source_commit=commit))
v=dict(status='AUTHOR_COMPILED_NATIVE_ANNULAR_JET_AND_ACTUAL_UNIFORM_ROOM',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze=raw,
    final_zero_warning_module_count=5,final_modules=final,owned_count=int(m[1]),
    private_count=int(m[2]),generated_count=int(m[3]),actual_closure=int(m[4]),
    actual_suppliers=suppliers,exact_raw_producer_count=1,provider_bindings=providers,
    finite_guards_unchanged=True,no_existing_provider_replaced=True,
    whole_library_recompiled=False,normal_GL2_loop_retained=True,
    actual_map_on_open_axis_required=True,compact_source_may_be_unit_circle=True,
    original_SameG_Xi_adapter_supplied=False,entire_round_torus_identification=False,
    ambient_supported_extension=False,zero_framing_claimed=False,
    original_Poincare_complete=False,independent_semantic_review='PENDING')
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('PASS5ZERO; ALL'+m[1]+'/private'+m[2]+'/generated'+m[3]+'/closure'+m[4]+'/std3;10actualsuppliers/1frozenraw; no zero-framing or original-theorem completion claim')
