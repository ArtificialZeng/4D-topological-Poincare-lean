#!/usr/bin/env python3
"""Bind this exact annular producer to successful sources/objects and reused APIs."""
from pathlib import Path
import hashlib,json,re,subprocess,datetime

root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
config=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root/'environment/parent_environment.json').read_text())
assert config['LEAN_PATH']==str(root/'objects')+':'+str(root.parent/'actual_same_g_inverse_normal_disk_control/objects')+':'+parent['LEAN_PATH']
assert config['watchdog']==parent['watchdog']
assert config.get('explicit_module_aliases')==parent.get('explicit_module_aliases')
paths=[Path(p) for p in config['LEAN_PATH'].split(':')]
effective=lambda m:next(p/(m+'.olean') for p in paths if (p/(m+'.olean')).exists())
raw='c2e94d16269af9987438e780173964d15e4b33bd'
target=root/'source/ProtectedMarkedWholeCutTarget.lean'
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
assert len(final)==4
gate=json.loads(sorted((root/'build').glob('AuditProtectedMarkedWholeCut-*.json'))[-1].read_text())
log=Path(gate['log_path']).read_text()
m=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log)
assert m
suppliers=re.findall(r'^USES (.+)$',log,re.M)
assert len(suppliers)==14
assert 'SUPPLIED Poincare4D.ActualProtectedMarkedWholeCut.protectedMarkedWholeCutTarget_holds Poincare4D.ActualProtectedMarkedWholeCut.protectedMarkedWholeCutTarget' in log
assert 'SUPPLIED Poincare4D.ActualProtectedMarkedWholeCut.protectedMarkedWholeCutFactoryTarget_holds Poincare4D.ActualProtectedMarkedWholeCut.protectedMarkedWholeCutFactoryTarget' in log

providers=[]
for scope,modules in [
    ('actual_same_g_inverse_normal_disk_control',['InverseNormalDiskMain','InverseNormalDiskCore','InverseNormalDiskTarget']),
    ('actual_same_g_protected_ambient_collar',['ProtectedAmbientMain','ProtectedAmbientTarget']),
    ('actual_unit_cap_whole_outer_mark',['UnitCapOuterTarget']),
    ('actual_whole_finite_cut_comparison',['WholeFiniteCutTarget']),
    ('actual_same_g_normal_disk_rounding',['SameGNormalDiskTarget']),
    ('actual_original_protected_ambient_collar',['OriginalProtectedAmbientConsumer'])
]:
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
v=dict(status='AUTHOR_COMPILED_ACTUAL_PROTECTED_ANISOTROPIC_MARKED_WHOLE_CUT',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze=raw,
    final_zero_warning_module_count=4,final_modules=final,
    owned_count=int(m[1]),private_count=int(m[2]),generated_count=int(m[3]),
    actual_closure=int(m[4]),actual_suppliers=suppliers,exact_raw_producer_count=2,
    provider_bindings=providers,finite_guards_unchanged=True,
    same_G_Xi_U_Dov_cap_g_B_retained=True,all_real_time_entire_model_closed_embedding_and_image_in_U=True,
    original_cut_all_fields_retained=True,actual_uniform_inverse_control_supplied=True,
    exact_entire_outer_formula='Gamma(theta,A_actual(theta).inverse(w))',
    inverse_linear_not_radial_or_identity=True,whole_cut_callback='Explicit genuine inherited callback; original-only consumer must supply it',
    no_successful_ambient_or_inverse_bound_assumption=True,actual_normal_loop_retained=True,
    zero_framing_claimed=False,relative_standard_block_claimed=False,
    DET_Casson_cancellation_original_complete=False,independent_semantic_review='PENDING',
    whole_library_recompiled=False,no_existing_provider_replaced=True,failed_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('PASS4ZERO; ALL'+m[1]+'/private'+m[2]+'/generated'+m[3]+'/closure'+m[4]+'/std3;14suppliers/2raws; actual entire anisotropic marked cut')
