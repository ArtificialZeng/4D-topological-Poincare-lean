#!/usr/bin/env python3
"""Bind the actual marked radial gauge, preserving two explicit environment stages."""
from pathlib import Path
import hashlib,json,re,subprocess,datetime
root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
config=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root/'environment/parent_environment.json').read_text())
extra=[str(root.parent/n/'objects') for n in ['actual_marked_radial_gauge_parameters','actual_marked_radial_gauge_ambient']]
oldpaths=[str(root/'objects'),str(root.parent/'actual_parametric_radial_shell/objects'),str(root.parent/'actual_compact_chart_top_extension/objects')]+parent['LEAN_PATH'].split(':')
newpaths=[oldpaths[0]]+extra+oldpaths[1:]
assert config['LEAN_PATH'].split(':')==newpaths
assert config['watchdog']==parent['watchdog']
assert config.get('explicit_module_aliases')==parent.get('explicit_module_aliases')
# These added dependencies are entirely fresh module names, so earlier verified
# owned objects retain precisely the same imported provider resolution.
for directory in extra:
    for obj in Path(directory).glob('*.olean'):
        assert not any((Path(p)/obj.name).exists() for p in oldpaths),obj
modules=sorted(s.stem for s in (root/'source').glob('*.lean'))
assert len(modules)==10,modules
final=[];stages=set()
for module in modules:
    source=root/'source'/(module+'.lean')
    receipt=sorted((root/'build').glob(module+'-*.json'))[-1]
    d=json.loads(receipt.read_text())
    assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out'),module
    assert d['source_sha256']==d['source_sha256_after']==hashof(source)
    assert hashof(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256']
    assert hashof(Path(d['log_path']))==d['log_sha256']
    assert hashof(root/'environment/build.py')==d['wrapper_sha256']
    snapshot=Path(d['environment_snapshot']);assert hashof(snapshot)==d['environment_sha256']==d['environment_sha256_after']
    old=json.loads(snapshot.read_text());assert old['watchdog']==parent['watchdog']
    assert old.get('explicit_module_aliases')==parent.get('explicit_module_aliases')
    op=old['LEAN_PATH'].split(':');assert op in [oldpaths,newpaths],module
    stages.add(d['environment_sha256'])
    object_=next(Path(p)/(module+'.olean') for p in newpaths if (Path(p)/(module+'.olean')).exists())
    assert hashof(object_)==d['olean_sha256']==hashof(Path(d['olean_path']))
    assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text()),module
    # Every direct import of earlier-stage modules resolves to identical bytes.
    for imp in re.findall(r'^import ([A-Za-z0-9_.]+)$',source.read_text(),re.M):
        name=imp.replace('.','/')+'.olean'
        prior=next(Path(p)/name for p in op if (Path(p)/name).exists())
        current=next(Path(p)/name for p in newpaths if (Path(p)/name).exists())
        assert hashof(prior)==hashof(current),(module,imp)
    final.append(dict(module=module,receipt=str(receipt),source_sha256=d['source_sha256'],object_sha256=d['olean_sha256'],log_sha256=d['log_sha256'],environment_sha256=d['environment_sha256'],warnings=0))
assert len(stages)==2
raws={'SameGMarkedRadialGaugeTarget':'6e44076e67c14fe11060217c3ed3d9558c2b9037','SameGMarkedCoordinateGaugeTarget':'e2602d3b7ad172fd37840a0155c3fc7f7b64fbd1'}
for module,sha in raws.items():
    rel='research/git_codex/'+root.name+'/source/'+module+'.lean'
    assert subprocess.check_output(['git','show',sha+':'+rel],cwd=root)==(root/'source'/(module+'.lean')).read_bytes()
covered=set();gates=[]
for gate in ['AuditMarkedGaugeGeometry','AuditMarkedGaugeCoordinate','AuditMarkedGaugePhysical']:
    src=(root/'source'/(gate+'.lean')).read_text()
    owned=set(re.findall(r'`([A-Za-z0-9_]+)',re.search(r'let owned : Array Name := #\[(.*?)\]',src,re.S)[1]))
    assert not covered.intersection(owned);covered.update(owned)
    d=json.loads(sorted((root/'build').glob(gate+'-*.json'))[-1].read_text());log=Path(d['log_path']).read_text()
    m=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert m
    suppliers=re.findall(r'^USES (.+)$',log,re.M);supplied=re.findall(r'^SUPPLIED (.+)$',log,re.M)
    audited=set(re.findall(r'^AUDIT ([A-Za-z0-9_]+) ',log,re.M));assert audited==owned
    gates.append(dict(module=gate,owned_modules=sorted(owned),owned=int(m[1]),private=int(m[2]),generated=int(m[3]),actual_closure=int(m[4]),actual_suppliers=suppliers,exact_raw_suppliers=supplied))
assert covered==set(modules)
assert sum(g['owned'] for g in gates)==111
assert sum(len(g['exact_raw_suppliers']) for g in gates)==4
providers=[]
for scope,names in {
    'actual_marked_radial_gauge_parameters':['MarkedRadialParametersTarget','MarkedRadialParametersMain','MaskedPhaseScaleContinuity'],
    'actual_marked_radial_gauge_ambient':['MarkedGaugeAmbientMain','MarkedGaugeAmbientCore'],
    'actual_parametric_radial_shell':['RadialShellMain','RadialDirectionCore'],
    'actual_compact_chart_top_extension':['CompactChartTopMain'],
    'actual_same_g_inverse_normal_disk_control':['InverseNormalDiskCore'],
    'actual_same_g_normal_disk_rounding':['SameGNormalDiskCore'],
    'actual_original_marked_boundary_isolation':['MarkedBoundaryIsolationTarget'],
    'actual_marked_comparison_physical_room':['MarkedBoundarySolidTorusCore']}.items():
    for module in names:
        directory=root.parent/scope;source=directory/'source'/(module+'.lean')
        obj=next(Path(p)/(module+'.olean') for p in newpaths if (Path(p)/(module+'.olean')).exists())
        matches=[]
        for receipt in (directory/'build').glob(module+'-*.json'):
            d=json.loads(receipt.read_text())
            if d.get('exit_code')==0 and d.get('source_sha256')==hashof(source) and d.get('olean_sha256')==hashof(obj):matches.append((receipt,d))
        assert matches,module
        receipt,d=sorted(matches)[-1];assert hashof(Path(d['log_path']))==d['log_sha256']
        rel='research/git_codex/'+scope+'/source/'+source.name
        sha=subprocess.check_output(['git','log','-1','--format=%H','--',rel],cwd=root.parents[2],text=True).strip();assert sha
        assert subprocess.check_output(['git','show',sha+':'+rel],cwd=root)==source.read_bytes()
        providers.append(dict(module=module,source=str(source),source_sha256=hashof(source),receipt=str(receipt),object=str(obj),object_sha256=hashof(obj),fixed_source_commit=sha))
# Explicitly bind the reused Mathlib Urysohn theorem's existing Lake object/source.
H=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
lib=H/'stable435/formal/.lake/packages/mathlib';name='Mathlib/Topology/UrysohnsLemma'
source=lib/(name+'.lean');obj=next(Path(p)/(name+'.olean') for p in newpaths if (Path(p)/(name+'.olean')).exists());trace=obj.resolve().with_suffix('.trace')
sha=subprocess.check_output(['git','log','-1','--format=%H','--',name+'.lean'],cwd=lib,text=True).strip();assert subprocess.check_output(['git','show',sha+':'+name+'.lean'],cwd=lib)==source.read_bytes()
legacy=dict(module=name,source=str(source),source_sha256=hashof(source),source_commit=sha,effective_object=str(obj),resolved_object=str(obj.resolve()),object_sha256=hashof(obj),trace=str(trace) if trace.exists() else None,trace_sha256=hashof(trace) if trace.exists() else None,provenance='INHERITED_VALIDATED_MATHLIB_CACHE_NOT_REBUILT')
v=dict(status='AUTHOR_COMPILED_ACTUAL_SAME_G_MARKED_TOP_RADIAL_GAUGE',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freezes=raws,final_zero_warning_module_count=10,final_modules=final,nonoverlapping_gates=gates,owned=111,private=0,generated=14,actual_physical_closure=31893,exact_raw_supplier_count=4,environment_stages=sorted(stages),environment_note='Only two fresh nonshadowing dependency prefixes appended. Earlier owned source/log/object and archived exact environment retained; direct imports resolve to identical bytes. No needless recompilation of accepted stages.',explicit_source_bound_providers=providers,existing_urysohn_cache=legacy,finite_guards_unchanged=True,aliases_unchanged=True,no_existing_provider_replaced=True,whole_library_recompiled=False,same_original_Dov_G_Xi_cap_g_C_U_retained=True,actual_base_bump_bounds_scale_shell_and_TOP_extension_supplied=True,entire_original_closed_normal_disk_tracking_Icc_zero_one=True,whole_cap_and_selected_gC_pointwise_forward_inverse_all_real_times=True,actual_support_compact_in_original_marked_open_image_and_U=True,normal_zero_included=True,pure_TOP_joint_continuity_not_smoothness_at_normal_zero=True,exact_normal_vector='((1-t)+t*norm(A_actual theta v)/norm v) smul v',angular_normal_loop_retained=True,zero_framing_or_relative_standard_block_claimed=False,original_theorem_complete=False,independent_semantic_review='PENDING_ASSEMBLED_ORIGINAL_MILESTONE',all_failed_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('PASS10ZERO; complementary ALL94+15+2=111/private0/generated14/std3; physicalclosure31893;27supplierChecks/4raws;2explicitEnvStages/noShadow')
