#!/usr/bin/env python3
"""Bound source-foot assembly check; reuse accepted providers, no library rebuild."""
from pathlib import Path
import hashlib, json, re, subprocess

root = Path(__file__).resolve().parent.parent
gitroot = root.parents[2]
h = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
cfg = json.loads((root/'environment/environment.json').read_text())
parent = json.loads((root/'environment/PARENT_ENVIRONMENT.json').read_text())
assert cfg['LEAN_PATH'] == str(root/'objects')+':'+parent['LEAN_PATH']
assert cfg['watchdog'] == parent['watchdog']
assert cfg['watchdog']['timeout_seconds'] == 240
assert cfg['watchdog']['rss_limit_bytes'] == 8589934592
assert cfg['explicit_module_aliases'] == parent['explicit_module_aliases']
assert "'-DmaxHeartbeats=8000000'" in (root/'environment/build.py').read_text()

modules = ['SourceFootGeometryCore','PlanarDiskRestrictionCore','SourceFootOutsideCore',
           'ActualSourceFootNormalizationAssembly','AuditActualSourceFootNormalizationAssembly']
final = []
for m in modules:
    p = sorted((root/'build').glob(m+'-*.json'))[-1]
    d = json.loads(p.read_text())
    assert d['exit_code'] == 0 and not d.get('watchdog_reason'), m
    for key, f in [('source_sha256',root/'source'/(m+'.lean')),
                   ('source_sha256_after',root/'source'/(m+'.lean')),
                   ('source_snapshot_sha256',Path(d['source_snapshot'])),
                   ('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),
                   ('environment_sha256',root/'environment/environment.json'),
                   ('environment_sha256_after',root/'environment/environment.json'),
                   ('environment_sha256',Path(d['environment_snapshot'])),
                   ('wrapper_sha256',root/'environment/build.py')]:
        assert h(f) == d[key], (m,key)
    assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text()), m
    final.append(dict(module=m,receipt=str(p),receipt_sha256=h(p),
                      source_sha256=d['source_sha256'],olean_sha256=d['olean_sha256'],warnings=0))

raw = 'e4b1c177ee83b33fbf5d0739351b67ee4f4623c6'
f = root.parent/'actual_original_finite_source_foot_normalization/source/ActualFiniteSourceFootTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+str(f.relative_to(gitroot))],cwd=gitroot) == f.read_bytes()
bindings = []
for m in ['ActualFiniteSourceFootTarget','OriginalCutDefinitions','GlobalPlumbingTarget']:
    obj = next(Path(p)/(m+'.olean') for p in cfg['LEAN_PATH'].split(':') if (Path(p)/(m+'.olean')).exists())
    scope = obj.parent.parent
    source = scope/'source'/(m+'.lean')
    candidates = []
    for p in (scope/'build').glob(m+'-*.json'):
        d = json.loads(p.read_text())
        if d.get('exit_code') == 0 and d.get('source_sha256') == h(source) and d.get('olean_sha256') == h(obj):
            candidates.append((p,d))
    assert candidates, (m,'no accepted current source/object receipt')
    p,d = sorted(candidates)[-1]
    for key,path in [('source_snapshot_sha256',Path(d['source_snapshot'])),
                     ('log_sha256',Path(d['log_path'])),
                     ('environment_sha256',Path(d.get('environment_snapshot',d['environment'])))]:
        assert h(path) == d[key], (m,key)
    assert d['source_sha256_after'] == h(source)
    if 'environment_sha256_after' in d:
        assert d['environment_sha256_after'] == d['environment_sha256']
    log = Path(d['log_path']).read_text()
    assert not re.search(r'error:|sorryAx',log), m
    bindings.append(dict(module=m,source=str(source),source_sha256=h(source),
                         object=str(obj),olean_sha256=h(obj),receipt=str(p),receipt_sha256=h(p),
                         environment_bound_path=d.get('environment_snapshot',d['environment']),
                         legacy_missing_fields=[k for k in ['environment_snapshot','environment_sha256_after','wrapper_sha256'] if k not in d],
                         inherited_warning_count=len(re.findall(r'^.*\.lean:\d+:\d+: warning:',log,re.M))))

# These two existing library artifacts are inherited unchanged from the validated
# compatibility overlay. Record the exact accepted origin; do not pretend there
# is a new per-module source receipt or recompile the library.
overlay = root.parent/'actual_original_immersion_cap_pair/environment/compatibility-overlay.json'
overlay_data = json.loads(overlay.read_text())
assert h(overlay) == cfg['compatibility_overlay_sha256']
library = []
formal = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal')
for m in ['Poincare4D/FiniteKinkPorts','Poincare4D/GlobalSelfPlumbing']:
    obj = next(Path(p)/(m+'.olean') for p in cfg['LEAN_PATH'].split(':') if (Path(p)/(m+'.olean')).exists())
    origin = next(d for d in overlay_data if d['module'] == m+'.olean')
    assert h(obj) == origin['sha256'] == h(Path(origin['replacement']))
    source = formal/(m+'.lean')
    library.append(dict(module=m,object=str(obj),olean_sha256=h(obj),
                        inherited_overlay_manifest=str(overlay),origin=origin,
                        reference_source=str(source),reference_source_sha256=h(source),
                        new_module_source_receipt=False))

gate_receipt = sorted((root/'build').glob('AuditActualSourceFootNormalizationAssembly-*.json'))[-1]
gate = Path(json.loads(gate_receipt.read_text())['log_path']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate)
assert g and len(re.findall(r'^EXACT_RAW ',gate,re.M)) == 1
assert len(re.findall(r'^USES ',gate,re.M)) == 23
assert 'CONDITIONAL_ACTUAL_SOURCE_FOOT_GEOMETRY_ONLY' in gate
v = dict(status='AUTHOR_COMPILED_CONDITIONAL_ACTUAL_SOURCE_FOOT_GEOMETRY',raw_freeze=raw,
         frozen_raw_source_sha256=h(f),
         gate=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',
         final_zero_warning_modules=final,typed_exact_raws=1,actual_supplier_edges=23,
         provider_bindings=bindings,inherited_library_bindings=library,
         same_G_CutRadius_a_kappa=True,whole_source_closed_feet_strictly_inside=True,
         source_closed_feet_disjoint_from_actual_G=True,target_whole_closed_ports=True,
         whole_disk_membership_iff_from_global_exterior_conjugation=True,
         whole_closed_foot_image_and_open_foot_iff=True,
         same_global_h_restricted_to_disk_and_actual_outside_base=True,
         outside_pointwise_h_identity=True,empty_label_case_requires_no_positive_n=True,
         sole_conditional_input='finitePlanarClosedDiskTarget',
         planar_motion_producer_supplied=False,unconditional_original_producer_supplied=False,
         independent_semantic_review='PENDING',original_theorem_complete=False,
         recovered_capacity_fault_once=True,repeated_capacity_fault=False,
         all_ordinary_failed_and_linted_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['gate'],'5 owned ZERO-warning modules; 1 exact raw/23 actual suppliers;',
      len(bindings),'bound immediate providers; 2 inherited library origins; CONDITIONAL ONLY')
