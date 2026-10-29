#!/usr/bin/env python3
"""Bind the four owned final modules and actual reused providers; no rebuilds."""
from pathlib import Path
import hashlib, json, re, subprocess

root = Path(__file__).resolve().parent.parent
gitroot = root.parents[2]
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
cfg = json.loads((root/'environment/environment.json').read_text())
parent = json.loads((root/'environment/PARENT_ENVIRONMENT.json').read_text())
assert cfg['LEAN_PATH'] == str(root/'objects')+':'+parent['LEAN_PATH']
assert cfg['watchdog'] == parent['watchdog']
assert cfg['watchdog']['timeout_seconds'] == 240
assert cfg['watchdog']['rss_limit_bytes'] == 8589934592
assert "'-DmaxHeartbeats=8000000'" in (root/'environment/build.py').read_text()
assert cfg['explicit_module_aliases'] == parent['explicit_module_aliases']

def bound_receipt(p, current=False):
    d = json.loads(p.read_text())
    checks = [('source_snapshot_sha256',Path(d['source_snapshot'])),
              ('log_sha256',Path(d['log_path'])),
              ('environment_sha256',Path(d.get('environment_snapshot',d['environment'])))]
    if current:
        checks += [('source_sha256',root/'source'/(d['module']+'.lean')),
                   ('source_sha256_after',root/'source'/(d['module']+'.lean')),
                   ('olean_sha256',Path(d['olean_path'])),
                   ('environment_sha256',root/'environment/environment.json'),
                   ('environment_sha256_after',root/'environment/environment.json'),
                   ('wrapper_sha256',root/'environment/build.py')]
    for key,f in checks:
        assert digest(f)==d[key],(str(p),key)
    return d

modules = ['GFrameBoundaryObstructionTarget','GFrameBoundaryObstructionCore',
           'GFrameBoundaryObstructionMain','GFrameBoundaryObstructionAudit']
final = []
for m in modules:
    p = sorted((root/'build').glob(m+'-*.json'))[-1]
    d = bound_receipt(p,True)
    assert d['exit_code']==0 and not d.get('watchdog_reason'),m
    assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text()),m
    final.append(dict(module=m,receipt=str(p),source_sha256=d['source_sha256'],
                      olean_sha256=d['olean_sha256'],warnings=0))

raw = 'cbbc4bb3ccc5383e862e340c19a0f0b84182189d'
rawpath = root.relative_to(gitroot)/'source/GFrameBoundaryObstructionTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+str(rawpath)],cwd=gitroot)==(gitroot/rawpath).read_bytes()
parentroot = root.parent/'actual_original_same_cap_boundary_frame'
for module,commit in [('NativeFreeBoundaryJetTarget','6108889289faeef657ba94bb6ec6e9939df591da'),
                      ('NormalizedMarkedComparisonTarget','6108889289faeef657ba94bb6ec6e9939df591da'),
                      ('OriginalMarkedComparisonTarget','edb5fa547a445187a7707a8db5423706ad4a96b6')]:
    f = parentroot/'source'/(module+'.lean')
    assert subprocess.check_output(['git','show',commit+':'+str(f.relative_to(gitroot))],cwd=gitroot)==f.read_bytes()

providers = ['NativeFreeBoundaryJetTarget','SourceDiskCoordinates','BoundaryExtensionConsumer',
             'BoundaryExtension','NormalBlockEquivalence','NormalTransition','NormalTransitionConsumer',
             'SmoothCoordinatesMain','SmoothCoordinatesConsumers','SmoothCoordinatesTarget',
             'SmoothBasisCoordinates','SmoothBasisAlgebra','SmoothNormalTarget','OpenRegularRoom',
             'NormalBundleTarget','NormalBundleAtlas','NormalBundleConsumers',
             'SmoothNormalBundle','GlobalPlumbingTarget','ImmersedNormalThickeningTarget']
bindings = []
inherited_raw_lints = {'NormalBundleTarget':2,'ImmersedNormalThickeningTarget':12}
for m in providers:
    candidates = [Path(p)/(m+'.olean') for p in cfg['LEAN_PATH'].split(':')]
    obj = next(p for p in candidates if p.exists())
    scope = obj.parent.parent
    sources = [scope/'source'/(m+'.lean'),scope/(m+'.lean')]
    source = next((p for p in sources if p.exists()),None)
    assert source is not None,(m,str(obj),'missing exact source')
    receipts = []
    for p in (scope/'build').glob(m+'-*.json'):
        d = json.loads(p.read_text())
        if (d.get('exit_code')==0 and d.get('source_sha256')==digest(source)
                and d.get('olean_sha256')==digest(obj)):
            receipts.append(p)
    assert receipts,(m,'no current source/object-bound accepted receipt')
    p = sorted(receipts)[-1]
    d = bound_receipt(p)
    provider_log = Path(d['log_path']).read_text()
    assert not re.search(r'error:|sorryAx',provider_log),m
    warnings = len(re.findall(r'^.*\.lean:\d+:\d+: warning:',provider_log,re.M))
    assert warnings==inherited_raw_lints.get(m,0),(m,'unexpected inherited warning profile',warnings)
    assert d['source_sha256_after']==digest(source)
    if 'environment_sha256_after' in d:
        assert d['environment_sha256_after']==d['environment_sha256']
    bindings.append(dict(module=m,source=str(source),source_sha256=digest(source),
                         object=str(obj),olean_sha256=digest(obj),receipt=str(p),
                         environment_bound_path=d.get('environment_snapshot',d['environment']),
                         environment_binding='historical_snapshot' if 'environment_snapshot' in d else 'legacy_current_path_hash_matches_receipt',
                         legacy_missing_receipt_fields=[k for k in ['environment_snapshot','environment_sha256_after','wrapper_sha256'] if k not in d],
                         warnings=warnings,
                         inherited_raw_lint_only=m in inherited_raw_lints))

history = []
for p in sorted((root/'build').glob('*.json')):
    d = bound_receipt(p)
    history.append(dict(receipt=str(p),module=d['module'],exit_code=d['exit_code'],
                        watchdog_reason=d.get('watchdog_reason')))
log = Path(json.loads(sorted((root/'build').glob('GFrameBoundaryObstructionAudit-*.json'))[-1].read_text())['log_path']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log)
assert g and 'EXACT_RAW actualGFrameBoundaryObstructionTarget' in log
v = dict(status='AUTHOR_COMPILED_ACTUAL_G_FRAME_BOUNDARY_EXTENSION_CRITERION',
         raw_freeze=raw,all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',
         final_zero_warning_modules=final,actual_suppliers=len(re.findall(r'^USES ',log,re.M)),
         exact_raw_checks=1,provider_bindings=bindings,all_owned_attempts=history,
         official_lean=cfg['lean'],official_lean_sha256=digest(Path(cfg['lean'])),
         mathematical_source_complete=True,independent_semantic_review='PENDING',
         full_comparison_complete=False,whole_whitney_framing_complete=False,original_theorem_complete=False,
         scope='Actual G-native coordinates, independent sigma, exact literal loop, extension iff nullhomotopic; no vanishing claim')
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],len(final),'owned ZERO-warning modules;',len(bindings),
      'bound reused providers;',v['actual_suppliers'],'actual suppliers; raw unchanged')
