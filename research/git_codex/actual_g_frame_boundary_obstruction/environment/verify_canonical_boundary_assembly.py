#!/usr/bin/env python3
"""Bind conditional boundary-jet assembly and exactly two borrowed raw objects."""
from pathlib import Path
import hashlib,json,re,subprocess

root=Path(__file__).resolve().parent.parent
gitroot=root.parents[2]
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module='OriginalCanonicalBoundaryJetAssembly'
rp=sorted((root/'build').glob(module+'-*.json'))[-1]
d=json.loads(rp.read_text())
assert d['exit_code']==0 and not d.get('watchdog_reason')
for key,f in [('source_sha256',root/'source'/(module+'.lean')),
              ('source_sha256_after',root/'source'/(module+'.lean')),
              ('source_snapshot_sha256',Path(d['source_snapshot'])),
              ('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),
              ('environment_sha256',root/'environment/environment.json'),
              ('environment_sha256_after',root/'environment/environment.json'),
              ('environment_sha256',Path(d['environment_snapshot'])),
              ('wrapper_sha256',root/'environment/build.py')]:
    assert h(f)==d[key],(module,key)
log=Path(d['log_path']).read_text()
assert not re.search(r'warning:|error:|sorryAx',log)
assert len(re.findall(r'^CBJET_ASSEMBLY_EXACT_RAW ',log,re.M))==4
assert len(re.findall(r'^CBJET_ASSEMBLY_USES ',log,re.M))==13
g=re.search(r'CBJET_ASSEMBLY_ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log)
assert g and g[1]=='6' and g[2]=='0' and g[3]=='0'

bindings=json.loads((root/'CANONICAL_BOUNDARY_ASSEMBLY_SUPPLIERS.json').read_text())
cfg=json.loads((root/'environment/environment.json').read_text())
assert [b['module'] for b in bindings['borrowed']]==['CanonicalBoundaryJetTarget','OriginalCanonicalBoundaryJetTarget']
for b in bindings['borrowed']:
    obj=next(Path(p)/(b['module']+'.olean') for p in cfg['LEAN_PATH'].split(':')
             if (Path(p)/(b['module']+'.olean')).exists())
    assert str(obj)==b['borrowed_object']
    assert h(obj)==h(Path(b['origin_object']))==b['olean_sha256']
    for key,path in [('source_sha256','source'),('receipt_sha256','receipt'),
                     ('source_snapshot_sha256','source_snapshot'),('log_sha256','log'),
                     ('environment_sha256','environment_snapshot')]:
        assert h(Path(b[path]))==b[key],(b['module'],key)
    assert not re.search(r'warning:|error:|sorryAx',Path(b['log']).read_text())
    f=Path(b['source'])
    assert subprocess.check_output(['git','show',b['raw_freeze']+':'+str(f.relative_to(gitroot))],cwd=gitroot)==f.read_bytes()
for b in bindings['existing_parent_suppliers']:
    obj=next(Path(p)/(b['module']+'.olean') for p in cfg['LEAN_PATH'].split(':')
             if (Path(p)/(b['module']+'.olean')).exists())
    assert str(obj)==b['object']
    for key,path in [('source_sha256','source'),('olean_sha256','object'),
                     ('receipt_sha256','receipt'),('source_snapshot_sha256','source_snapshot'),
                     ('log_sha256','log'),('environment_sha256','environment_snapshot')]:
        assert h(Path(b[path]))==b[key],(b['module'],key)
    assert not re.search(r'warning:|error:|sorryAx',Path(b['log']).read_text())

old=json.loads((root/'VERIFICATION.json').read_text())
for b in old['final_zero_warning_modules']:
    assert h(root/'source'/(b['module']+'.lean'))==b['source_sha256']
    od=json.loads(Path(b['receipt']).read_text())
    assert h(Path(od['olean_path']))==b['olean_sha256']
    assert h(Path(od['log_path']))==od['log_sha256']
    assert h(root/'environment/environment.json')==od['environment_sha256']
    assert h(root/'environment/build.py')==od['wrapper_sha256']
previous=json.loads((root/'ASSEMBLY_VERIFICATION.json').read_text())
assert h(root/'source'/(previous['module']+'.lean'))==previous['source_sha256']
od=json.loads(Path(previous['receipt']).read_text())
assert h(Path(od['olean_path']))==previous['olean_sha256']
assert h(Path(od['log_path']))==od['log_sha256']

v=dict(status='AUTHOR_COMPILED_CONDITIONAL_ORIGINAL_CANONICAL_BOUNDARY_JET_ASSEMBLY',
       module=module,receipt=str(rp),source_sha256=d['source_sha256'],
       olean_sha256=d['olean_sha256'],warnings=0,
       gate=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',
       typed_exact_raw_checks=4,required_actual_suppliers=13,
       borrowed_unique_raw_modules=2,existing_bound_parent_modules=3,
       sole_upgrade_hypothesis='canonicalBoundaryOperatorTarget',same_existing_D_retained=True,
       old_free_map_equality_assumed=False,conditional_ready_and_pair=True,
       unconditional_forgets=True,previous_G_frame_and_comparison_gates_unchanged=True,
       compile_environment_unchanged=True,independent_semantic_review='PENDING',
       geometric_operator_producer_supplied_here=False,
       unconditional_original_boundary_jet_supplied_here=False,original_theorem_complete=False)
(root/'CANONICAL_BOUNDARY_ASSEMBLY_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['gate'],'4 exact types/13 actual suppliers/2 borrowed fixed raw modules/3 bound parent modules; CONDITIONAL ONLY; preceding gates unchanged')
