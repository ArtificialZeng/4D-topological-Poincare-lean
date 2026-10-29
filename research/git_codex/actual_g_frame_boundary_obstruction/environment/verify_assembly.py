#!/usr/bin/env python3
"""Verify conditional original assembly without changing the preceding gate."""
from pathlib import Path
import hashlib,json,re,subprocess

root=Path(__file__).resolve().parent.parent
gitroot=root.parents[2]
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module='OriginalMarkedComparisonAssembly'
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
assert len(re.findall(r'^ASSEMBLY_EXACT_RAW ',log,re.M))==4
assert len(re.findall(r'^ASSEMBLY_USES ',log,re.M))==13
g=re.search(r'ASSEMBLY_ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log)
assert g and g[1]=='6' and g[2]=='0' and g[3]=='0'

bindings=json.loads((root/'ASSEMBLY_SUPPLIERS.json').read_text())
cfg=json.loads((root/'environment/environment.json').read_text())
assert bindings['borrowing_needed'] is False
for b in bindings['suppliers']:
    obj=next(Path(p)/(b['module']+'.olean') for p in cfg['LEAN_PATH'].split(':')
             if (Path(p)/(b['module']+'.olean')).exists())
    assert str(obj)==b['object']
    for key,path in [('source_sha256','source'),('olean_sha256','object'),
                     ('receipt_sha256','receipt'),('source_snapshot_sha256','source_snapshot'),
                     ('log_sha256','log'),('environment_sha256','environment_snapshot')]:
        assert h(Path(b[path]))==b[key],(b['module'],key)
    assert not re.search(r'warning:|error:|sorryAx',Path(b['log']).read_text())

parent=root.parent/'actual_original_same_cap_boundary_frame'
for m,c in [('NormalizedMarkedComparisonTarget','6108889289faeef657ba94bb6ec6e9939df591da'),
            ('OriginalMarkedComparisonTarget','edb5fa547a445187a7707a8db5423706ad4a96b6')]:
    f=parent/'source'/(m+'.lean')
    assert subprocess.check_output(['git','show',c+':'+str(f.relative_to(gitroot))],cwd=gitroot)==f.read_bytes()

old=json.loads((root/'VERIFICATION.json').read_text())
for b in old['final_zero_warning_modules']:
    assert h(root/'source'/(b['module']+'.lean'))==b['source_sha256']
    od=json.loads(Path(b['receipt']).read_text())
    assert h(Path(od['olean_path']))==b['olean_sha256']
    assert h(Path(od['log_path']))==od['log_sha256']
    assert h(root/'environment/environment.json')==od['environment_sha256']
    assert h(root/'environment/build.py')==od['wrapper_sha256']

v=dict(status='AUTHOR_COMPILED_CONDITIONAL_ORIGINAL_COMPARISON_ASSEMBLY',
       module=module,receipt=str(rp),source_sha256=d['source_sha256'],
       olean_sha256=d['olean_sha256'],warnings=0,
       gate=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',
       typed_exact_raw_checks=4,required_actual_suppliers=13,
       bound_root_modules=len(bindings['suppliers']),comparison_hypothesis='normalizedMarkedComparisonTarget',
       additional_success_inputs=False,conditional_ready_and_pair=True,unconditional_forget=True,
       previous_G_frame_gate_and_sources_unchanged=True,compile_environment_unchanged=True,
       independent_semantic_review='PENDING',generic_comparison_producer_supplied_here=False,
       unconditional_original_comparison_supplied_here=False,original_theorem_complete=False)
(root/'ASSEMBLY_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['gate'],'4 exact types/13 actual suppliers/6 bound root modules; CONDITIONAL ONLY; preceding gate unchanged')
