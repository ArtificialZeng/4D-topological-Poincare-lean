from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

p=Path(__file__).resolve().parent
repo=p.parents[2]
def sha(q): return hashlib.sha256(q.read_bytes()).hexdigest()
eh=sha(p/'environment.json')
receipts=[]
for n,i in [('RetainedInstantPushDensity',2),('Audit',1)]:
    q=p/'build'/f'{n}-{i:03d}.json';r=json.loads(q.read_text())
    assert r['exit_code']==0 and r['source_stable']
    assert sha(p/(n+'.lean'))==r['source_sha256']==r['source_sha256_after']
    assert r['environment_sha256']==eh and sha(Path(r['log_path']))==r['log_sha256']
    assert sha(Path(r['olean_path']))==r['olean_sha256']
    if n!='Audit':
        assert Path(r['log_path']).read_bytes()==b''
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implementedBy)\b',
                             (p/(n+'.lean')).read_text())
    receipts.append({**r,'receipt_path':str(q),'receipt_sha256':sha(q)})
audit=Path(receipts[1]['log_path']).read_text()
assert re.search(r'^MODULE\tRetainedInstantPushDensity\t3$',audit,re.M)
assert re.search(r'^COUNT\t3$',audit,re.M)
version=json.loads((p/'build/toolchain-version.json').read_text())
assert version['exit_code']==0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']
assert version['environment_sha256']==eh
e=json.loads((p/'environment.json').read_text());objects={}
for n in ['RetainedClosedComponents','InstantPushClopenLocus','InstantPushComponents']:
    for d in e['LEAN_PATH'].split(':'):
        q=Path(d)/(n+'.olean')
        if q.exists():
            objects[n]={'path':str(q),'sha256':sha(q)};break
    assert n in objects,n
local_files=['RetainedInstantPushDensity.lean','Audit.lean','build.py','freeze.py',
    'environment.json','REPORT.md','.gitignore','build/toolchain-version.json']
local_files += [str(q.relative_to(p)) for q in sorted((p/'build').glob('*.json'))
                if str(q.relative_to(p)) not in local_files]
local_files += [str(q.relative_to(p)) for q in sorted((p/'build').glob('*.log'))]
files=[str((p/n).relative_to(repo)) for n in local_files]
source_files={str((p/n).relative_to(repo)):sha(p/n)
    for n in ['RetainedInstantPushDensity.lean','Audit.lean']}
d=Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek')
sources=[p.parent/'retained_closed_components/RetainedClosedComponents.lean',
    d/'DS-116-instant-push-clopen-locus/InstantPushClopenLocus.lean',
    d/'DS-115-instant-push-components/InstantPushComponents.lean']
ready={
    'task':'CX-RETAINED-INSTANT-PUSH-DENSITY',
    'status':'AUTHOR_COMPILED_ALL_OWNED_STD3_AUDITED','ready_for_root_commit':True,
    'frozen_at':datetime.now(timezone.utc).isoformat(),'scope':str(p),
    'namespace':'Poincare4D.RetainedInstantPushDensity',
    'mathematical_modules':['RetainedInstantPushDensity'],
    'main_theorems':['instant_push_mem_retained','closure_retained_inter','retained_eq_closure_interior'],
    'actual_input':'SAME locally connected ambient X, closed A, open B subset A, continuous H on I times A into A with H0=id and strict-positive-time range in B.',
    'actual_output':'All times of H preserve retained membership; closure(retained A intersect B)=retained A; retained A=closure(interior(retained A)).',
    'whole_trajectory_theorem_requires_only_TopologicalSpace_X_and_H0':True,
    'LC_A_T2_or_desired_membership_density_component_input':False,
    'source_files':source_files,'files':files,
    'file_sha256':{str((p/n).relative_to(repo)):sha(p/n) for n in local_files},
    'all_paths':[str(p/n) for n in local_files]+[str(p/'READY_FOR_COMMIT.json')],
    'build':receipts[0],'audit':{**receipts[1],'owned_declarations':3,
        'counts':{'RetainedInstantPushDensity':3},'includes_generated_private_internal':True,
        'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],
        'rejects':['owned axioms','unsafe','partial','implementedBy']},
    'primary_receipt':receipts[0]['receipt_path'],'audit_receipt':receipts[1]['receipt_path'],
    'toolchain':version,'selected_existing_dependency_objects':objects,
    'selected_dependency_source_sha256':{str(q):sha(q) for q in sources},
    'dependency_hosts':{'G':'6bf06bcf6 (root-provided prefix)',
        'DS116':'11a588e78 (root-provided prefix)',
        'DS115':'e1da8067f40d37c625e021314bf5465fac2ff270'},
    'remaining':['SAME original-R filled-hull/closed-tail complement and interior identities (root consumer).',
        'Compact changed-region bound, actual collar correspondence and end-component injectivity.',
        'Handle exchanges, proper product and original topological Poincare theorem.'],
    'no_git_index_state_engine_global_environment_or_old_source_edits':True,
    'dependency_rebuilds_or_duplicate_provider_proofs':False,
    'independent_semantic_acceptance':'Root task; not claimed by author audit.',
    'original_theorem_complete':False,
}
q=p/'READY_FOR_COMMIT.json';q.write_text(json.dumps(ready,indent=2)+'\n')
print('FROZEN',q,'SHA256',sha(q))
print('MATH002 EMPTY; FIRST ALL-OWNED AUDIT001 PASS 3 STANDARD3')
