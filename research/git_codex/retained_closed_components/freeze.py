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
for n,i in [('RetainedClosedComponents',3),('Audit',1)]:
    q=p/'build'/f'{n}-{i:03d}.json'
    r=json.loads(q.read_text())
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
assert re.search(r'^MODULE\tRetainedClosedComponents\t10$',audit,re.M)
assert re.search(r'^COUNT\t10$',audit,re.M)
assert 'retained.eq_1\tfalse\ttrue' in audit
version=json.loads((p/'build/toolchain-version.json').read_text())
assert version['exit_code']==0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']
assert version['environment_sha256']==eh
e=json.loads((p/'environment.json').read_text())
objects={}
for n in ['InstantPushClopenLocus','InstantPushComponents']:
    for d in e['LEAN_PATH'].split(':'):
        q=Path(d)/(n+'.olean')
        if q.exists():
            objects[n]={'path':str(q),'sha256':sha(q)}
            break
    assert n in objects,n
local_files=['RetainedClosedComponents.lean','Audit.lean','build.py','freeze.py',
    'environment.json','REPORT.md','.gitignore','build/toolchain-version.json']
local_files += [str(q.relative_to(p)) for q in sorted((p/'build').glob('*.json'))
                if str(q.relative_to(p)) not in local_files]
local_files += [str(q.relative_to(p)) for q in sorted((p/'build').glob('*.log'))]
files=[str((p/n).relative_to(repo)) for n in local_files]
source_files={str((p/n).relative_to(repo)):sha(p/n)
    for n in ['RetainedClosedComponents.lean','Audit.lean']}
d=Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek')
sources=[d/'DS-116-instant-push-clopen-locus/InstantPushClopenLocus.lean',
         d/'DS-115-instant-push-components/InstantPushComponents.lean']
ready={
    'task':'CX-RETAINED-CLOSED-COMPONENT-TOPOLOGY',
    'status':'AUTHOR_COMPILED_ALL_OWNED_STD3_AUDITED','ready_for_root_commit':True,
    'frozen_at':datetime.now(timezone.utc).isoformat(),'scope':str(p),
    'namespace':'Poincare4D.RetainedClosedComponents','mathematical_modules':['RetainedClosedComponents'],
    'definition':'retained A = {x | x in A and not IsCompact (connectedComponentIn A x)}',
    'main_theorems':['component_after_retaining','isClopen_preimage_retained','isClosed_retained',
        'isOpen_retained_inter','frontier_retained_subset','isClopen_retained_preimage'],
    'actual_input':'Locally connected ambient X, closed A, open B subset A, actual continuous H on I times A into A with H0=id and every strict-positive-time value in B.',
    'actual_output':'Retained set closed in X, clopen preimage in A, exact unchanged surviving A-components, retained intersect B open in X, frontier subset A minus B, and clopen pullback along continuous maps into A.',
    'component_equality_requires_H_or_LC':False,
    'LC_A_T2_or_desired_clopen_frontier_component_input':False,
    'source_files':source_files,'files':files,
    'file_sha256':{str((p/n).relative_to(repo)):sha(p/n) for n in local_files},
    'all_paths':[str(p/n) for n in local_files]+[str(p/'READY_FOR_COMMIT.json')],
    'build':receipts[0],'audit':{**receipts[1],'owned_declarations':10,
        'counts':{'RetainedClosedComponents':10},'explicit_declarations':9,
        'generated_declarations':['retained.eq_1'],'includes_generated_private_internal':True,
        'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],
        'rejects':['owned axioms','unsafe','partial','implementedBy']},
    'primary_receipt':receipts[0]['receipt_path'],'audit_receipt':receipts[1]['receipt_path'],
    'toolchain':version,'selected_existing_dependency_objects':objects,
    'selected_dependency_source_sha256':{str(q):sha(q) for q in sources},
    'dependency_hosts':{'DS116':'11a588e78 (root-provided prefix)',
        'DS115':'e1da8067f40d37c625e021314bf5465fac2ff270'},
    'remaining':['SAME original-R closed-tail/regular-level specialization (root consumer).',
        'Compact deleted-union/changed-region bound and actual collar correspondence.',
        'Physical-end component injectivity, actual handle exchanges and subsequent topology.',
        'Proper product and original topological Poincare theorem.'],
    'no_git_index_state_engine_global_environment_or_old_source_edits':True,
    'dependency_rebuilds_or_duplicate_provider_proofs':False,
    'independent_semantic_acceptance':'Root task; not claimed by author audit.',
    'original_theorem_complete':False,
}
q=p/'READY_FOR_COMMIT.json';q.write_text(json.dumps(ready,indent=2)+'\n')
print('FROZEN',q,'SHA256',sha(q))
print('MATH003 EMPTY; FIRST ALL-OWNED AUDIT001 PASS 10 STANDARD3 INCLUDING GENERATED')
