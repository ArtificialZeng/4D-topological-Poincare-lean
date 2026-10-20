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
for n in ['ActualControlledFilledExhaustion','Audit']:
    q=p/'build'/f'{n}-001.json'
    r=json.loads(q.read_text())
    assert r['exit_code']==0 and r['source_stable']
    assert sha(p/(n+'.lean'))==r['source_sha256']==r['source_sha256_after']
    assert r['environment_sha256']==eh
    assert sha(Path(r['log_path']))==r['log_sha256']
    if n!='Audit':
        assert Path(r['log_path']).read_bytes()==b''
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implementedBy)\b',
                             (p/(n+'.lean')).read_text())
    receipts.append({**r,'receipt_path':str(q),'receipt_sha256':sha(q),
        'olean_path':str(p/'objects'/(n+'.olean')),
        'olean_sha256':sha(p/'objects'/(n+'.olean'))})
audit=Path(receipts[1]['log_path']).read_text()
assert re.search(r'^MODULE\tActualControlledFilledExhaustion\t1$',audit,re.M)
assert re.search(r'^COUNT\t1$',audit,re.M)
version=json.loads((p/'build/toolchain-version.json').read_text())
assert version['exit_code']==0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']
assert version['environment_sha256']==eh
e=json.loads((p/'environment.json').read_text())
objects={}
for n in ['ControlledFilledExhaustion','ActualFilledEndComponents','OriginalCompactEndControl',
          'FilledHullCompact','OriginalCountableMorseDecomposition','ControlledExhaustion']:
    for d in e['LEAN_PATH'].split(':'):
        q=Path(d)/(n+'.olean')
        if q.exists():
            objects[n]={'path':str(q),'sha256':sha(q)}
            break
    assert n in objects,n
local_files=['ActualControlledFilledExhaustion.lean','Audit.lean','compile.py','freeze.py',
    'environment.json','REPORT.md','.gitignore','build/toolchain-version.json',
    'build/ActualControlledFilledExhaustion-001.json','build/ActualControlledFilledExhaustion-001.log',
    'build/Audit-001.json','build/Audit-001.log']
files=[str((p/n).relative_to(repo)) for n in local_files]
source_files={str((p/n).relative_to(repo)):sha(p/n)
    for n in ['ActualControlledFilledExhaustion.lean','Audit.lean']}
b=p.parent
provider=Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-114-controlled-filled-exhaustion')
sources=[provider/'ControlledFilledExhaustion.lean',
    b/'actual_improved_compact_end_components/OriginalCompactEndControl.lean',
    b/'actual_improved_compact_end_components/ActualFilledEndComponents.lean']
ready={
    'task':'CX-ACTUAL-CONTROLLED-FILLED-EXHAUSTION',
    'status':'AUTHOR_COMPILED_ALL_OWNED_STD3_AUDITED','ready_for_root_commit':True,
    'frozen_at':datetime.now(timezone.utc).isoformat(),'scope':str(p),
    'namespace':'Poincare4D.ActualControlledFilledExhaustion',
    'mathematical_modules':['ActualControlledFilledExhaustion'],
    'main_theorem':'exists_original_controlled_filled_exhaustion',
    'actual_input':'SAME OriginalRealization R and its existing native manifold context only.',
    'actual_output':'Strict cofinal k from zero; separate CompactExhaustion E prime equals filledHull of original selected sublevels and dominates old stages; all FIVE SAME consecutive controls; every new tail nonempty; exact old surviving components/noncompact closure; BOTH literal ends and an escaping point beyond next new stage with BOTH whole original trajectories in the same component.',
    'no_new_control_compactness_component_or_trajectory_input':True,
    'original_R_function_exhaustion_eq_maps_and_realization_unchanged':True,
    'source_files':source_files,'files':files,
    'file_sha256':{str((p/n).relative_to(repo)):sha(p/n) for n in local_files},
    'all_paths':[str(p/n) for n in local_files]+[str(p/'READY_FOR_COMMIT.json')],
    'build':receipts[0],'audit':{**receipts[1],'owned_declarations':1,
        'counts':{'ActualControlledFilledExhaustion':1},
        'includes_generated_private_internal':True,
        'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],
        'rejects':['owned axioms','unsafe','partial','implementedBy']},
    'primary_receipt':receipts[0]['receipt_path'],'audit_receipt':receipts[1]['receipt_path'],
    'toolchain':version,'selected_existing_dependency_objects':objects,
    'selected_dependency_source_sha256':{str(q):sha(q) for q in sources},
    'dependency_hosts':{'DS114':'17148c808ad4bbd5ff5943eeaacac1065d0bd690',
        'actual_native_topology_and_component_paths':'259258ff9172b84e9f5c4d4b882de60d4c46f5e7',
        'filled_hull':'95004bd03a2a985a3f1cc837b17e899145c94c8d'},
    'remaining':['Regular-frontier/closed-tail collar correspondence (root separate work).',
        'Component injectivity and actual finite handle exchanges.',
        'Subsequent relative group/H2/frontier improvements, collared triads and relative 2/3 presentation.',
        'Working-middle SC, cancellation, proper product and original topological Poincare theorem.'],
    'no_git_index_state_engine_global_environment_or_old_source_edits':True,
    'dependency_rebuilds_or_duplicate_selection_trajectory_proofs':False,
    'independent_semantic_acceptance':'Root task; not claimed by author audit.',
    'original_theorem_complete':False,
}
q=p/'READY_FOR_COMMIT.json'
q.write_text(json.dumps(ready,indent=2)+'\n')
print('FROZEN',q,'SHA256',sha(q))
print('FIRST MATH001 EMPTY; FIRST ALL-OWNED AUDIT001 PASS 1 STANDARD3')
