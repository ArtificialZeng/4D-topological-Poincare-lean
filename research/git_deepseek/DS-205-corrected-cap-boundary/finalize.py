from pathlib import Path
import hashlib, json, re
from datetime import datetime, timezone
p=Path(__file__).resolve().parent
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
mods=['CorrectedCapBoundaryTarget','CorrectedCapBoundary','CorrectedCapBoundaryConsumers','AuditCorrectedCapBoundary']
start=json.loads((p/'provenance/RECOVERY_START.json').read_text())
receipts=[]
for n in mods:
 r=json.loads((p/'build'/f'{n}-001.json').read_text())
 assert r['exit_code']==0 and r['source_stable']
 assert sha(p/f'{n}.lean')==r['source_sha256']==start['source_sha256'][f'{n}.lean']
 assert sha(Path(r['olean_path']))==r['olean_sha256']
 assert sha(p/'environment.json')==r['environment_sha256']
 assert sha(Path(r['log_path']))==r['log_sha256']
 assert sha(Path(r['source_snapshot']))==r['source_snapshot_sha256']==r['source_sha256']
 log=Path(r['log_path']).read_text()
 assert not re.search(r'^.*\.lean:[0-9]+:[0-9]+: (?:warning|error):',log,re.MULTILINE)
 receipts.append({'module':n,'receipt':str(p/'build'/f'{n}-001.json'),'source_sha256':r['source_sha256'],'olean_sha256':r['olean_sha256'],'seconds':r['seconds'],'warnings':0})
log=(p/'build/AuditCorrectedCapBoundary-001.log').read_text()
assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
count=int(re.search(r'^COUNT\t([0-9]+)$',log,re.MULTILINE).group(1))
env=json.loads((p/'environment.json').read_text())
supplier=env['precompiled_reuse']
assert sha(Path(supplier['cap_boundary_trace_source']))==supplier['cap_boundary_trace_source_sha256']
assert sha(Path(supplier['cap_boundary_trace_olean']))==supplier['cap_boundary_trace_olean_sha256']
(p/'TARGET_FREEZE.json').write_text(json.dumps({'target':'Poincare4D.CorrectedCapBoundaryTargets.capBoundaryTarget','source':'CorrectedCapBoundaryTarget.lean','sha256':sha(p/'CorrectedCapBoundaryTarget.lean'),'unchanged_from_DeepSeek_target':True,'receipt':'build/CorrectedCapBoundaryTarget-001.json'},indent=2)+'\n')
now=datetime.now(timezone.utc).isoformat()
v={'task':'DS-205-CORRECTED-CAP-BOUNDARY','status':'EXISTING_CLAUDE_THEOREM_API_ADAPTER_COMPILED_STD3_SAFETY_PASS','verified_at':now,'full_task_raw_target_proved':True,'new_cap_geometry_proof':False,'progress_counting':'Reuse/API adapter only; do not count existing cap geometry twice','original_freedman_theorem_complete':False,'human_expert_review':'NOT_REVIEWED','independent_semantic_review':'Existing supplier and adapter dependency identified; not a new geometry review','attribution':{'underlying_cap_geometry':'Claude: ActualBoundaryTrace.cap_mem_boundary_iff','lookup_adapter_and_Target_Main_Consumers_compilation':'DeepSeek','all_owned_audit_and_packaging_recovery':'Codex'},'theorem':'Poincare4D.CorrectedCapBoundary.cap_boundary','frozen_target_and_Main_unchanged':True,'all_owned_logical_declarations':count,'axiom_allowlist':['propext','Classical.choice','Quot.sound'],'all_owned_safety':'PASS','successful_current_compiles':receipts,'reused_supplier':supplier,'commit_sha':None,'commit_owner':'root','next_real_gap':'Parent-block boundary theorem remains missing; this adapter does not prove it'}
(p/'FINAL_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
report='''# DS205 recovery: corrected-cap boundary API adapter

The exact frozen raw target and expanded consumer compile on official Lean 4.35.0. Target001, Main001, Consumers001 and Audit001 all exit 0 with zero warnings. The executed module-provenance gate covers all owned logical declarations, including private/generated declarations if any, with only `propext`, `Classical.choice`, `Quot.sound`; it rejects owned axioms, unsafe/partial declarations and implemented-by overrides.

## Attribution and mathematical accounting

**Claude proved the underlying cap geometry. DeepSeek discovered/reused its API and compiled this adapter. Codex recovered the stopped handoff, compiled the existing audit and packaged receipts.** This is reuse, not a new proof of cap geometry. No cap-geometric completion increment should be credited twice.

The exact existing supplier is `Poincare4D.ActualBoundaryTrace.cap_mem_boundary_iff`, in `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_4d_boundary_trace/CapBoundaryTrace.lean`. It proves the whole corrected-cap boundary condition as membership in the range of `cofaceParam`. DeepSeek's adapter composes that theorem with `ActualMultiChildFramed.cofaceParam_normal` and `ActualBoundaryTrace.mem_range_cofaceParam_of_normal`, then unfolds the existing literal `boundarySet`. It covers all child points, including seam and normal rim; no target-boundary or interior premise is added. The original existing cap and compact handles remain unchanged.

## Exact exported theorem

`Poincare4D.CorrectedCapBoundary.cap_boundary`

```lean
∀ (n : Nat) (sign : Fin n → Bool) (k : Fin n) (q : Nat) (x : CompactHandle q),
  (‖((cap sign k q x).1 : Plane)‖ = FiniteKinkPorts.outerRadius n ∨
    ‖((cap sign k q x).2 : Plane)‖ = normalRadius) ↔
  ‖(x.2 : Plane)‖ = normalRadius
```

The original frozen target alias and separately expanded exact binders both have compiled consumers. The `n = 0` case is allowed and has no `k : Fin 0`. No extra assumption replaces the whole child compact handle by an unglued subset.

## Recovery and reproducibility

PIDs 9215/9213 were absent before recovery. All four existing mathematical Lean source files are byte-identical to the handoff. The stale copied DS204 `finalize.py` was identified before execution and preserved at `provenance/DeepSeek-finalize-original.py.txt`; only packaging code was corrected. The existing DeepSeek draft probes, build logs and source snapshots remain preserved. No supplier dependency was rebuilt or changed.

Each successful receipt records exact source snapshot/log/object hashes and the official compiler command. `finalize.py` checks current source/object/log/environment consistency and the reused Claude source/object hashes, then emits `FINAL_VERIFICATION.json` and `READY_FOR_COMMIT.json`.

## Remaining mathematics

The parent-block boundary theorem remains missing. This packet does not establish it, an infinite-design boundary theorem, Casson-handle standardness, DET or the original four-dimensional topological Poincaré theorem. No new independent peer/human semantic acceptance is asserted. Root should tell the parent-boundary worker to reuse the existing cap/NodeBoundaryTrace suppliers rather than reprove them.

No Git operation, public push, other-scope write or new model process was performed by the recovery author. Root owns the host commit and integration.
'''
(p/'REPORT.md').write_text(report)
(p/'HANDOFF.json').write_text(json.dumps({'task':v['task'],'status':v['status'],'theorem':v['theorem'],'attribution':v['attribution'],'receipt':'FINAL_VERIFICATION.json','manifest':'READY_FOR_COMMIT.json','commit_sha':None,'commit_owner':'root','source_changes':'None: Target, Main, Consumers and Audit byte-identical','missing':'Parent-block boundary theorem; no new cap geometry credited'},indent=2)+'\n')
root=p.parents[2]
files=sorted(x for x in p.rglob('*') if x.is_file() and 'objects' not in x.relative_to(p).parts and '__pycache__' not in x.relative_to(p).parts and x.name!='READY_FOR_COMMIT.json')
manifest={**v,'files':[str(x.relative_to(root)) for x in files]+[str((p/'READY_FOR_COMMIT.json').relative_to(root))],'file_sha256':{str(x.relative_to(root)):sha(x) for x in files}}
(p/'READY_FOR_COMMIT.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('PACKAGED',len(files)+1,'files,',count,'owned declarations; sources/objects/receipts stable')
