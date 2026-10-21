#!/usr/bin/env python3
"""Record actual selected high-pair proof evidence after the complete owned gate."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
v=json.loads((root/'build/verification.json').read_text());assert v['status']=='PASS'
config=json.loads((root/'environment/environment.json').read_text())
bindings=json.loads((root/'environment/supplier_bindings.json').read_text())
freeze=json.loads((root/'TARGET_FREEZE.json').read_text())
assert sha(root/'source/NativeHighPairTarget.lean')==freeze['source_sha256']==v['target_sha256']
base=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
dg=base/'differential-geometry/DifferentialGeometry/Topology/Morse'
mathlib=base/'formal/.lake/packages/mathlib'
cli4=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/cancel_original_morse_data')
openend=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_end_neighborhood')
dual=worktree/'research/git_codex/native_negative_dual'
task=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-CODEX1-DUAL-HIGH-PAIR-CANCELLATION/TASK.md')
owned={p.stem for p in (root/'source').glob('*.lean')}
imports={p.stem:re.findall(r'^import\s+(\S+)',p.read_text(),re.M) for p in (root/'source').glob('*.lean')}
banks=[pathlib.Path(p) for p in config['LEAN_PATH'].split(':')]+[pathlib.Path(config['lean']).parent.parent/'lib/lean']
modules=(set(sum(imports.values(),[]))-owned)|{'NativeFiniteDisjointCancelTarget','NativeNegativeDualStrip','NativeNegativeDualFlow','CancelOriginalAmbient','CancelOriginalSublevels'}
suppliers=[]
for name in sorted(modules):
    relative=pathlib.Path(name.replace('.','/'))
    obj=next((p/relative.with_suffix('.olean') for p in banks if (p/relative.with_suffix('.olean')).is_file()),None)
    assert obj,'Missing imported/API object '+name
    item={'module':name,'actual_read_only_object':str(obj),'object_sha256':sha(obj)}
    candidates=[obj.parent.parent/'source'/(name+'.lean'),obj.parent.parent/(name+'.lean'),mathlib/relative.with_suffix('.lean'),base/'differential-geometry'/relative.with_suffix('.lean')]
    source=next((p for p in candidates if p.is_file()),None)
    if source:
        item.update({'source':str(source),'source_sha256':sha(source)})
        matches=[]
        for receipt in (source.parent.parent/'build').glob(name+'-*.json'):
            r=json.loads(receipt.read_text())
            if r.get('exit_code')==0 and r.get('source_sha256')==sha(source) and r.get('olean_sha256')==sha(obj):
                matches.append({'path':str(receipt),'sha256':sha(receipt)})
        item['matching_actual_compiler_receipts']=matches
        if name in {'NativeFiniteDisjointCancelTarget','NativeNegativeDualStrip','NativeNegativeDualFlow','NativeNegativeDualFinal','NativeOpenEndPair','CancelOriginalOpenEndsCore','CancelOriginalAmbient','CancelOriginalSublevels'}:
            assert matches,'Required supplier receipt mismatch '+name
    suppliers.append(item)
originals=[(task,'Exact assigned task; no all-pair selection authorization'),
(dg/'Cancellation/CancelFunction.lean','Pinned standard actual handle cancellation reference'),
(dg/'Rearrangement/NegDual.lean','Pinned dual ModifiedWithin/MorseStrip and critical-point negation facts, reused through completed owned namespace port'),
(dg/'Rearrangement/MonotoneShift.lean','Germ congruence: criticality307, nondegeneracy326, native index334'),
(dg/'Strip/Defs.lean','MorseStrip27 and ModifiedWithin35: actual regular endpoints and interval-control semantics'),
(dual/'source/NativeNegativeDualStrip.lean','Deterministic actual same-W reversed strip, unchanged R/Rprime/r0/rm'),
(dual/'source/NativeNegativeDualFlow.lean','Deterministic actual same-W time-reversed native/five flow'),
(openend/'source/NativeOpenEndPair.lean','Actual root producer internally chooses cone, K, G and assembled-field flow, with genuinely open physical-end equality'),
(cli4/'source/CancelOriginalOpenEndsCore.lean','Existing literal originalMorseData_of_ambient_open:50; reuse only, no countable patch reproof'),
(cli4/'source/CancelOriginalAmbient.lean','Existing critical_five_iff_native:24 used for actual boundary-bearing W'),
(pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/native_finite_disjoint_cancel/source/NativeFiniteDisjointCancelTarget.lean'),'RawCancelPair:23, internally assembled here from exact actual negative data'),
(mathlib/'Mathlib/Topology/Maps/Proper/CompactlyGenerated.lean','Properness from continuous compact preimages:29')]
for p,_ in originals:assert p.is_file(),p
receipts=v['current_successful_receipts']
rows=[]
for module in ['NativeHighPairTarget','NativeHighPairCancel','NativeHighPairWindowConsumers','NativeHighPairPreservation','NativeHighPairConsumers','AuditHighPair']:
    p=pathlib.Path(receipts[module]['receipt'])
    rows.append(f'| `{module}` | [build/{p.name}]({p}) | 0 |')
report=f'''# CX-CODEX1-DUAL-HIGH-PAIR-CANCELLATION — both checkpoints complete

All three frozen raw targets are proved from their stated **already selected high-pair** inputs. They construct actual cancellation on the same original W, return to the original numerical window (a,b), preserve one genuinely open neighbourhood of both literal physical ends, and preserve the existing OriginalMorseData with the same f₀/f₁ when that record is supplied. No reversed RawCancelPair, cone, C/K/G, assembled flow, successful modification or open-neighbourhood certificate is a raw input. No Boundaryless premise on W is used.

The remaining geometric assumptions are explicit: original chart indices p=5 and q=4; ε>0; `nativeGoodPairAt ε p q hp hq` on the deterministic `reversedFlow hM D F`; original radius inequalities r₀²<2ε and 8ε<rm²; and the dual height gap −g(p)+2ε<−g(q). Original smooth g, a<b, the actual original MorseStrip, D and F are also inputs. **This packet selects no pair and proves no all-pair normalization.**

All writes are restricted to this new exclusive scope. No Git, model calls, pushes, other-worktree writes, predecessor changes, integration edits, dependency rebuilds or account/API/billing changes occurred. Commit SHA: none; coordinator commits. User-reported dependency commits are recorded separately from actual hash checks: task `0d12fc277`, negative dual `02b681469`, original cancellation `b3e44ddee`, root open-end `400cd4d3f`, CLI4 OriginalMorse `1cfbfbb8a`.

## Freeze and actual checkpoints

All three targets were written and compiled together in Target001 **before any proof module was written**. Frozen source SHA256: `{v['target_sha256']}`. The original file remains unchanged. Harmless unused-binder/overlapping-instance lints are preserved; the printed raw signatures have the intended single Hausdorff context and visibly list all geometric inputs. See [TARGET_FREEZE.json]({root/'TARGET_FREEZE.json'}).

Checkpoint1, [CHECKPOINT01.json]({root/'CHECKPOINT01.json'}), binds the real high-pair cancellation and the expanded original-input window consumer. `dualRawCancelPair` internally assembles exactly the deterministic reversedStrip/reversedFlow at height −g and window (−b,−a). Its chart/rm inequalities are definitionally the original inequalities. Its proved actual indices are 0 and 1 from the old indices 5 and 4. There is no separately selected existential reversal. The real root `nativeOpenEndPairTarget_holds` produces the reversed modified k, its cancellation laws and an actual open end neighbourhood O. The output h is literally −k. Pinned negation facts give ModifiedWithin g a b h, the actual MorseStrip h a b and no critical point with h-value in (a,b). Negating values preserves equality on that same O; bottom and top are the literal original physical sets, not exchanged faces.

Checkpoint2, [CHECKPOINT02.json]({root/'CHECKPOINT02.json'}), uses **that same h**. New native criticality is exactly old native criticality outside the original open window. Both strips' endpoint-regularity fields handle g=a,b explicitly; pointwise endpoint equality is never used as a replacement for derivative equality. Outside the original closed window the actual ModifiedWithin equality holds on an open neighbourhood. Thus every survivor retains its germ, nondegeneracy and native Morse index. In particular both selected p and q really cease to be native critical points, as exposed in the expanded consumer.

For every c, `{{x | h x≤c}} ⊆ {{x | g x≤max c b}}`: in the old open window, g<b; off it, h=g. Closedness of each new sublevel and old compact sublevels therefore give new compact sublevels. Properness follows from compact preimages. **No compact-sublevel premise for −g is assumed or inferred.**

The local `AmbientPreserved` bridge reuses CLI4's existing `originalMorseData_of_ambient_open` helper. Constant a/b families here are only type parameters of that already proved record mapper; no countable assembly, locally finite family or schedule is asserted or reproved. The literal existing OriginalMorseData retains f₀/f₁ and all their old smooth/proper/Morse fields. Its three neighbourhoods are exactly the corresponding old neighbourhoods intersected with O. The expanded consumer explicitly proves these three equations, along with the open-end inclusion/equality, properness, compact sublevels and survivor equations.

## Official435 receipts and complete gate

| Module | Current source-bound receipt | Exit |
|---|---|---|
{chr(10).join(rows)}

The exact raw window, survivor and original-Morse targets and both expanded original-input consumers all compile. The all-owned audit covers every one of the {v['owned_declaration_count']} declarations in all {v['owned_module_count']} owned modules, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlapping subsets). Every transitive axiom dependency is among propext, Classical.choice, Quot.sound. Owned axioms, unsafe/partial declarations and implementedBy declarations are rejected.

[build/verification.json]({root/'build/verification.json'}) checks all {v['compiler_attempts_checked']} actual compiler attempts, frozen source and Target001 receipt, all source snapshots/logs/environment hashes, all current object hashes, exact consumer coverage and module/declaration counts. It also revalidates actual prior supplier source/object/success-receipt bindings. Official compiler version: `{v['official_compiler']['version_output']}`. Each build has a 240-second timeout and finite heartbeat limits. Re-run `python3 environment/verify_receipts.py` from this scope; compile an owned module from the worktree root with `python3 research/git_codex/native_high_pair_cancel/environment/build.py MODULE`.

The single failed Preservation001 attempt is preserved with its complete log and source snapshot. It exposed a rewrite through set membership in the sublevel-containment proof. Preservation002 explicitly reduces membership to the scalar inequality before rewriting; all subsequent accepted source receipts are exit 0. No failure evidence was deleted or overwritten.

[PROVENANCE.json]({root/'PROVENANCE.json'}) records read-only suppliers and exact source/object/receipt hashes. [HANDOFF_FINAL.json]({root/'HANDOFF_FINAL.json'}) identifies the final consumers and receipt paths. `ARTIFACTS.json` is the final scoped file manifest; object files are hash-recorded evidence, not requested commit paths.

## Honest remaining scope

No further gap remains for these three frozen targets **beyond their stated selected-pair geometric inputs**. Producing such pairs in arbitrary original data, all-pair selection, disjoint/locally finite window scheduling, full 0/5 removal, normalization N, DET/W11, proper product and the original Poincare theorem remain open and are not claimed here.
'''
(root/'REPORT.md').write_text(report)
status='ALL_THREE_EXACT_SELECTED_HIGH_PAIR_TARGETS_PROVED; BOTH_CHECKPOINTS_AND_ALL_OWNED_STD3_SAFETY_PASS'
result={'task':'CX-CODEX1-DUAL-HIGH-PAIR-CANCELLATION','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':str(root),'status':status,'theorems':{'window':'Poincare4D.NativeRelativeCriticalSwap.NativeHighPairCancel.nativeHighPairCancelTarget_holds','survivors':'Poincare4D.NativeRelativeCriticalSwap.NativeHighPairPreservation.nativeHighPairSurvivorTarget_holds','original_morse':'Poincare4D.NativeRelativeCriticalSwap.NativeHighPairPreservation.nativeHighPairOriginalMorseTarget_holds','expanded_consumer':'Poincare4D.NativeRelativeCriticalSwap.NativeHighPairConsumers.expanded_original_morse_consumer'},'target_source':str(root/'source/NativeHighPairTarget.lean'),'target_sha256':v['target_sha256'],'temporary_core_hypotheses':[],'remaining_gap_for_frozen_targets':None,'explicit_raw_geometric_assumptions':freeze['explicit_remaining_geometric_inputs'],'proof_route':'Internally assemble actual deterministic negative RawCancelPair; invoke actual root open-end producer; negate final function back to original window. Prove single-window native survivor/germ/index and old-g sublevel control. Reuse CLI4 generic open-end OriginalMorseData mapper through a local bridge, with the same f0/f1 and explicit neighborhood intersections.','no_sublevel_inference_for_negative_g':True,'no_countable_patch_reproof':True,'no_boundaryless_W':True,'original_apis':[{'path':str(p),'sha256':sha(p),'use':use} for p,use in originals],'actual_import_and_api_suppliers':suppliers,'supplier_binding_verification':v['supplier_binding_verification'],'imports':imports,'official_compiler':v['official_compiler'],'environment':{'path':str(root/'environment/environment.json'),'sha256':sha(root/'environment/environment.json')},'build_wrapper':{'path':str(root/'environment/build.py'),'sha256':sha(root/'environment/build.py'),'timeout_seconds':240,'autoImplicit':False,'finite_heartbeat_limits':True},'owned_receipts':receipts,'verification':{'path':str(root/'build/verification.json'),'sha256':sha(root/'build/verification.json'),'verifier':str(root/'environment/verify_receipts.py'),'verifier_sha256':sha(root/'environment/verify_receipts.py')},'audit_counts':{k:v[k] for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','module_counts']},'compiler_attempts_checked':v['compiler_attempts_checked'],'failed_compiler_receipts':[{'path':p,'sha256':sha(pathlib.Path(p))} for p in v['failure_receipts']],'upstream_host_commits_user_reported':bindings['host_commits_user_reported'],'commit_sha':None,'actions':'All writes confined to assigned new scope. No Git, model calls, other-worktree writes, integration edits, dependency rebuilds, account/API/billing change or push.','remaining_global_inputs':['high-pair selection and actual geometric good pairs on arbitrary original data','disjoint and locally finite window scheduling','full 0/5 removal and normalization N','DET/W11 and proper product','original Poincare theorem'],'report':{'path':str(root/'REPORT.md'),'sha256':sha(root/'REPORT.md')}}
(root/'PROVENANCE.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
freeze.update({'status':status,'checkpoint1_receipt':receipts['NativeHighPairCancel']['receipt'],'checkpoint1_expanded_consumer':receipts['NativeHighPairWindowConsumers']['receipt'],'checkpoint2_and_original_morse_receipt':receipts['NativeHighPairPreservation']['receipt'],'expanded_original_morse_consumer_receipt':receipts['NativeHighPairConsumers']['receipt'],'all_owned_gate_receipt':receipts['AuditHighPair']['receipt'],'verification':str(root/'build/verification.json'),'temporary_core_hypotheses':[],'remaining_gap_for_frozen_targets':None})
(root/'TARGET_FREEZE.json').write_text(json.dumps(freeze,indent=2)+'\n')
checkpoint=json.loads((root/'CHECKPOINT02.json').read_text())
checkpoint.update({'status':'EXACT_SURVIVORS_SUBLEVELS_LITERAL_ORIGINAL_MORSE_AND_EXPANDED_CONSUMER_COMPLETE; ALL_OWNED_GATE_PASS','expanded_consumer_receipt':receipts['NativeHighPairConsumers']['receipt'],'all_owned_gate_receipt':receipts['AuditHighPair']['receipt']})
(root/'CHECKPOINT02.json').write_text(json.dumps(checkpoint,indent=2)+'\n')
handoff={'task':result['task'],'status':status,'theorems':result['theorems'],'target_freeze':str(root/'TARGET_FREEZE.json'),'checkpoint1':str(root/'CHECKPOINT01.json'),'checkpoint2':str(root/'CHECKPOINT02.json'),'current_successful_receipts':receipts,'verification':result['verification'],'audit_counts':result['audit_counts'],'remaining_gap_for_frozen_targets':None,'explicit_raw_geometric_assumptions':result['explicit_raw_geometric_assumptions'],'temporary_core_hypotheses':[],'remaining_global_inputs':result['remaining_global_inputs'],'report':result['report'],'provenance':{'path':str(root/'PROVENANCE.json'),'sha256':sha(root/'PROVENANCE.json')},'final_manifest':str(root/'ARTIFACTS.json'),'commit_sha':None,'commit_policy':'No Git; coordinator commits. No ordinary review wait taken.'}
(root/'HANDOFF_FINAL.json').write_text(json.dumps(handoff,indent=2,ensure_ascii=False)+'\n')
# Acyclic final manifest: exclude itself, final manifest check and generated objects.
files=sorted(p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts and p not in [root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'])
manifest={'task':result['task'],'scope':str(root),'status':status,'commit_sha':None,'no_git_used':True,'manifest_excludes_itself_and_packet_check':True,'commit_paths':[str(p.relative_to(worktree)) for p in files],'files':[{'path':str(p.relative_to(worktree)),'sha256':sha(p)} for p in files],'objects_not_requested_for_commit':[{'path':str(p),'sha256':sha(p)} for p in sorted((root/'objects').glob('*.olean'))],'remaining_gap_for_frozen_targets':None,'explicit_raw_geometric_assumptions':result['explicit_raw_geometric_assumptions'],'remaining_global_inputs':result['remaining_global_inputs']}
(root/'ARTIFACTS.json').write_text(json.dumps(manifest,indent=2,ensure_ascii=False)+'\n')
print('REPORT, PROVENANCE, freeze/checkpoint metadata, HANDOFF_FINAL and ARTIFACTS recorded; raw Target unchanged.')
