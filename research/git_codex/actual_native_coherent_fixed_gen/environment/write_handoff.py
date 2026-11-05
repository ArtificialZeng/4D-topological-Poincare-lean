#!/usr/bin/env python3
"""Write final report/handoff from the completed exact computational binder."""
import json,pathlib,hashlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
v=json.loads((r/'VERIFICATION.json').read_text());assert v['status']=='ACTUAL_COHERENT_FIXED_GEN_POINT_AND_FULL_SUM_SOURCE_BOUND_STD3'
b=v['parent_baseline'];d={x['module']:x for x in v['accepted']};main=d['NativeCoherentFixedGenMain'];gate=d['AuditNativeCoherentFixedGen']
order=['NativeCoherentFixedGenTarget','NativePrimitiveCalibration','NativeCoherentFixedGenCore','NativeCoherentFixedGenColumnSumCore','NativeCoherentFixedGenMain','AuditNativeCoherentFixedGen']
rows='\n'.join(f"| `{m}` | `{pathlib.Path(d[m]['receipt']).stem}` | `{d[m]['source_sha256']}` |" for m in order)
runtime='\n'.join(f"- `{x['constant']}` → `{x['implementation']}`" for x in v['actual_runtime_mappings'])
report=f'''# Actual coherent relative values at the exact fixed GEN — complete

Both unchanged frozen contracts are supplied: `nativeCoherentFixedGenTarget` and `nativeCoherentFixedGenColumnSumTarget`. The ENTIRE earlier coherent integral/column-sum body, original rowUnit/columnUnit witnesses, full local-index and global degree equations, ANY-target primitive/read facts, and complete old Finsupp formula remain unchanged. A distinct rowCalibration is chosen after ANY fixed-target eY family and before ALL columns, normal parameters and Finsupp vectors.

```lean
import NativeCoherentFixedGenMain

Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen
  : Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenTarget

Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen_column_sum
  : Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenColumnSumTarget
```

Both `_literal` theorems visibly inline the ENTIRE old and new target body. Three Kernel-checked forget arrows return complete targets: `native_fixed_gen_forget_column_sum`, `native_fixed_gen_sum_forget_point`, `native_fixed_gen_sum_forget_column_sum`. They preserve the old witnesses and, where relevant, SAME calibration; they do not replace the old units by calibrated units.

## Exact fixed generator and genuine calibration

The fixed GEN is EXACT existing `Poincare4D.ActualAllStrataLocalTwoPair.targetGenerator` defined in `NormalizedDiskReadGeometry`: actual targetSphereHomeomorph inverse applied to the genuine canonical sphere class, then the original absolute-to-relative map at targetPoint. No generator is redefined, reconstructed or chosen favorably. Its actual existing `targetGenerator_primitive` is reused.

For each actual pair of homeomorphisms eT/eY, `relative_target_canonical_primitive` composes the real old `target_canonical_sphere_primitive` with the TRUE singleton absolute-to-relative isomorphism. Its contractibility comes from the existing actual singleton targetPoint proof. Thus the actual projected row class and exact fixed GEN BOTH generate integral relative H2 bijectively.

The generic additive helper `primitive_generators_calibration` may assume those two primitive maps, as its algebraic inputs. It first obtains u with u•GEN=g from GEN surjectivity, obtains v with v•g=GEN from g surjectivity, and uses GEN injectivity to prove v*u=1. The actual integer unit theorem proves u=1 or -1. The final geometric `actual_row_calibration` supplies BOTH primitive inputs internally from the real producers. The frozen public targets have no primitive-map, desired GEN value, successful read or desired coefficient premise.

For each row i after eY is fixed, the SAME rowCalibration satisfies

```text
AR(targetCanonicalSphereClass(eT_i,eY_i)) = rowCalibration_i • fixedGEN.
```

Old rowUnit and columnUnit still govern their original full local/global/compactification equations. They are not overwritten. Only the new relative class coefficient is

```text
((oldRowUnit_i * rowCalibration_i) * oldColumnUnit_j)
  * forwardNativeDegree(i,j,a).
```

`NativeCoherentFixedGenCore` calls the actual old full column-sum producer internally, returns the SAME old row/column units and all old facts, and chooses one rowCalibration function using only eT_i/eY_i and the two actual primitive classes. That choice precedes every j/a/b entry; it is not selected from a wanted entry or pair-dependent unit. Actual AR linearity, the old genuine class value and elementary integer multiplication prove the fixed-GEN value for every row, column and normal pair.

The second contract retains the ENTIRE first contract and the SAME calibration. For every x:J→₀ℤ and entire column-normal family b_j,

```text
AR(sum(j in x.support, x_j • actualAbsoluteReadClass(i,j,b_j)))
 = ((oldRowUnit_i*rowCalibration_i)
      * sum(j in x.support,
          x_j*oldColumnUnit_j*forwardNativeDegree(i,j,a))) • fixedGEN.
```

This is proved by applying actual AR to the old complete class-valued Finsupp equality, then using the SAME row calibration and linearity. No Finsupp sum theorem, source generator, local Thom dictionary, signed-degree theorem or normal-parallel argument is reproved. Empty I/J/support, infinite index types and arbitrary supported vectors are permitted; no finite/nonempty hypothesis is introduced.

## Actual compiler and gate evidence

Five mathematical modules and one strict gate are accepted, all zero warnings. Each has a matching actual successful official source/object receipt, immutable source snapshot, compiler log, exact environment snapshot and unchanged driver.

| Module | Selected actual receipt | Source SHA-256 |
|---|---|---|
{rows}

Main001 source `{main['source_sha256']}`, object `{main['object_sha256']}`, receipt SHA `{main['receipt_sha256']}`. Final Audit source `{gate['source_sha256']}`, object `{gate['object_sha256']}`, receipt SHA `{gate['receipt_sha256']}`.

The final strict gate checks ALL {v['owned']} owned declarations, including {v['private']} private and {v['generated']} generated declarations; actual supplier closure {v['actual_closure']}; {len(v['suppliers'])} concrete genuine suppliers; two exact frozen raws; two COMPLETE literals; and three complete forget arrow types. The only permitted axioms are `propext`, `Classical.choice`, `Quot.sound`. Own axioms, unsafe/partial/implemented-by replacement are rejected. The entire closure rejects unsafe/partial/nonstandard axioms and every mathematical implemented-by replacement. Only five explicitly named inherited runtime entries may occur, with each actual mapping logged:

{runtime}

All {v['official_compiler_calls']} official calls remain, including {v['failed_attempts']} failed attempts and {v['guard_hits']} watchdog hits; {v['heartbeat_limited_attempts']} heartbeat-limited attempts. Calibration001 had an ordinary missing `NormalBall` namespace error; the generic primitive comparison itself was already proved, and Calibration002 supplies the correct namespace and all real primitive/calibration theorems. Audit001 exposed Lean4.35's monadic `mkArrow` API in the gate; Audit002 uses the explicit pure forall expression for each logical arrow and actually validates all three types. Mathematical Main/source/object bytes were unchanged by the gate repair. No failed or warning-bearing source is accepted as current; no hidden reset or unbound success is used.

## Frozen raw, exact old-body retention and provider provenance

Root froze BOTH raw interfaces at `a89eea6ae14b3adfbef0f31f433d36909c2a67b2`, source `{v['raw_source_sha256']}`, after actual Target001 exit0/source/object verification. Raw bytes and object remain fixed. The first historical checkpoint and later exact Root freeze ACK are both retained. Task integration was Root-reported `eab6671d1`; predecessor coherent integral/column-sum was proof `{b['parent_proof_root_reported']}` / source `{b['parent_source_root_reported']}`, exact parent verification SHA `{b['parent_verification_sha256']}`.

`environment/verify_source_bindings.py` actually passes. `VERIFICATION.json` SHA `{sha(r/'VERIFICATION.json')}`; binder SHA `{sha(r/'environment/verify_source_bindings.py')}`. It restores the ENTIRE earlier column-sum body by removing only the recorded added parenthesis wrappers and appended calibration/sum tails. No broad whitespace normalization is used for old-body retention, and no old row/column expression is replaced. Each complete literal separately matches its full frozen raw modulo whitespace only. Source hooks check the old actual producer call, literal unchanged old witness return, calibration choice after eY before all entries/vectors, both real primitive suppliers and full-sum reuse via AR. Kernel checks prove both producers, both literals and all three forget arrows. This is computational source validation, not an independent mathematical source-semantics review.

The complete {b['parent_paths']}-path parent is preserved exactly. New own2 precedes it. The parent lacked all 15 modules in the normalized-disk R2 scope; that complete absence was checked before append. Only `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_all_strata_local_two_pair/objects` and its source pair were appended AFTER the complete old prefix, with every old first provider untouched. This makes {b['new_paths']} paths. Existing source localizer, local isomorphism and canonical sphere transport were already present and were not appended again. The GEN supplier is imported through `NormalizedDiskReadCore`, with actual old geometry/Core source/object/successful receipts pinned; no old generator proof is rebuilt.

Parent environment SHA `{v['parent_environment_sha256']}`; current environment SHA `{v['environment_sha256']}`; official driver `{v['driver_sha256']}`. All own attempts use that same environment and preserve Lean4.35 / 240-second / 8-GiB live-RSS fail-closed / 8M-heartbeat protections, aliases and counters. No parent, library, cache, global alias, other scope or source mirror was modified; no Git, network or new model was used.

Selected project suppliers have exact source/object/successful receipt/log/snapshot/environment pins. Current primary library sources and actual inherited first objects are independently pinned, with no fresh whole-library build or undocumented historical identity claim. The inherited coherent-signs context retains all SIX TransverseParallelSlices metadata limits (missing old log digest, post-source digest, snapshot, object digest, exact driver and immutable environment). These are inherited context only, not a new selected-provider or fresh source/object rebuild claim. Ancestor counters are not merged.

Both genuine generic fixed-GEN targets are complete and released to Root. Actual physical original tube-family realization and original matrix application remain separate. No actual zero/unit/invertibility, prescribed framing, Whitney/DET, Casson/cancellation/SAME-W or original theorem is supplied by this normalization result.
'''
(r/'REPORT.md').write_text(report)
h=dict(status='COMPLETE_ACTUAL_COHERENT_FIXED_GEN_POINT_AND_FULL_SUM_RELEASED',task=v['task'],scope=str(r),public_import='NativeCoherentFixedGenMain',producers=['Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen','Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen_column_sum'],targets=['Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenTarget','Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenColumnSumTarget'],literal_names=['Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen_literal','Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen_column_sum_literal'],forgets=['Poincare4D.ActualNativeCoherentFixedGen.native_fixed_gen_forget_column_sum','Poincare4D.ActualNativeCoherentFixedGen.native_fixed_gen_sum_forget_point','Poincare4D.ActualNativeCoherentFixedGen.native_fixed_gen_sum_forget_column_sum'],fixed_GEN='Poincare4D.ActualAllStrataLocalTwoPair.targetGenerator',main=main,gate=gate,accepted=v['accepted'],owned=v['owned'],private=v['private'],generated=v['generated'],actual_closure=v['actual_closure'],required_suppliers=len(v['suppliers']),exact_targets=2,full_literals=2,complete_forgets=3,standard_axioms=v['standard_axioms'],official_calls=v['official_compiler_calls'],failed=v['failed_attempts'],guard_hits=v['guard_hits'],current_warnings=0,math_sources_objects_fixed=True,old_units_unchanged=True,separate_calibration_once_per_row_after_eY_before_all_entries_and_vectors=True,two_real_primitives_internal=True,raw_freeze_root_reported=v['raw_freeze_root_reported'],environment=str(r/'environment/environment.json'),environment_sha256=v['environment_sha256'],parent_environment_sha256=v['parent_environment_sha256'],only_exact_normalized_provider_suffix=base_suffix if (base_suffix:=b['explicit_suffix']) else [],verification=dict(path=str(r/'VERIFICATION.json'),sha256=sha(r/'VERIFICATION.json')),binder=dict(path=str(r/'environment/verify_source_bindings.py'),sha256=sha(r/'environment/verify_source_bindings.py')),report=dict(path=str(r/'REPORT.md'),sha256=sha(r/'REPORT.md')),Git_operations=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary=v['scope_boundary'],remaining_work='Root final Git publication and actual OriginalRealization/tube-family/matrix consumer; no author work remains in this exclusive scope.')
(r/'HANDOFF.json').write_text(json.dumps(h,indent=2)+'\n')
print(json.dumps({x:sha(r/x) for x in ['REPORT.md','HANDOFF.json','VERIFICATION.json']},indent=2))
