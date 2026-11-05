# Actual coherent relative values at the exact fixed GEN — complete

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
| `NativeCoherentFixedGenTarget` | `NativeCoherentFixedGenTarget-001` | `f495a28558b6095e8d09bf7033d1ac5d5315fc7c9c397fa48a6b923389e0d343` |
| `NativePrimitiveCalibration` | `NativePrimitiveCalibration-002` | `10f0756031ebdeb6b5f561d267b1480efda184ac6bb55fa8df255e5b00cf2dc7` |
| `NativeCoherentFixedGenCore` | `NativeCoherentFixedGenCore-001` | `eb5c5df4125af9cc72003d21ec6b30236ebf5622a095d02153cd3e06265811d5` |
| `NativeCoherentFixedGenColumnSumCore` | `NativeCoherentFixedGenColumnSumCore-001` | `5822886a054520e0d98cf27aaf61e37a81bf462ee758842767faae26fd0d7263` |
| `NativeCoherentFixedGenMain` | `NativeCoherentFixedGenMain-001` | `43571b38e8f645455a7f2b79c20f0708596b58b8358dab1313939808b5ed0556` |
| `AuditNativeCoherentFixedGen` | `AuditNativeCoherentFixedGen-002` | `ae83c614edabe3d3420005b1a8f7a6d4ddbca27f58ef942217c5c1bf283a6504` |

Main001 source `43571b38e8f645455a7f2b79c20f0708596b58b8358dab1313939808b5ed0556`, object `13094d09d65cbc687a836b2f8a23d1d53b1d0f425e4c67e9750f973fc3bce19a`, receipt SHA `91892fb5ed64d05933f871ac830e61d8005851eb10a900aea9449252dfc57fa5`. Final Audit source `ae83c614edabe3d3420005b1a8f7a6d4ddbca27f58ef942217c5c1bf283a6504`, object `4171a881af544b8465056473e992e691c4c3390757d3a6e62578157bff600fcd`, receipt SHA `9e9af950c63604203fe0f5b071b9d1d456fd38696b5c62ea6de9728b3f0b0cf0`.

The final strict gate checks ALL 18 owned declarations, including 0 private and 2 generated declarations; actual supplier closure 64768; 21 concrete genuine suppliers; two exact frozen raws; two COMPLETE literals; and three complete forget arrow types. The only permitted axioms are `propext`, `Classical.choice`, `Quot.sound`. Own axioms, unsafe/partial/implemented-by replacement are rejected. The entire closure rejects unsafe/partial/nonstandard axioms and every mathematical implemented-by replacement. Only five explicitly named inherited runtime entries may occur, with each actual mapping logged:

- `Lean.Name.anonymous` → `Lean.Name.anonymous._override`
- `Lean.Name.str` → `Lean.Name.str._override`
- `Nat.repr` → `Nat.reprFast`
- `List.attachWith` → `_private.Init.Data.List.Attach.0.List.attachWithImpl`
- `Array.foldlM` → `Array.foldlMUnsafe`

All 8 official calls remain, including 2 failed attempts and 0 watchdog hits; 0 heartbeat-limited attempts. Calibration001 had an ordinary missing `NormalBall` namespace error; the generic primitive comparison itself was already proved, and Calibration002 supplies the correct namespace and all real primitive/calibration theorems. Audit001 exposed Lean4.35's monadic `mkArrow` API in the gate; Audit002 uses the explicit pure forall expression for each logical arrow and actually validates all three types. Mathematical Main/source/object bytes were unchanged by the gate repair. No failed or warning-bearing source is accepted as current; no hidden reset or unbound success is used.

## Frozen raw, exact old-body retention and provider provenance

Root froze BOTH raw interfaces at `a89eea6ae14b3adfbef0f31f433d36909c2a67b2`, source `f495a28558b6095e8d09bf7033d1ac5d5315fc7c9c397fa48a6b923389e0d343`, after actual Target001 exit0/source/object verification. Raw bytes and object remain fixed. The first historical checkpoint and later exact Root freeze ACK are both retained. Task integration was Root-reported `eab6671d1`; predecessor coherent integral/column-sum was proof `8276ab630b55d135d5deade3001fe146a54975af` / source `0508de0a572ebd6c0d73f539fce22ec07a67b17d`, exact parent verification SHA `ccd27682f87a4790254d5aeffca0bb0ddb404dedc23d88ed98438362afe470d1`.

`environment/verify_source_bindings.py` actually passes. `VERIFICATION.json` SHA `f9228f19a36f75818cf4360d07aa14b2904aac3df1acab83bfec474fd97b7409`; binder SHA `b8a3ee0d02c6bc235940dcc7ab9e88b42c4c14ddcab452fd237e767877462805`. It restores the ENTIRE earlier column-sum body by removing only the recorded added parenthesis wrappers and appended calibration/sum tails. No broad whitespace normalization is used for old-body retention, and no old row/column expression is replaced. Each complete literal separately matches its full frozen raw modulo whitespace only. Source hooks check the old actual producer call, literal unchanged old witness return, calibration choice after eY before all entries/vectors, both real primitive suppliers and full-sum reuse via AR. Kernel checks prove both producers, both literals and all three forget arrows. This is computational source validation, not an independent mathematical source-semantics review.

The complete 1419-path parent is preserved exactly. New own2 precedes it. The parent lacked all 15 modules in the normalized-disk R2 scope; that complete absence was checked before append. Only `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_all_strata_local_two_pair/objects` and its source pair were appended AFTER the complete old prefix, with every old first provider untouched. This makes 1423 paths. Existing source localizer, local isomorphism and canonical sphere transport were already present and were not appended again. The GEN supplier is imported through `NormalizedDiskReadCore`, with actual old geometry/Core source/object/successful receipts pinned; no old generator proof is rebuilt.

Parent environment SHA `431061c23fa17855bd13318b5c89df241eecb520c78b6179449e107a06988087`; current environment SHA `c6339b0b75c05f31122ff8afbfa86e4d8f77dd12d7002f3fa0333989ccff3312`; official driver `cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557`. All own attempts use that same environment and preserve Lean4.35 / 240-second / 8-GiB live-RSS fail-closed / 8M-heartbeat protections, aliases and counters. No parent, library, cache, global alias, other scope or source mirror was modified; no Git, network or new model was used.

Selected project suppliers have exact source/object/successful receipt/log/snapshot/environment pins. Current primary library sources and actual inherited first objects are independently pinned, with no fresh whole-library build or undocumented historical identity claim. The inherited coherent-signs context retains all SIX TransverseParallelSlices metadata limits (missing old log digest, post-source digest, snapshot, object digest, exact driver and immutable environment). These are inherited context only, not a new selected-provider or fresh source/object rebuild claim. Ancestor counters are not merged.

Both genuine generic fixed-GEN targets are complete and released to Root. Actual physical original tube-family realization and original matrix application remain separate. No actual zero/unit/invertibility, prescribed framing, Whitney/DET, Casson/cancellation/SAME-W or original theorem is supplied by this normalization result.
