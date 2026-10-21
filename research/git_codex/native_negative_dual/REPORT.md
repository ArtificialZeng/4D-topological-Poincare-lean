# CX-CODEX1-NATIVE-NEGATIVE-DUAL — complete exact reversal

The frozen raw `nativeNegativeDualTarget` is proved unconditionally from its stated original inputs. It constructs the actual negative-height gradient strip and the full time-reversed flow on the **same** capped cylinder W. There are no temporary Core hypotheses, new criticality inputs, reversed-data success certificates, or Boundaryless premises on W. This closes reversal only; it does not select or cancel a high pair.

The author used the existing CLI session, existing local environment and official Lean 4.35.0 compiler. All writes are confined to this exclusive scope. No Git, model calls, integration edits, other-author writes, dependency rebuilds, account/API/billing changes, or pushes were used. Commit SHA: none; coordinator commit pending. User-reported base integration: `d18e97a2b`; previous R packet: `b3e44ddee`, untouched.

## Frozen statements and consecutive checkpoints

`source/NativeNegativeDualTarget.lean` SHA256 remains `2b6989cf6db5a5ce0050761fb4ae167af0ef89f7fc9564a8736c7bb11976d004`. Target001 failed on the missing `CellAttachment` open; its complete receipt, log and source snapshot are preserved. Target002 compiled before proof work and is the immutable raw-statement freeze. See [TARGET_FREEZE.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/TARGET_FREEZE.json).

The first actual producer is `NativeNegativeDualChartCheckpoint.nativeNegativeDualChartTarget_holds`, author-compiled in ChartCheckpoint001 and recorded in [CHART_CHECKPOINT.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/CHART_CHECKPOINT.json). Work continued directly to the authorized full reversal; no review wait or checkpoint commit was attempted.

The full theorem is `Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualFinal.nativeNegativeDualTarget_holds`. Its raw inputs are original smooth g, a<b, `MorseStrip fiveModel g a b`, `D : GradientLikeStrip fiveModel g a b crit`, and `F : RelativeGradientFlow D`, with the original native manifold/Hausdorff context.

## Actual construction

1. `coordinateEquiv` is the continuous linear equivalence on `Fin 5 → ℝ` given by coordinate reversal, y(i) ↦ y(i.rev), i.e. y(4−i). It is its own inverse, preserves both the Pi norm and `morseNorm`, conjugates the original Morse normal form to the negative normal form of index 5−k, and conjugates the negative original `modelField` to the actual index 5−k model field.
2. `critical_of_normalChart` derives original criticality from the supplied chart's normal form and its smooth inverse. `chartFamily` obtains nondegeneracy from the original `MorseStrip` at that same center using `D.inStrip`; it adds no raw criticality assumption. The new actual chart is the old chart precomposed with the explicit coordinate equivalence. It retains exactly R, R′ and r₀, and exactly the old images of every Pi ball and every closed/open `morseNorm` ball.
3. `reversedStrip hM D` has actual field x ↦ −D.V x. The derivative identity d(−g)(−V)=dg(V) preserves the original rate, unit and strict-negativity laws. The actual transformed chart derivative gives the new model-field law. Disjointness, in-strip conditions, compact support and all radius inequalities are proved; rm is exactly the original rm.
4. `reversedFlow hM D F` has actual point function (t,x) ↦ F.flow(−t)x. The standard integral-curve rescaling theorem is applied with scalar −1 in **both** genuine models. The record also proves initial, additive, five/native smoothness, physical-end invariance, support invariance and stationarity. `toNativeField` commutes with pointwise negation. Literal bottom and top membership predicates are each preserved, including for heights inside the strip; they are not exchanged as physical sets.

`NativeNegativeDualReference.lean` is a namespace-only port of the pinned original `Rearrangement/NegDual.lean`, whose compiled object was unavailable on the inherited path. It reuses the original index-negation and Morse-strip-negation proofs. Only its outer namespace/header and four dot-method calls were qualified for the new namespace. This is reference reuse, not a claimed new index/sign proof. The exact source hashes and reproducible namespace diff are in PROVENANCE and `environment/reference_namespace.patch`.

## Official compiler receipts

Every row below has exit 0 and current source/object hashes checked by the verifier.

| Module | Receipt | Exit |
|---|---|---|
| `NativeNegativeDualTarget` | [build/NativeNegativeDualTarget-002.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/NativeNegativeDualTarget-002.json) | 0 |
| `NativeNegativeDualCoordinates` | [build/NativeNegativeDualCoordinates-002.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/NativeNegativeDualCoordinates-002.json) | 0 |
| `NativeNegativeDualReference` | [build/NativeNegativeDualReference-002.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/NativeNegativeDualReference-002.json) | 0 |
| `NativeNegativeDualCharts` | [build/NativeNegativeDualCharts-003.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/NativeNegativeDualCharts-003.json) | 0 |
| `NativeNegativeDualChartCheckpoint` | [build/NativeNegativeDualChartCheckpoint-001.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/NativeNegativeDualChartCheckpoint-001.json) | 0 |
| `NativeNegativeDualStrip` | [build/NativeNegativeDualStrip-002.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/NativeNegativeDualStrip-002.json) | 0 |
| `NativeNegativeDualFlow` | [build/NativeNegativeDualFlow-003.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/NativeNegativeDualFlow-003.json) | 0 |
| `NativeNegativeDualFinal` | [build/NativeNegativeDualFinal-002.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/NativeNegativeDualFinal-002.json) | 0 |
| `NativeNegativeDualConsumers` | [build/NativeNegativeDualConsumers-001.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/NativeNegativeDualConsumers-001.json) | 0 |
| `AuditNegativeDual` | [build/AuditNegativeDual-001.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/AuditNegativeDual-001.json) | 0 |

The expanded consumer exposes both actual fields, exact reversed time, chart/radius/carrier equations and all flow laws directly. The given-high-pair consumer proves that an **already supplied** old index-5/index-4 pair becomes an actual index-0/index-1 pair for this reversed strip and flow. It assumes the old indices and selects no pair.

The all-owned scan includes all 10 source modules and all 146 owned declarations, including 6 private and 72 internal/generated declarations (these two subsets overlap). Every transitive axiom dependency is in `propext`, `Classical.choice`, `Quot.sound`. Every owned axiom, unsafe/partial declaration or `implementedBy` would fail the gate. The audit includes the namespace-ported reference and all four raw/expanded/given-pair consumers.

[build/verification.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_negative_dual/build/verification.json) verifies all 19 actual compiler attempts, all immutable source snapshots and log hashes, the frozen Target002 binding, all current object hashes, exact consumer coverage and per-module gate counts. Official version: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. Builds have a 240-second subprocess timeout; sources use finite heartbeat limits. Re-run with `python3 environment/verify_receipts.py` from this scope, or invoke the build wrapper from the worktree root for a named owned module.

All 9 failed compiler attempts remain intact: Target001; Reference001 (namespace dot calls); Coordinates001 (finite permutation APIs); Charts001–002 (normal-form zero/inverse/continuity elaboration); Strip001 (tangent aliases and excessive unfolding); Flow001–002 (dependent-field scalar/tsupport elaboration); Final001 (explicit nondegeneracy proof argument). They are not success receipts; each current accepted source has its own later exit-0 receipt. No failure log was deleted or overwritten.

## Honest next input

There is **no remaining gap for the frozen reversal target**. To apply cancellation to a particular original 4/5 pair, normalization still must supply a genuine chosen dual 0/1 pair with the needed two-critical-point strip and geometric `Frev.nativeGoodPairAt ε p q hp hq`/canonical cone data. For the existing R consumer, the exact required packet includes ε>0, radius bounds, the dual height gap `−g p + 2*ε < −g q` (old index-5 p above old index-4 q), `CanonicalBufferCone`, `NativeFullCancelConsts`, `NativeGood`, and an integral flow of the assembled cancellation field on those same data. Reversal alone establishes none of these pair-selection or attaching/transition/other-arm geometric conditions. The relevant existing definitions are recorded read-only in PROVENANCE.

No full 0/5 removal, handle selection, normalization N, Whitney/DET, proper-product or Poincare completion is claimed.
