# Same-tube fiber monotonicity — frozen author result

CX-SAME-TUBE-FIBER-MONOTONICITY. Exclusive scope `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/same_tube_fiber_monotonicity`. Author-compiled, not independently accepted as an entire project milestone. No Git/index/Engine, frozen source changes, reference edits, or dependency rebuilds.

## Exact API

Module `SameTubeFiberMonotonicity`; namespace `Poincare4D.SameTubeFiberMonotonicity`. NormalModel is exactly Fin3→Real with its existing maximum norm; TubeParameters=Real×NormalModel.

```lean
axis_time_derivative_eq_one
  (hO : IsOpen O) (hs : ContDiffOn ℝ 1 s O)
  (haxis : ∀ t : ℝ, (t,0)∈O → s(t,0)=t)
  (t : ℝ) (ht : (t,0)∈O) :
  fderiv ℝ s (t,0) (1,0)=1

exists_same_normal_closed_embedding
  (hO : IsOpen O)
  (haxisO : ∀ t∈Icc (0:ℝ) 1, (t,0)∈O)
  (hs : ContDiffOn ℝ 1 s O)
  (haxis : ∀ t : ℝ, (t,0)∈O → s(t,0)=t) :
  ∃ r : ℝ, 0<r ∧
    (∀ t∈Icc (0:ℝ) 1, ∀ v:NormalModel,
      ‖v‖≤r → (t,v)∈O ∧ 0<fderiv ℝ s (t,v) (1,0)) ∧
    (∀ v:NormalModel, ‖v‖≤r →
      StrictMonoOn (fun t:ℝ => s(t,v)) (Icc 0 1)) ∧
    IsClosedEmbedding (sameNormalGraph s r)
```

The literal compact domain is `ClosedCylinder r := Icc (0:ℝ) 1 × Metric.closedBall (0:NormalModel) r` (product of subtype spaces).
`sameNormalGraph s r z := (s((z.1:ℝ),(z.2:NormalModel)), (z.2:NormalModel))`.
Thus the SAME given s and original normal labels are retained; no new map, normal coordinates or frame is selected. The theorem uses only local C1 data. A genuine C∞-on-O splice supplies this weaker C1 hypothesis by `ContDiffOn.of_le`.

Intermediate `exists_uniform_positive_time_derivative` returns exactly the positive radius, whole closed-cylinder source containment and positive actual directional derivative, with the same inputs. Root may immediately consume these author-compiled objects.

## Genuine proof

Openness supplies the actual axis germ near every axis point in O. The given local identity s(u,0)=u and the actual chain rule give the time derivative exactly1, including at the original compact axis endpoints. There is no global axis identity or global smoothness assumption.

Local C1 gives continuity of fderiv on O. Its actual evaluation at (1,0) makes W=O∩{z|0<ds_z(1,0)} genuinely open and containing the compact original axis K. Existing Mathlib `IsCompact.exists_cthickening_subset_open` selects r>0. Actual product-distance calculation puts every (t,v), t∈Icc01, ‖v‖≤r in that thickening, hence in W.

The real mean-value theorem `strictMonoOn_of_deriv_pos` applies to each fixed v on Icc01, with its derivative identified by the actual chain rule. Equality of graph images first gives equality of the unchanged normal labels; strict monotonicity then gives equality of the time parameters. Continuity and compactness of the literal closed cylinder give genuine IsClosedEmbedding. Radius, derivative positivity, monotonicity and injectivity are all derived, never assumed.

## Actual compiler and all-owned evidence

Official executable `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`. Primary source-bound results:

- `build/SameTubeFiberMonotonicity-005.json`: actual exit0; source SHA256 `35df8bad08781db39e87c9957316ac99fe38692480ca6907b8da4abb1dd78484`.
- `build/Audit-001.json`: actual exit0; source SHA256 `4ac6a0cb6bfd5c0aa6fff89956045be29e08b077fffaecb1d00036317af6402c`; ALL8/std3/safety.

ALL8 includes three actual theorem declarations, four type/function declarations and one generated internal proof declaration; it is not eight separate geometry theorems. All owned declarations were discovered by module membership. Transitive axioms are restricted to propext/Classical.choice/Quot.sound; owned axioms, unsafe, partial and implementedBy declarations are rejected. The terminal's transitive axioms are also explicitly printed. Only tactic-sequencing linter warnings remain in the primary math log; there is no source error or admitted result.

`successful-receipts.json` verifies current exact source/environment/log/object hashes, source stability, actual UTC process start/finish and exit0. Earlier failed attempts001–004 are preserved but are not current successful receipts. Four directly imported standard Mathlib source/object bindings are recorded; no library census or recompilation occurred. The inherited environment bank is only object resolution, not a mathematical dependency on the older geometric modules.

## Scope boundary

This supplies the actual same-normal graph control needed by the root's two-local-endpoint-calibration splice. It does not construct that splice, assert a global partial diffeomorphism/inverse, identify the two endpoint level feet, or prove whole ambient tube stitching by itself. The radius is produced positive; an application may subsequently restrict it to its other genuine geometric bounds. No full relative(5,4)1-handle pair, π0 injection, Whitney framing/disk, DET, cancellation, product or original Poincare completion is claimed.
