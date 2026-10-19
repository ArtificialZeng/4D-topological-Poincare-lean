# DS-043 COMPLETE — compact convex carriers in the original one-handle

**Scope**: `research/git_deepseek/DS-043-one-handle-convex/OneHandleConvex.lean`, namespace
`DS043OneHandleConvex`, with the packet's `environment.json` / `compile.py` and its receipts/objects.
DS042 and every other author's files are untouched; no general compression/germ proof was reproduced.

## Actual compiler result

```
python3 …/DS-043-one-handle-convex/compile.py …/OneHandleConvex.lean OneHandleConvex
→ exit_code 0, 4.52 s, source SHA256 5d6236aebf903443… (full: 5d6236ae…e5ca51)
```

## The eight contract terminals

```lean
theorem core_compact      : IsCompact handleCore
theorem core_convex       : Convex ℝ handleCore
theorem negative_compact  : IsCompact negativeTrace
theorem negative_convex   : Convex ℝ negativeTrace
theorem positive_compact  : IsCompact positiveTrace
theorem positive_convex   : Convex ℝ positiveTrace
theorem negative_center_mem : -EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ negativeTrace
theorem positive_center_mem :  EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ positiveTrace
```

Auxiliary helpers inside the file (all proved): `transverse_add`, `transverse_smul`,
`coord_affine` (`(a • x + b • y) 0 = a * x 0 + b * y 0`), and `norm_transverse_affine`
(`‖transverse (a • x + b • y)‖ ≤ 1` from `‖transverse x‖ ≤ 1`, `‖transverse y‖ ≤ 1`, `0 ≤ a`, `0 ≤ b`,
`a + b = 1`).

## Axiom audit (`#print axioms`, same run)

All eight terminals: `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no sorry/admit, no new
axioms.

## Proof method

* `core_compact` **reuses** the existing producer only: rewrite by
  `LashofPhysicalCoreCompression.one_core` and take the homeomorphic preimage of
  `isCompact_closedBall` along `oneCoordinates` — no re-derivation of boundedness.
* `core_convex` is proved from the actual linear structure: the axial coordinate is affine and bounded
  by `1` through `|a * x 0 + b * y 0| ≤ a * 1 + b * 1 = 1` (`nlinarith` with `|·| ≤ 1` cases), and the
  transverse part by linearity (`transverse_add`, `transverse_smul`) plus the triangle inequality and
  homogeneity of the **Euclidean** norm.
* `negative_compact` / `positive_compact` use `IsCompact.of_isClosed_subset core_compact` with the
  already proved `negative_closed` / `positive_closed` from DS042 and the evident containment in
  `handleCore` (`|x 0| = 1 → |x 0| ≤ 1`).
* `negative_convex` / `positive_convex` fix the axial coordinate affinely (`a * (∓1) + b * (∓1) =
  ∓(a + b) = ∓1`) and reuse the same transverse-norm bound; these are thin affine three-disks.
* The centre memberships use the prescribed witnesses; their transverse part is the zero vector, so the
  norm bound is `0 ≤ 1`.

`handleCore`, `transverse`, `negativeTrace`, `positiveTrace` were not changed; the core was not replaced
by the Euclidean four-ball, and no nonlinear homeomorphism is used to infer convexity.

## Boundary

This establishes carrier geometry only — no relative comparison, smoothing, Casson standardness, DET or
final Poincaré claim.  Compiles used: 3 targeted repairs (of the twelve allowed); window
07:48:15Z → 07:48:39Z.
