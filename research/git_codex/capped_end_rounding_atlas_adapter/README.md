# Original capped-end rounding atlas adapter

Task CX-CAPPED-END-ROUNDING-ATLAS-ADAPTER. Author Codex; candidate, not independently accepted.

The scalar profiles already proved in `end_local_rounding_family` (14a2801c) are transported to the **same literal CappedCylinder (U : Set P)**, using `CappedBoundary.cappedChartedSpace`. No alternate smooth structure or boundaryless atlas is installed. Theorems are universe-polymorphic in P.

## Actual outputs

- `bottomEndFamily` evaluates the original Morse inverse at `z.val.1` and physical time `z.val.2`.
- `topEndFamily` uses the actual subtype `U` and physical inward time `1-z.val.2`; its zero branch away from U is never asserted smooth.
- Both families are natively smooth at every point whose original base lies in the smaller smooth Morse chart. For positive delta and the existing derivative bound, both are noncritical for every s in [0,1], including interval endpoints.
- `bottom_native_box_value` / `top_native_box_value` identify these functions with the **existing** `boxFamily` on the **entire original closed half-box**, without changing D, e, the handle map, or the box.
- `bottom_native_box_one` / `top_native_box_one` recover the same original `g - criticalValue - epsilon` at s=1 on the whole original boxes.
- `bottom_native_box_smooth` / `top_native_box_smooth` and their `regular` versions require no extra chart-containment premises: the original complete handle is proved to lie strictly in D's smooth radius.
- `bottom_native_boundary_regular` / `top_native_boundary_regular` retain the thin-strip regularity on the original four-dimensional end restrictions, with the original E4 model.

The new native argument uses `mfderiv_subtypeVal_Icc_one`. It therefore does not infer boundary regularity merely from a fictitious ambient real-time coordinate chart. The vertical test curve is a true map into the original capped space; its midpoint construction is the existing private technique in `ProperVerticalMorse`, extended here from affine profiles to an arbitrary actually proved nonzero time derivative. The generalized coordinate-left-inverse lemma allows the source Morse normed model and original target tangent model to differ.

## Boundaries

All profile estimates and their numerical assumptions are inherited from the existing producer; they are not re-proved or re-credited here. No ODE, isotopy, whole-old-lower pointwise fixing, global finite patch, handle cancellation, or actual proper product is asserted. Smoothness on the top zero branch is not asserted. The existing IsManifold of P is neither an input needed by these local theorem signatures nor a conclusion derived by assumption.

The initial increment proves local ContMDiffAt infinity and exact box/boundary identities. Joint parameter smoothness and a named common open neighborhood are a subsequent increment in this same scope.

## Validation

`python3 compile.py NativeVerticalRegularity NativeEndFamilies ActualNativeEndBoxes NativeEndBoundary Audit`

Existing dependency objects are reused. Each final own-source compile succeeded with official Lean 4.35.0 and zero warnings. Audit contains 29 own declarations, all transitively depending only on propext, Classical.choice, Quot.sound. Exact final source hashes and successful receipts are in verification.json. Failed attempts remain local and are not presented as successful validation.
