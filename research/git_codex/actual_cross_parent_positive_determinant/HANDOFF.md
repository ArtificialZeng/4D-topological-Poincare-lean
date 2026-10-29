# Crossing parent scalar determinant supplier

Proof commit: `6ec20ae023d228d0a5d044dec4b0dcdb3460b249`.
Raw freeze: `10868bf427004b4f4ffb129e930117ea78009ec7`.

```lean
import CrossParentPositiveMain

#check Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget_holds
-- : Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget
```

The raw is literally:

```lean
∀ (negative : Bool) (q : ℂ × ℂ),
  q.1.im < 0 → -q.1.im < GlobalSelfPlumbing.normalRadius →
  0 < LinearMap.det (fderiv ℝ (ThreeStageSmoothAtlas.crossParent negative) q).toLinearMap
```

Use the existing inherited provider order and aliases, prefixed only with this scope's `objects` directory. No library module is replaced or renamed. `CrossParentPositiveMain` imports the raw, coordinate tools, base/angle stage, and radial stage transitively. The full audit module is `AuditCrossParentPositive`.

Final clean receipts: raw001, tools006, base-angle004, radial004, main002, audit001. All are source-bound to current source/snapshot/log/object/environment/wrapper bytes by `environment/verify.py`. Audit result: 43 owned, 0 private, 11 generated, strict closure 33,018, standard three axioms, 41 required actual suppliers, 1 exact raw type. Five existing actual supplier receipts and five canonical source/object bindings are independently rehashed. All unsuccessful attempts remain saved.

The actual physical function equality is `cross_parent_factorization`; the actual scalar conclusion is `crossParentCoordinateOrientationTarget_holds`. The graph and weight derivatives cancel in the base and angle determinant calculations. Positive depth and the original normal-radius bound control the radial factor and both actual radii. This proves the transferred scalar node only. Physical inverse/overlap consumers and native tangent orientation remain with their assigned authors.

Reproduce the final source/object bindings with:

```
python3 research/git_codex/actual_cross_parent_positive_determinant/environment/verify.py
```

To rebuild, run the saved `environment/build.py` in dependency order: CrossParentPositiveTarget, CrossParentJacobianTools, CrossParentBaseAngleCore, CrossParentRadialCore, CrossParentPositiveMain, AuditCrossParentPositive. The wrapper retains every attempt under finite watchdog limits; final receipt numbers in the verifier are intentionally pinned.
