# Independent semantic audit: DoubleCylinderRetraction

Result: **pass; no defect found and no source correction requested**. No Lean source was edited.

Frozen source: `formal435/Poincare4D/DoubleCylinderRetraction.lean`, SHA-256 `85274bfffc01bcc315566a4833ab2e37f1cec4c0689b31a377006b7396fd031c`.

The actual space is the quotient obtained by attaching the free end of `MappingCylinder i` to `X` through the given homotopy equivalence `e : A ≃ₕ X`. Its cylinder-to-child formula is

```
(a,t) ↦ i (inverseHomotopy e (1−t,a)),
original b ↦ b.
```

The actual left-inverse homotopy of `e` starts at `e.invFun ∘ e.toFun` and ends at `id`. Thus at cylinder height zero the formula is exactly `i a`, agreeing with the original-child seam. At height one it is exactly `i (e.invFun (e.toFun a))`, agreeing with the parent-side map `i ∘ e.invFun` on the outer attachment seam. Both compatibilities are proved as actual equalities before the quotient descent. No triangle correction is needed for this one-sided retraction.

The descended continuous map is a strict left inverse to the actual child inclusion. Its actual formulas prove the retraction identity, from which child injectivity and topological embedding follow using the two continuous maps. Neither Hausdorffness nor an unproved embedding of an arbitrary quotient branch is assumed.

The module correctly limits its conclusion to this actual retraction and child embedding. It does not claim that the retraction is a homotopy inverse, that an ordinary inverse homotopy descends across the free-end seam, or that arbitrary pushouts preserve homotopy equivalences. The later strong free-end correction and its separate double-cylinder equivalence resolve that additional obligation in other modules.

Independent verification directly elaborated the entire frozen source under Lean `4.35.0-rc3`, exit 0 and empty diagnostics. Six selected meaningful public declarations passed axiom inspection with only `propext`, `Classical.choice`, and `Quot.sound`, no `sorryAx`. Both the source and its imported `MappingCylinderHomotopy` hash remained unchanged. Exact commands, queries, hashes, and logs are in `research/double_cylinder_retraction_semantic/`.
