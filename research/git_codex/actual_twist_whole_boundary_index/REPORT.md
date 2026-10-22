# Actual twist patch: complete rectangle frontier indices

Status: the frozen **unconditional** target and its literal expanded consumer compile on official Lean 4.35.0. This is the genuine derivative-quotient section of the negative and positive complete twist patches, not the projection normal to the fixed sheet. The final ownership/safety gate and selected receipts are recorded in `FINAL_VERIFICATION.json`.

## Exact result

`Poincare4D.ActualTwistWholeBoundaryIndex.twistWholeBoundaryIndexTarget_holds` produces a single actual phase center `τ`, with `1/4 < τ < 3/4`, `flatTime τ = 1/4` and positive derivative, together with continuous families of quotient coordinate readings `Rminus` and `Rplus` on the full original rectangle `[0,1] × [0,2]`.

At every point of the rectangle each reading has kernel **exactly** the actual derivative range, is surjective, and factors through a continuous linear equivalence from the actual derivative quotient. At the center both agree with their existing local normalized readings. The actual ordered tangent/normal basis determinants for both patches are `1` there. The mirror is pointwise `Rplus q w = -conj (Rminus q (T w))`; since `T e1 = -e1`, the actual section readings satisfy `Rplus q e1 = conj (Rminus q e1)`.

The theorem constructs **one** homeomorphism from `Circle` onto the frontier of the original complex rectangle, with pointwise formula `boundaryPoint τ`. Along that same entire frontier the actual quotient class of `e1` gives nonvanishing loops whose integer windings are respectively **−1 and +1**. No winding or quotient trivialization is assumed as an unproved input of the final theorem.

`twistWholeBoundaryIndexTarget_expanded` exposes the complete frozen type without hiding it behind the target definition. `rectangleRadialExcisionTarget_produced` also discharges the earlier generic rectangle excision target unconditionally.

## Proof and provenance

- C1 `668426a01a8d1da15a1a71b2daf37fcc45e04a7e`: the actual whole negative patch reading, its unique quotient-section zero, its normalized local coordinates and its genuine small-circle index −1.
- C4 `8024c1a2b0c679f0397f61ae2ea64ee548093629`: the actual mirrored positive patch, its derivative-range transport and oriented center basis.
- Codex desktop `90272b889baad0dab2ceea28ea558cc31a15ed10`: the exact radial homeomorphism and nonzero radial homotopy on this literal rectangle, conditionally on three scalar gauge clauses.
- DeepSeek `39509ad98f056b6c8eae7a11bdf5f487691ea997`: those scalar gauge clauses. Its frozen third clause parses as `(0 ≤ s → membership) ↔ s*gauge ≤ 1`; `scalarInput_produced` explicitly converts this to the needed `0 ≤ s → (membership ↔ s*gauge ≤ 1)`. No supplier source is changed.
- This packet constructs the actual global positive quotient reading, chooses a genuinely small radius `min ε (1/4)/2`, transports the negative local index to the entire frontier, and obtains the positive index by conjugation on that same frontier. The radius inequalities `r < τ`, `r < 1−τ`, `r < 1/4` follow from the produced bounds on `τ`; they are not new assumptions.

Exact direct source/object/receipt pins are in `SUPPLIER_PINS.json`. Suppliers were consumed without rebuilding them. The raw target was compiled and frozen before the first proof build. Failed intermediate Lean attempts remain in `build/`; only explicitly selected successful receipts are accepted.

## Scope and remaining consumer

**PASS:** the genuine local complete-patch whole-frontier quotient counts, both signs, unconditional.

**MISSING downstream:** transplanting this patch into the original native Whitney collar while preserving its prescribed whole boundary and all protected data; the relative Euler/framing comparison between that actual transplanted patch and the specified canonical Whitney boundary representative; controlled iteration correcting the original prescribed integer while accounting for introduced sheet intersections. The original disk's canonical framing integer is not replaced with a freely chosen frame.

This packet does not claim an embedded Whitney disk, a Whitney move, Casson handle standardness, DET, handle cancellation, a product structure, or the complete four-dimensional topological Poincaré theorem. It is a finite geometric model with its actual quotient boundary count, ready for the relative comparison consumer.
