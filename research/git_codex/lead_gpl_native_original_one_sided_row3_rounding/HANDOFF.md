# One-sided rounding of the original Row3 compression

Base `2c9b5812a2fd01df1857e92c78e07f83994b382a`. Uses the accepted cap collar `21afd316d5207634414bcda7281f2db0fa383878` and pins the outward obstruction `f7a65d381b90e8526788aadb1908e74f32c0172f`. The supplied sphere maps have source the literal `CylinderSphere` and target the original corrected finite `R2.Complement Q` at the same original port.

- `inwardPositive δ s = s * Real.smoothTransition (s / δ)` replaces the earlier terminal radial profile. It vanishes for `s ≤ 0` and agrees with `max s 0` outside the collar. Interpolating with `max s 0` gives a nonnegative radial depth for every time. The reciprocal first radius is positive and at most one. The direction and second phase have unit norm. Thus the actual normalized sample belongs to the closed inward strip, including the original marks.
- `row3InwardRoundingBand_initial` reads the original torus with its periodic phase and the actual collared cap using `row3CollaredCompression_rounding_read` for `0 < δ ≤ 1/7`. The same formula fixes each outer interface at all times. The actual lower and upper signs come from `roundingAngle`.
- `row3InwardRoundedHomotopy` pastes the two disjoint closed bands and the exterior. It is relative to the entire torus side and the band exterior. `row3InwardRoundedFromOriginal` composes the accepted boundary-fixed cap homotopy with the new rounding. The composed homotopy fixes the entire torus side, including both rims. `row3InwardRounded_from_compression` supplies the literal homotopy type of the corresponding `Row3WhitneyDual` field.

- `row3InwardRounded_meridian` identifies the actual terminal sphere with the original inward strip evaluated on the smooth normalized formula through each literal signed angular meridian. `inwardRoundingRead_smooth` proves the `ℂ × ℂ` read is smooth in angle and depth. `inwardRoundingRead_rim_rank` proves injectivity of its full real derivative at depth zero on both rims. The angle derivative lies in the first circle and the signed depth derivative lies in the second.

## Native geometry still required

The normalized model is expressed through the actual angular meridians. For use with `Row4Design.coreAmbient E`, the next chart proof needs to identify the signed angular-meridian parametrization with the original compression source smooth charts. It also needs the read of the projected inward-strip map in a chart of `E.charts` on the actual one-sided overlap. A smooth extension of that coordinate read with derivative injective on the normalized sheet tangent suffices. The coordinate read need only agree on the actual sampled side.

The unchanged cap needs separate geometry. The accepted collar uses the radial formula `1 - min (ρ - 3/4) (1 - ρ)` on the outer annulus. Its branches meet at `ρ = 7/8`, with slopes `-1` and `1` in those inward coordinates. This point has depth `1/7` and stays fixed for the whole rounding. A separate cap repair and the read across the join at `ρ = 3/4`, together with the original cap interior, remain required for a native immersion of the whole sphere. The topological cap homotopy and the original torus parameters are preserved.

## Evidence

The source-bound Lean 4.35 receipts, standard-three axiom results, and dependency audit are in `build/`. The audit checks the actual supplier uses and excludes the two-sided rounding interface and old radial profile from the proof closure.
