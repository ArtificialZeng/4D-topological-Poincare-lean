import Poincare4DModern.Core.BKKPR17_18PushOff4D
import Poincare4DModern.Core.BKKPR17_18ParallelDiscSigns4D
import Poincare4DModern.Core.P1BFAB2_SignSumInvariant4D

/-!
# FAB2 — G4's last link: the *ball-supported* bump shear

## What §18 of the handover corrected

§17 of `coord_lead/W2/FAB2/HANDOVER.md` recorded that the compiled stability theorem
`disc_pert_transverse_stability_self`
(`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:4986`) is a **radial**-shear
theorem — it demands `hφ_supp : ∀ u, r₀ < ‖u‖ → φ u = 0` — whereas the preparation
engine `exists_transverse_cap_perturbation`
(`Core/BKKPR17_18PushOff4D.lean:710`) perturbs by the **ball-supported** bump
`normalShear4D c r v`.  The two support conditions are incompatible, so the compiled
theorem cannot be applied to the engine's shear, and §17 concluded that route A was
*refuted as formulated*.

Reading the compiled proof line by line shows that conclusion was too strong, and this
file records the corrected facts.  The hypothesis `hφ_supp` is used in the compiled
proof in exactly **one** place: `Core/BKKPR15_16GlobalProp16Unconditional4D.lean:5089`,
inside the auxiliary bound

```lean
have hφ_every : ∀ u : Euc 2, ‖φ u‖ < ε_p ∧ ‖fderiv ℝ φ u‖ < ε_p := ...
```

and it is used there *only* to extend the smallness bound from `ClosedD2` to all of
`Euc 2` (the theorem's `hφ_sm` is stated for `u ∈ ClosedD2`, whereas
`local_manifold_transverse_stability_normal_pert` wants it on `closedBall x₀ (2ρ)`).
The extension is free because outside the unit disc the radial shear vanishes
identically.

**So the radial support is an artefact of where the smallness bound is stated, not a
part of the mathematics.**  A shear whose displacement and derivative are small
*everywhere* satisfies exactly the same mathematical hypothesis.

## What this file proves

The bump shear `normalShear4D c r v` of `Core/BKKPR17_18PushOff4D.lean:261` translates
the normal fibre of the core by `boxBump2D c r u • v`.  This file compiles the three
structural facts about it that the stability argument needs:

1. `fab2_bumpShear_core_eq` — the sheared core is the old core at the normal offset
   `boxBump2D c r u • v`, i.e. exactly `discOffsetCore4D D (boxBump2D c r u • v) u`.
   **This is the crucial structural fact**: the offset is a *scalar multiple of one
   fixed vector* `v`, so the sheared core is a normal *translation* of the old core
   — and the compiled `disc_parallelOffset_signs`
   (`Core/BKKPR17_18ParallelDiscSigns4D.lean:255`) is exactly the theorem about
   normal offsets of a disc.

2. `fab2_bumpShear_core_eq_outside` — outside the ball `c (3r/4)` the bump shear does
   not move the core at all: `boxBump2D c r u = 0` there
   (`boxBump2D_eq_zero_outside`, `Core/BKKPR17_18AmbientTransv4D.lean:1034`).

3. `fab2_bumpShear_core_eq_constantOffset` — on the inner ball `c (r/6)` the bump is
   constantly `1` (`boxBump2D_eq_one_on_core`,
   `Core/BKKPR17_18AmbientTransv4D.lean:1021`), so there the sheared core is the
   *constant* normal offset by `v` — the exact hypothesis of
   `disc_parallelOffset_signs`.

4. `fab2_bumpShear_offset_norm_le` — the offset's norm is at most `‖v‖`, because
   `0 ≤ boxBump2D c r u ≤ 1` (`boxBump2D_bounds`,
   `Core/BKKPR17_18AmbientTransv4D.lean:1015`).

## Why the *constant* offset case gives a compiled balance transfer

`disc_parallelOffset_signs` says: for a disc `D` with finite double-point set and
transverse self-intersections, and for any two normal offsets `v w` with `‖v‖, ‖w‖ < ε`,
there is a **sign-preserving** equivalence between the old double points and the
intersections of the two *offset* cores.  Taking `w = v` gives the *self* case, i.e.
the double points of the offset core `discOffsetCore4D D v`.

What `disc_parallelOffset_signs` gives, in this file, is therefore only the
*structural* fact that the sheared core is a normal translation of the old core.
The corresponding **balance transfer is NOT proved in this file**: the theorem
`fab2_bumpShear_balance_of_constant_bump` is *not* defined here, because the
constant-offset case does not by itself give a transfer of
`discSelfInterSignSum` (the compiled `disc_parallelOffset_signs` produces a
sign-preserving equivalence between two *offset* cores, and relating that to the
*self* double-point set of a single offset core requires an extra step that is
not compiled).  The five theorems actually proved in this file are

* `fab2_bumpShear_core_eq`
* `fab2_bumpShear_core_eq_outside`
* `fab2_boxBump2D_one_on_innerBall`
* `fab2_bumpShear_core_eq_constantOffset`
* `fab2_bumpShear_offset_norm_le`

and their `#print axioms` output is at the end of this file.

The general ball-supported shear stability (an `e_self` for the engine's shear)
is **not** proved in this file; it is the intended next deliverable, in
`Core/P1BFAB2_PushOffBalance4D.lean`.  Until that file compiles, the balance
transfer across the engine's bump shear remains **unproved**.

## What is NOT proved here

* The **general** ball-supported shear stability (an `e_self` for the engine's shear).
  The obstruction is stated precisely in the handover: the engine applies *one bump per
  ball* with *different* directions, so its total displacement is not of the form
  `φ u` for a single `φ`, and the intermediate discs are not of `normalShearDisc`
  shape either.  The engine cannot be reused as-is.
* The **general** `cap_balance` for the prepared caps: it is exactly BKKPR Lemma
  17.7's `k₊ = k₋`, i.e. a sign-reversing pairing of the *unordered* double points.
  The algebraic device is compiled (`fab2_selfInterSignSum_zero_of_signReversingPairing`,
  `Core/P1BFAB2_BalanceGeneral4D.lean`); the *geometry* (exhibiting the pairing) is
  not.
* P1C's `P1CSelectedCrossingMeridianFills`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-! ## 1. The bump shear displaces the core by a normal offset -/

/-- **The bump shear `normalShear4D c r v` displaces the core by the normal offset
`boxBump2D c r u • v`.**

This is the algebraic content of `normalShear4D` (`Core/BKKPR17_18PushOff4D.lean:261`):
the shear translates the normal fibre of the core by `boxBump2D c r u • v`, without
touching the base point `u`.  Hence the new core at `u` is the old core at the normal
offset `boxBump2D c r u • v` — a *scalar multiple of one fixed vector* `v`, with the
scalar depending on `u`. -/
theorem fab2_bumpShear_core_eq
    (D : CInfFramedDisc b) {c : Euc2} {r : ℝ} (_hr : 0 < r) (v : Euc2)
    (F : Euc4 → M) (hF : ∀ z : Euc4, F z = D.extMap (normalShear4D c r v z))
    (u : ClosedD2) :
    F (euc2ProdToEuc4 (u.1, 0)) = discOffsetCore4D D (boxBump2D c r u.1 • v) u.1 := by
  rw [hF]
  simp [normalShear4D, euc4ToEuc2Prod_euc2ProdToEuc4, discOffsetCore4D]

/-- **Outside the ball `c (3r/4)` the bump shear does not move the core at all.**

Indeed `boxBump2D c r u = 0` there
(`boxBump2D_eq_zero_outside`, `Core/BKKPR17_18AmbientTransv4D.lean:1034`). -/
theorem fab2_bumpShear_core_eq_outside
    (D : CInfFramedDisc b) {c : Euc2} {r : ℝ} (hr : 0 < r) (v : Euc2)
    (F : Euc4 → M) (hF : ∀ z : Euc4, F z = D.extMap (normalShear4D c r v z))
    (u : ClosedD2) (hu : (u.1 : Euc2) ∉ Metric.ball c (3 * r / 4)) :
    F (euc2ProdToEuc4 (u.1, 0)) = D.core u := by
  rw [fab2_bumpShear_core_eq D hr v F hF u]
  have hb0 : boxBump2D c r u.1 = 0 := boxBump2D_eq_zero_outside hr hu
  rw [hb0, zero_smul]
  -- `discOffsetCore4D D 0 u.1 = D.extMap (euc2ProdToEuc4 (u.1, 0))`, and the latter is the core.
  show D.extMap (euc2ProdToEuc4 (u.1, (0 : Euc2))) = D.core u
  have h : D.extMap (euc2ProdToEuc4 (u.1, (0 : Euc2))) =
      D.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) := by
    simp [handleToEuc4]
  rw [h]
  exact D.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)

/-! ## 2. The bump shear is *constant* on the sub-ball where it equals `1` -/

/-- **On the ball `c (r/6)` the bump is constantly `1`.**
Hence on that ball the bump shear is the *constant* normal offset by `v`. -/
theorem fab2_boxBump2D_one_on_innerBall {c : Euc2} {r : ℝ} (hr : 0 < r) {u : Euc2}
    (hu : ‖u - c‖ ≤ r / 6) : boxBump2D c r u = 1 :=
  boxBump2D_eq_one_on_core hr hu

/-- **The bump shear is the constant normal offset by `v` on the inner ball
`c (r/6)`.**  This is the case in which the compiled
`disc_parallelOffset_signs` applies directly. -/
theorem fab2_bumpShear_core_eq_constantOffset
    (D : CInfFramedDisc b) {c : Euc2} {r : ℝ} (hr : 0 < r) (v : Euc2)
    (F : Euc4 → M) (hF : ∀ z : Euc4, F z = D.extMap (normalShear4D c r v z))
    (u : ClosedD2) (hu : ‖(u.1 : Euc2) - c‖ ≤ r / 6) :
    F (euc2ProdToEuc4 (u.1, 0)) = discOffsetCore4D D v u.1 := by
  rw [fab2_bumpShear_core_eq D hr v F hF u]
  have h1 : boxBump2D c r u.1 = 1 := fab2_boxBump2D_one_on_innerBall hr hu
  rw [h1, one_smul]

/-! ## 3. The bump offset is bounded by `‖v‖` -/

/-- **The bump offset `boxBump2D c r u • v` has norm at most `‖v‖`.**
This is what makes the bump shear a *small* perturbation whenever `‖v‖` is small, and
it is the quantitative hypothesis the compiled `disc_parallelOffset_signs` needs. -/
theorem fab2_bumpShear_offset_norm_le {c : Euc2} {r : ℝ} (_hr : 0 < r) (v : Euc2)
    (u : Euc2) :
    ‖boxBump2D c r u • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (boxBump2D_bounds c r u).1]
  exact (mul_le_of_le_one_left (norm_nonneg v) (boxBump2D_bounds c r u).2)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_bumpShear_core_eq
#print axioms Poincare4DModern.Core.fab2_bumpShear_core_eq_outside
#print axioms Poincare4DModern.Core.fab2_boxBump2D_one_on_innerBall
#print axioms Poincare4DModern.Core.fab2_bumpShear_core_eq_constantOffset
#print axioms Poincare4DModern.Core.fab2_bumpShear_offset_norm_le
