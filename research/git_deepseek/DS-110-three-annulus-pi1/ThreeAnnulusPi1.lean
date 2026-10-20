/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, DeepSeek
-/
import PuncturedThreeBallPi1
import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
import DifferentialGeometry.Topology.FundamentalGroup.Product
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Metric
open scoped Pointwise
open DifferentialGeometry.Topology
open Poincare4D.PuncturedThreeBallPi1 (E3 B)

namespace Poincare4D.ThreeAnnulusPi1

/-- The actual open annular normal shell in the same ambient `E3` as DS109.  The
inner radius `s` is allowed to be zero; the outer radius `r` is genuinely larger. -/
abbrev A (s r : ℝ) : Type := {x : E3 // s < ‖x‖ ∧ ‖x‖ < r}

/-- The literal inclusion of the annular shell into the actual outer ball `B r` from
DS109, changing no coordinate. -/
noncomputable def inc (s r : ℝ) : C(A s r, B r) where
  toFun := fun x => ⟨x.1, x.2.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk (fun x => x.2.2)

@[simp] theorem inc_apply (s r : ℝ) (x : A s r) :
    inc s r x = ⟨x.1, x.2.2⟩ := rfl

/-- The literal tube inclusion `A s r × Circle → B r × Circle`, keeping the actual
`Circle` parameter unchanged. -/
noncomputable def tubeInclusion (s r : ℝ) :
    C(A s r × Circle, B r × Circle) where
  toFun := fun x => (inc s r x.1, x.2)
  continuous_toFun := ((inc s r).continuous.comp continuous_fst).prodMk continuous_snd

@[simp] theorem tubeInclusion_apply (s r : ℝ) (x : A s r × Circle) :
    tubeInclusion s r x = (inc s r x.1, x.2) := rfl

/-- For `0 ≤ s < r`, the actual open annular shell `A s r` is simply connected.
The proof scales by the positive factor `r⁻¹` to the reference annulus of inner
radius `s / r` and outer radius `1`, then uses the compiled reference theorem
`simplyConnectedSpace_annulus`. -/
theorem simplyConnectedSpace_A (s r : ℝ) (hs : 0 ≤ s) (hsr : s < r) :
    SimplyConnectedSpace (A s r) := by
  have hr : 0 < r := lt_of_le_of_lt hs hsr
  have hset : (r⁻¹ : ℝ) • {x : E3 | s < ‖x‖ ∧ ‖x‖ < r} =
      {x : E3 | s / r < ‖x‖ ∧ ‖x‖ < 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        have hxlt : s * r⁻¹ < ‖x‖ * r⁻¹ :=
          mul_lt_mul_of_pos_right hx.1 (inv_pos.mpr hr)
        rw [div_eq_mul_inv]
        linarith
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        have hxlt : ‖x‖ * r⁻¹ < r * r⁻¹ :=
          mul_lt_mul_of_pos_right hx.2 (inv_pos.mpr hr)
        have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
        linarith
    · intro hy
      refine ⟨r • y, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hr.le]
        have hylt : s < ‖y‖ * r := (div_lt_iff₀ hr).mp hy.1
        linarith
      · rw [norm_smul, Real.norm_of_nonneg hr.le]
        have hylt : r * ‖y‖ < r * 1 :=
          mul_lt_mul_of_pos_left hy.2 hr
        simpa using hylt
      · change r⁻¹ • (r • y) = y
        rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hscaled : IsSimplyConnected
      ((r⁻¹ : ℝ) • {x : E3 | s < ‖x‖ ∧ ‖x‖ < r}) := by
    rw [hset]
    exact DifferentialGeometry.Topology.simplyConnectedSpace_annulus
      (E := E3) (a := s / r) (div_nonneg hs hr.le) ((div_lt_one hr).mpr hsr)
  exact (isSimplyConnected_smul_set₀_iff (c := (r⁻¹ : ℝ))
    (s := {x : E3 | s < ‖x‖ ∧ ‖x‖ < r}) (inv_ne_zero hr.ne')).mp hscaled

/-- At inner radius zero the annular shell is exactly the DS109 punctured ball. -/
theorem A_zero_eq_PB (r : ℝ) : A 0 r = Poincare4D.PuncturedThreeBallPi1.PB r := rfl

/-- At inner radius zero the literal inclusion is exactly the DS109 inclusion. -/
@[simp] theorem inc_zero (r : ℝ) (x : A 0 r) :
    inc 0 r x = Poincare4D.PuncturedThreeBallPi1.inc r x := rfl

/-- Removing the actual closed tube of positive normal radius `s` from the actual
normal ball `B r × Circle` leaves `A s r × Circle`.  The induced map on fundamental
groups is bijective at every literal basepoint of `A s r × Circle`.  The proof uses
the two genuine product projection isomorphisms and the literal commutativity of
the second projection with the tube inclusion; it does not assume either desired
simple connectivity statement or the desired bijectivity. -/
theorem tubeInclusion_fundamentalGroup_map_bijective
    (s r : ℝ) (hs : 0 ≤ s) (hsr : s < r) (x : A s r × Circle) :
    Function.Bijective (FundamentalGroup.map (tubeInclusion s r) x) := by
  have hr : 0 < r := lt_of_le_of_lt hs hsr
  letI : SimplyConnectedSpace (A s r) := simplyConnectedSpace_A s r hs hsr
  letI : SimplyConnectedSpace (B r) :=
    Poincare4D.PuncturedThreeBallPi1.simplyConnectedSpace_ball r hr
  let eB : FundamentalGroup (B r × Circle) (inc s r x.1, x.2) ≃*
      FundamentalGroup Circle x.2 :=
    fundamentalGroupProdRightEquivOfSimplyConnected (inc s r x.1) x.2
  let eP : FundamentalGroup (A s r × Circle) x ≃*
      FundamentalGroup Circle x.2 :=
    fundamentalGroupProdRightEquivOfSimplyConnected x.1 x.2
  have hB : (eB : FundamentalGroup (B r × Circle) (inc s r x.1, x.2) →*
      FundamentalGroup Circle x.2) =
      FundamentalGroup.map ContinuousMap.snd (inc s r x.1, x.2) :=
    fundamentalGroupProdRightEquivOfSimplyConnected_toMonoidHom _ _
  have hP : (eP : FundamentalGroup (A s r × Circle) x →*
      FundamentalGroup Circle x.2) =
      FundamentalGroup.map ContinuousMap.snd x :=
    fundamentalGroupProdRightEquivOfSimplyConnected_toMonoidHom _ _
  have hcomp :
      (eB : FundamentalGroup (B r × Circle) (inc s r x.1, x.2) →*
        FundamentalGroup Circle x.2).comp
        (FundamentalGroup.map (tubeInclusion s r) x) =
      (eP : FundamentalGroup (A s r × Circle) x →*
        FundamentalGroup Circle x.2) := by
    rw [hB, hP]
    change (FundamentalGroup.map ContinuousMap.snd ((tubeInclusion s r) x)).comp
        (FundamentalGroup.map (tubeInclusion s r) x) =
      FundamentalGroup.map ContinuousMap.snd x
    rw [Poincare4D.PuncturedThreeBallPi1.fundamentalGroup_map_comp]
    rfl
  have hpoint : ∀ p : FundamentalGroup (A s r × Circle) x,
      eB (FundamentalGroup.map (tubeInclusion s r) x p) = eP p := by
    intro p
    exact DFunLike.congr_fun hcomp p
  constructor
  · intro p q hpq
    apply eP.injective
    rw [← hpoint p, ← hpoint q, hpq]
  · intro q
    refine ⟨eP.symm (eB q), ?_⟩
    apply eB.injective
    rw [hpoint, MulEquiv.apply_symm_apply]

end Poincare4D.ThreeAnnulusPi1
