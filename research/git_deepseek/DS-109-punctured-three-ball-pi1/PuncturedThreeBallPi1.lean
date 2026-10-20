/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, DeepSeek
-/
import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
import DifferentialGeometry.Topology.FundamentalGroup.Product
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Metric
open scoped Pointwise
open DifferentialGeometry.Topology

namespace Poincare4D.PuncturedThreeBallPi1

/-- The actual ambient three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The actual open radius-`r` ball in `E3`. -/
abbrev B (r : ℝ) : Type := {x : E3 // ‖x‖ < r}

/-- The actual radius-`r` ball in `E3` with its origin removed. -/
abbrev PB (r : ℝ) : Type := {x : E3 // 0 < ‖x‖ ∧ ‖x‖ < r}

/-- The literal continuous inclusion of the punctured ball into the ball. -/
noncomputable def inc (r : ℝ) : C(PB r, B r) where
  toFun := fun x => ⟨x.1, x.2.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk (fun x => x.2.2)

@[simp] theorem inc_apply (r : ℝ) (x : PB r) : inc r x = ⟨x.1, x.2.2⟩ := rfl

/-- The actual tube inclusion `PB r × Circle → B r × Circle`, keeping the literal
`Circle` factor. -/
noncomputable def tubeInclusion (r : ℝ) : C(PB r × Circle, B r × Circle) where
  toFun := fun x => (inc r x.1, x.2)
  continuous_toFun := ((inc r).continuous.comp continuous_fst).prodMk continuous_snd

@[simp] theorem tubeInclusion_apply (r : ℝ) (x : PB r × Circle) :
    tubeInclusion r x = (inc r x.1, x.2) := rfl

/-- The open ball `B r` is convex, hence contractible, hence simply connected. -/
theorem simplyConnectedSpace_ball (r : ℝ) (hr : 0 < r) :
    SimplyConnectedSpace (B r) := by
  have hconv : Convex ℝ {x : E3 | ‖x‖ < r} := by
    simpa [Metric.ball, dist_eq_norm] using convex_ball (0 : E3) r
  let : ContractibleSpace (B r) := hconv.contractibleSpace ⟨0, by simpa using hr⟩
  exact SimplyConnectedSpace.ofContractible (B r)

/-- The actual punctured three-ball is simply connected: it is homeomorphic by the
positive scaling `x ↦ r⁻¹ • x` to the unit annulus `0 < ‖x‖ < 1`, which is the
product of the compiled reference two-sphere with an interval. -/
theorem simplyConnectedSpace_puncturedBall (r : ℝ) (hr : 0 < r) :
    SimplyConnectedSpace (PB r) := by
  have h1 : SimplyConnectedSpace (PB 1) := by
    simpa only [PB] using
      (DifferentialGeometry.Topology.simplyConnectedSpace_annulus
        (E := E3) (a := 0) le_rfl zero_lt_one)
  have hset : (r⁻¹ : ℝ) • {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < r} =
      {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact mul_pos (inv_pos.mpr hr) hx.1
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        nlinarith [hx.2, inv_mul_cancel₀ hr.ne', inv_pos.mpr hr]
    · intro hy
      refine ⟨r • y, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_pos hr hy.1
      · rw [norm_smul, Real.norm_of_nonneg hr.le]
        nlinarith [hy.2, hr]
      · change r⁻¹ • (r • y) = y
        rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hscaled : IsSimplyConnected
      ((r⁻¹ : ℝ) • {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < r}) := by
    rw [hset]
    exact h1
  exact (isSimplyConnected_smul_set₀_iff (c := (r⁻¹ : ℝ))
    (s := {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < r}) (inv_ne_zero hr.ne')).mp hscaled

/-- Composition of the homomorphisms induced on fundamental groups. -/
theorem fundamentalGroup_map_comp
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  apply CategoryTheory.End.ext
  change ((FundamentalGroup.map f x p).asHom).map g =
    (FundamentalGroup.map (g.comp f) x p).asHom
  rw [show (FundamentalGroup.map f x p).asHom = p.asHom.map f from rfl,
    show (FundamentalGroup.map (g.comp f) x p).asHom = p.asHom.map (g.comp f) from rfl,
    Path.Homotopic.Quotient.map_comp]

/-- Removing the actual attaching circle from the full normal tube `B r × Circle`
leaves `PB r × Circle`; the induced map between their fundamental groups is
bijective at every basepoint. -/
theorem tubeInclusion_fundamentalGroup_map_bijective
    (r : ℝ) (hr : 0 < r) (x : PB r × Circle) :
    Function.Bijective (FundamentalGroup.map (tubeInclusion r) x) := by
  haveI : SimplyConnectedSpace (PB r) := simplyConnectedSpace_puncturedBall r hr
  haveI : SimplyConnectedSpace (B r) := simplyConnectedSpace_ball r hr
  let eB : FundamentalGroup (B r × Circle) (inc r x.1, x.2) ≃*
      FundamentalGroup Circle x.2 :=
    fundamentalGroupProdRightEquivOfSimplyConnected (inc r x.1) x.2
  let eP : FundamentalGroup (PB r × Circle) x ≃*
      FundamentalGroup Circle x.2 :=
    fundamentalGroupProdRightEquivOfSimplyConnected x.1 x.2
  have hB : (eB : FundamentalGroup (B r × Circle) (inc r x.1, x.2) →*
      FundamentalGroup Circle x.2) =
      FundamentalGroup.map ContinuousMap.snd (inc r x.1, x.2) :=
    fundamentalGroupProdRightEquivOfSimplyConnected_toMonoidHom _ _
  have hP : (eP : FundamentalGroup (PB r × Circle) x →* FundamentalGroup Circle x.2) =
      FundamentalGroup.map ContinuousMap.snd x :=
    fundamentalGroupProdRightEquivOfSimplyConnected_toMonoidHom _ _
  have hcomp :
      (eB : FundamentalGroup (B r × Circle) (inc r x.1, x.2) →*
        FundamentalGroup Circle x.2).comp
        (FundamentalGroup.map (tubeInclusion r) x) =
      (eP : FundamentalGroup (PB r × Circle) x →*
        FundamentalGroup Circle x.2) := by
    rw [hB, hP]
    change (FundamentalGroup.map ContinuousMap.snd ((tubeInclusion r) x)).comp
        (FundamentalGroup.map (tubeInclusion r) x) =
      FundamentalGroup.map ContinuousMap.snd x
    rw [fundamentalGroup_map_comp]
    rfl
  have hpoint : ∀ p : FundamentalGroup (PB r × Circle) x,
      eB (FundamentalGroup.map (tubeInclusion r) x p) = eP p := by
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

end Poincare4D.PuncturedThreeBallPi1
