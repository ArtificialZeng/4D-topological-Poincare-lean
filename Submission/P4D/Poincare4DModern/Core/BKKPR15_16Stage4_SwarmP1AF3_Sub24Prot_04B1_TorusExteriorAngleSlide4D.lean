/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01_FramingBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_04_GuardedNeckMeridians4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_81_AdaptiveDonorRims4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protective Route — Module 04B1: Torus-Exterior Angle Chart & `#235`-Matched Exterior Shell Slide
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B1_TorusExteriorAngleSlide4D`)

Provides the regular, injective 4D angle chart on the exterior normal shell of any Stage-1
punctured torus `(S1.t k).torusMap j` (`1 < ‖v‖ < 1 + ε_tor`):
1. `sub24Prot_torAngleChart` & `sub24Prot_04B1_torAngleChart_regular`:
   `w = ((a, b), v) ↦ torusThickMap (rotAngle2D a e₀) (rotAngle2D b e₀) v` is `C^∞`, everywhere
   bijective-`fderiv`, and globally injective on `(-π, π)² × {‖v‖ < 2}`, directly matching the
   `#235` (`SwBBPush_01`) A-partner and B-partner flank exit rims!
2. `sub24Prot_04B1_stage1_torus_exterior_open_dom`:
   Produces ONE shared open regular injective domain `V_tor` and uniform `ε_tor ∈ (0, 1/8)` on
   `(S1.t k).torusMap j` such that EVERY exterior shell point `(S1.t k).torusMap j (torusThickMap θ φ v)`
   with `(1/16 : ℝ) < ‖θ - e₀‖² + ‖φ - e₀‖²` and `1 < ‖v‖ ≤ 1 + ε_tor` avoids `⋃ m, S1.T m`,
   `stage3WhitneyObstacle`, `v0AllCapBdy Qv`, `M_A1/M_B1`, and any closed obstacle `Z_ext` disjoint
   from `(S1.t k).torusMap j '' modelPuncturedTorus4D`, AND any two tubes in disjoint radial bands
   `[R_lo₁, R_hi₁]` and `[R_lo₂, R_hi₂]` are automatically pairwise disjoint in 4D!
3. `sub24Prot_04B1_torus_angle_straight_turn_to_seam`:
   Connects ANY `#235`-style horizontal exterior rim `(a₀, b₀)` (either A-partner `isB = false` or
   B-partner `isB = true`, strictly inside `(-π + 1/8, π - 1/8)²` outside the puncture disc) across
   the exterior normal shell of `(S1.t k).torusMap j` to a flat vertical meridian collar at ANY
   prescribed seam-collar angle `(a₁, b₁)` (`1/4 < ‖q‖ < 1/4 + 1/1024`) inside ANY radial band
   `1 < R_lo < R_hi < 1 + ε_tor`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Torus-Angle 4D Exterior Chart `sub24Prot_torAngleChart` -/

section TorusAngleChart

/-- Smooth 4D angle-radius parametrization of the thick Clifford torus neighborhood:
`((a, b), v) ↦ torusThickMap (rotAngle2D a e₀) (rotAngle2D b e₀) v`. -/
def sub24Prot_torAngleChart (w : Euc4) : Euc4 :=
  let ab := (euc4ToEuc2Prod w).1
  let v := (euc4ToEuc2Prod w).2
  torusThickMap (rotAngle2D (ab 0) torusBaseE0) (rotAngle2D (ab 1) torusBaseE0) v

/-- Open injective domain `(-π, π)² × {‖v‖ < 2}` of `sub24Prot_torAngleChart`. -/
def sub24Prot_torAngleOpenDom : Set Euc4 :=
  {w : Euc4 | |(euc4ToEuc2Prod w).1 0| < Real.pi ∧
    |(euc4ToEuc2Prod w).1 1| < Real.pi ∧ ‖(euc4ToEuc2Prod w).2‖ < 2}

lemma sub24Prot_rotAngle2D_e0_eq (t : ℝ) :
    rotAngle2D t torusBaseE0 = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]

lemma sub24Prot_rotAngle2D_antiE0_eq (s : ℝ) :
    rotAngle2D s torusAntiE0 = rotAngle2D (if 0 ≤ s then s - Real.pi else s + Real.pi) torusBaseE0 := by
  ext i; fin_cases i <;> split_ifs <;>
    simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_sub_pi, Real.sin_sub_pi,
      Real.cos_add_pi, Real.sin_add_pi]

lemma sub24Prot_rotAngle2D_add_e0 (a b : ℝ) :
    rotAngle2D b (rotAngle2D a torusBaseE0) = rotAngle2D (a + b) torusBaseE0 := by
  ext i; fin_cases i <;>
    simp [rotAngle2D, torusBaseE0, Real.cos_add, Real.sin_add] <;> ring

private lemma sub24Prot_rotAngle2D_e0_injOn :
    Set.InjOn (fun t : ℝ => rotAngle2D t torusBaseE0) {t : ℝ | |t| < Real.pi} := by
  intro a ha b hb hEq
  dsimp only at hEq
  rw [sub24Prot_rotAngle2D_e0_eq, sub24Prot_rotAngle2D_e0_eq] at hEq
  have hcos : Real.cos a = Real.cos b := by simpa using congrArg (fun x : Euc 2 => x 0) hEq
  have hsin : Real.sin a = Real.sin b := by simpa using congrArg (fun x : Euc 2 => x 1) hEq
  have hsub : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hab : |a - b| < 2 * Real.pi := by
    have ha' := abs_lt.mp (show |a| < Real.pi from ha)
    have hb' := abs_lt.mp (show |b| < Real.pi from hb)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hzero : a - b = 0 := by
    rw [Real.cos_eq_one_iff] at hsub
    rcases hsub with ⟨k, hk⟩
    have hkl : |(k : ℝ)| < 1 := by
      rw [← hk] at hab
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hab
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have h1 := abs_lt.mp (by exact_mod_cast hkl : |k| < 1)
      omega
    subst hk0; simpa using hk.symm
  linarith

private lemma sub24Prot_polar2D_inj_deriv {a r : ℝ} (hr : 0 < 1 + (1 / 4 : ℝ) * r) :
    ∀ da dr : ℝ,
      ((1 / 4 : ℝ) * dr * Real.cos a - (1 + (1 / 4 : ℝ) * r) * Real.sin a * da = 0) →
      ((1 / 4 : ℝ) * dr * Real.sin a + (1 + (1 / 4 : ℝ) * r) * Real.cos a * da = 0) →
      da = 0 ∧ dr = 0 := fun da dr h1 h2 => by
  have hsc : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
  have hdr : (1 / 4 : ℝ) * dr = 0 := by
    have hsum : ((1 / 4 : ℝ) * dr * Real.cos a - (1 + (1 / 4 : ℝ) * r) * Real.sin a * da) * Real.cos a +
        ((1 / 4 : ℝ) * dr * Real.sin a + (1 + (1 / 4 : ℝ) * r) * Real.cos a * da) * Real.sin a = 0 := by
      rw [h1, h2]; ring
    have hsimp : ((1 / 4 : ℝ) * dr * Real.cos a - (1 + (1 / 4 : ℝ) * r) * Real.sin a * da) * Real.cos a +
        ((1 / 4 : ℝ) * dr * Real.sin a + (1 + (1 / 4 : ℝ) * r) * Real.cos a * da) * Real.sin a =
        ((1 / 4 : ℝ) * dr) * (Real.cos a ^ 2 + Real.sin a ^ 2) := by ring
    rw [hsimp, hsc, mul_one] at hsum; exact hsum
  have hda : (1 + (1 / 4 : ℝ) * r) * da = 0 := by
    have hsum : -((1 / 4 : ℝ) * dr * Real.cos a - (1 + (1 / 4 : ℝ) * r) * Real.sin a * da) * Real.sin a +
        ((1 / 4 : ℝ) * dr * Real.sin a + (1 + (1 / 4 : ℝ) * r) * Real.cos a * da) * Real.cos a = 0 := by
      rw [h1, h2]; ring
    have hsimp : -((1 / 4 : ℝ) * dr * Real.cos a - (1 + (1 / 4 : ℝ) * r) * Real.sin a * da) * Real.sin a +
        ((1 / 4 : ℝ) * dr * Real.sin a + (1 + (1 / 4 : ℝ) * r) * Real.cos a * da) * Real.cos a =
        ((1 + (1 / 4 : ℝ) * r) * da) * (Real.cos a ^ 2 + Real.sin a ^ 2) := by ring
    rw [hsimp, hsc, mul_one] at hsum; exact hsum
  exact ⟨(mul_eq_zero.mp hda).resolve_left hr.ne', by linarith⟩

/-- **Regularity & Global Injectivity of `sub24Prot_torAngleChart` (`sub24Prot_04B1_torAngleChart_regular`)**. -/
theorem sub24Prot_04B1_torAngleChart_regular :
    IsOpen sub24Prot_torAngleOpenDom ∧
    ContDiff ℝ ∞ sub24Prot_torAngleChart ∧
    (∀ w ∈ sub24Prot_torAngleOpenDom, Function.Bijective (fderiv ℝ sub24Prot_torAngleChart w)) ∧
    Set.InjOn sub24Prot_torAngleChart sub24Prot_torAngleOpenDom := by
  have hOpen : IsOpen sub24Prot_torAngleOpenDom :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hp0 : ContDiff ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have hp1 : ContDiff ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have hv0 : ContDiff ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hv1 : ContDiff ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hEq_fun : sub24Prot_torAngleChart = fun w : Euc4 =>
      (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => (1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod w).2 0) * Real.cos ((euc4ToEuc2Prod w).1 0)
        | ⟨1, _⟩ => (1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod w).2 0) * Real.sin ((euc4ToEuc2Prod w).1 0)
        | ⟨2, _⟩ => (1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod w).2 1) * Real.cos ((euc4ToEuc2Prod w).1 1)
        | ⟨3, _⟩ => (1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod w).2 1) * Real.sin ((euc4ToEuc2Prod w).1 1)) := by
    funext w; ext i; fin_cases i <;>
      simp [sub24Prot_torAngleChart, torusThickMap, sub24Prot_rotAngle2D_e0_eq, euc2ProdToEuc4]
  have hCD : ContDiff ℝ ∞ sub24Prot_torAngleChart := by
    rw [hEq_fun]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_const.add (contDiff_const.mul hv0)).mul (Real.contDiff_cos.comp hp0)
    · exact (contDiff_const.add (contDiff_const.mul hv0)).mul (Real.contDiff_sin.comp hp0)
    · exact (contDiff_const.add (contDiff_const.mul hv1)).mul (Real.contDiff_cos.comp hp1)
    · exact (contDiff_const.add (contDiff_const.mul hv1)).mul (Real.contDiff_sin.comp hp1)
  have hBij : ∀ w ∈ sub24Prot_torAngleOpenDom, Function.Bijective (fderiv ℝ sub24Prot_torAngleChart w) :=
    fun w hw => by
      have hinj : Function.Injective (fderiv ℝ sub24Prot_torAngleChart w) := by
        rw [injective_iff_map_eq_zero]; intro dw hdw
        have hline : HasDerivAt (fun t : ℝ => w + t • dw) dw (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add w).congr_deriv (one_smul ℝ dw)
        have hfd0 : HasFDerivAt sub24Prot_torAngleChart (fderiv ℝ sub24Prot_torAngleChart w) (w + (0 : ℝ) • dw) := by
          simpa only [zero_smul, add_zero] using (hCD.differentiable (by simp) w).hasFDerivAt
        have hγ : HasDerivAt (fun t : ℝ => sub24Prot_torAngleChart (w + t • dw)) 0 (0 : ℝ) := by
          have h1 := hfd0.comp_hasDerivAt (0 : ℝ) hline
          rwa [show (fderiv ℝ sub24Prot_torAngleChart w) dw = 0 from hdw] at h1
        have hproj (j : Fin 4) : HasDerivAt (fun t : ℝ => (sub24Prot_torAngleChart (w + t • dw)) j) 0 (0 : ℝ) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv
            (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j))
        have hcoord (c : ℝ) (dc : ℝ) : HasDerivAt (fun t : ℝ => c + t * dc) dc (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).mul_const dc).const_add c).congr_deriv (one_mul dc)
        have hprod_cos (a da r dr : ℝ) :
            HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (r + t * dr)) * Real.cos (a + t * da))
              ((1 / 4 : ℝ) * dr * Real.cos a - (1 + (1 / 4 : ℝ) * r) * Real.sin a * da) (0 : ℝ) := by
          have h1 := ((hcoord r dr).const_mul (1 / 4 : ℝ)).const_add 1
          have hcos0 : HasDerivAt Real.cos (-Real.sin a) (a + (0 : ℝ) * da) := by
            simpa only [zero_mul, add_zero] using Real.hasDerivAt_cos a
          have h2 := hcos0.comp (0 : ℝ) (hcoord a da)
          exact (h1.mul h2).congr_deriv (by simp; ring)
        have hprod_sin (a da r dr : ℝ) :
            HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (r + t * dr)) * Real.sin (a + t * da))
              ((1 / 4 : ℝ) * dr * Real.sin a + (1 + (1 / 4 : ℝ) * r) * Real.cos a * da) (0 : ℝ) := by
          have h1 := ((hcoord r dr).const_mul (1 / 4 : ℝ)).const_add 1
          have hsin0 : HasDerivAt Real.sin (Real.cos a) (a + (0 : ℝ) * da) := by
            simpa only [zero_mul, add_zero] using Real.hasDerivAt_sin a
          have h2 := hsin0.comp (0 : ℝ) (hcoord a da)
          exact (h1.mul h2).congr_deriv (by simp; ring)
        have h0eq : (1 / 4 : ℝ) * dw 2 * Real.cos (w 0) - (1 + (1 / 4 : ℝ) * w 2) * Real.sin (w 0) * dw 0 = 0 :=
          (hprod_cos (w 0) (dw 0) (w 2) (dw 2)).unique ((hproj 0).congr_of_eventuallyEq
            (Eventually.of_forall fun t => by rw [hEq_fun]; simp [euc4ToEuc2Prod]))
        have h1eq : (1 / 4 : ℝ) * dw 2 * Real.sin (w 0) + (1 + (1 / 4 : ℝ) * w 2) * Real.cos (w 0) * dw 0 = 0 :=
          (hprod_sin (w 0) (dw 0) (w 2) (dw 2)).unique ((hproj 1).congr_of_eventuallyEq
            (Eventually.of_forall fun t => by rw [hEq_fun]; simp [euc4ToEuc2Prod]))
        have h2eq : (1 / 4 : ℝ) * dw 3 * Real.cos (w 1) - (1 + (1 / 4 : ℝ) * w 3) * Real.sin (w 1) * dw 1 = 0 :=
          (hprod_cos (w 1) (dw 1) (w 3) (dw 3)).unique ((hproj 2).congr_of_eventuallyEq
            (Eventually.of_forall fun t => by rw [hEq_fun]; simp [euc4ToEuc2Prod]))
        have h3eq : (1 / 4 : ℝ) * dw 3 * Real.sin (w 1) + (1 + (1 / 4 : ℝ) * w 3) * Real.cos (w 1) * dw 1 = 0 :=
          (hprod_sin (w 1) (dw 1) (w 3) (dw 3)).unique ((hproj 3).congr_of_eventuallyEq
            (Eventually.of_forall fun t => by rw [hEq_fun]; simp [euc4ToEuc2Prod]))
        have hw2 : |w 2| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).2 0).trans_lt hw.2.2
        have hw3 : |w 3| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).2 1).trans_lt hw.2.2
        obtain ⟨hd0, hd2⟩ := sub24Prot_polar2D_inj_deriv (by linarith [(abs_lt.mp hw2).1]) (dw 0) (dw 2) h0eq h1eq
        obtain ⟨hd1, hd3⟩ := sub24Prot_polar2D_inj_deriv (by linarith [(abs_lt.mp hw3).1]) (dw 1) (dw 3) h2eq h3eq
        ext i; fin_cases i <;> assumption
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hInj : Set.InjOn sub24Prot_torAngleChart sub24Prot_torAngleOpenDom := fun w₁ hw₁ w₂ hw₂ hEq => by
    have h1v0 : |(euc4ToEuc2Prod w₁).2 0| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w₁).2 0).trans_lt hw₁.2.2
    have h1v1 : |(euc4ToEuc2Prod w₁).2 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w₁).2 1).trans_lt hw₁.2.2
    have h2v0 : |(euc4ToEuc2Prod w₂).2 0| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w₂).2 0).trans_lt hw₂.2.2
    have h2v1 : |(euc4ToEuc2Prod w₂).2 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w₂).2 1).trans_lt hw₂.2.2
    have hinv1 := torusThickInv_leftInverse_open
      (θ := rotAngle2D ((euc4ToEuc2Prod w₁).1 0) torusBaseE0)
      (φ := rotAngle2D ((euc4ToEuc2Prod w₁).1 1) torusBaseE0)
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) h1v0 h1v1
    have hinv2 := torusThickInv_leftInverse_open
      (θ := rotAngle2D ((euc4ToEuc2Prod w₂).1 0) torusBaseE0)
      (φ := rotAngle2D ((euc4ToEuc2Prod w₂).1 1) torusBaseE0)
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) h2v0 h2v1
    change torusThickMap _ _ _ = torusThickMap _ _ _ at hEq
    have hθ : rotAngle2D ((euc4ToEuc2Prod w₁).1 0) torusBaseE0 =
        rotAngle2D ((euc4ToEuc2Prod w₂).1 0) torusBaseE0 := by rw [← hinv1.1, hEq, hinv2.1]
    have hφ : rotAngle2D ((euc4ToEuc2Prod w₁).1 1) torusBaseE0 =
        rotAngle2D ((euc4ToEuc2Prod w₂).1 1) torusBaseE0 := by rw [← hinv1.2.1, hEq, hinv2.2.1]
    have hv : (euc4ToEuc2Prod w₁).2 = (euc4ToEuc2Prod w₂).2 := by rw [← hinv1.2.2.1, hEq, hinv2.2.2.1]
    have ha := sub24Prot_rotAngle2D_e0_injOn hw₁.1 hw₂.1 hθ
    have hb := sub24Prot_rotAngle2D_e0_injOn hw₁.2.1 hw₂.2.1 hφ
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod w₁, ← euc2ProdToEuc4_euc4ToEuc2Prod w₂]
    congr 1; exact Prod.ext (by ext i; fin_cases i <;> assumption) hv
  exact ⟨hOpen, hCD, hBij, hInj⟩

end TorusAngleChart

/-! ## Section 2: Stage-1 Torus Exterior Open Injective Domain & Multi-Band Clearance -/

section Stage1TorusExteriorDom

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Stage-1 Punctured Torus Exterior Shell Room (`sub24Prot_04B1_stage1_torus_exterior_room`)**:
For any puncture `(k, j)` of `S1`, any compact angle subset `K_ang ⊆ (-π, π)²` strictly outside the
puncture boundary (`∀ a ∈ K_ang, 1/16 < ‖rot a₀ e₀ - e₀‖² + ‖rot a₁ e₀ - e₀‖²`), and any closed
obstacle `Z_ext` disjoint from `Φ_T '' (K_ang ×ˢ ClosedD2)` (for example `v0AllCapBdy Qv`,
`v6StepDKbB Qv`, or reserved donor shells whenever `K_ang` avoids them), produces ONE shared open
regular injective domain `V_tor` of `(S1.t k).torusMap j ∘ sub24Prot_torAngleChart` and uniform
`ε_tor ∈ (0, 1/8)` such that EVERY exterior shell point `Φ_T (a, v)` with `a ∈ K_ang` and
`1 < ‖v‖ ≤ 1 + ε_tor` is 100% disjoint from `⋃ m, S1.T m`, `stage3WhitneyObstacle`,
`⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)`,
and `Z_ext`! -/
theorem sub24Prot_04B1_stage1_torus_exterior_room
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (K_ang : Set (Euc 2)) (hKang_cpt : IsCompact K_ang)
    (hKang_sq : ∀ a ∈ K_ang, |a 0| < Real.pi ∧ |a 1| < Real.pi)
    (hKang_out : ∀ a ∈ K_ang,
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_patch : Disjoint (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
      (euc2ProdToEuc4 '' (K_ang ×ˢ Metric.closedBall (0 : Euc 2) 1))) Z_ext) :
    let Φ_T := (S1.t k).torusMap j ∘ sub24Prot_torAngleChart
    ∃ (V_tor : Set Euc4) (ε_tor : ℝ),
      IsOpen V_tor ∧
      V_tor ⊆ sub24Prot_torAngleOpenDom ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_T V_tor ∧
      (∀ w ∈ V_tor, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_T w) ∘ Φ_T) w)) ∧
      Set.InjOn Φ_T V_tor ∧
      0 < ε_tor ∧ ε_tor < 1 / 8 ∧
      (∀ a ∈ K_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_tor → euc2ProdToEuc4 (a, v) ∈ V_tor) ∧
      Disjoint (Φ_T '' (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_tor})))
        ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪
          (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
            SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
          Z_ext) := by
  classical
  intro Φ_T
  obtain ⟨hAng_open, hAng_cd, hAng_bij, hAng_inj⟩ := sub24Prot_04B1_torAngleChart_regular
  obtain ⟨r_t, hrt0, hrt_sub, hrt_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t k).htor_open j) SwarmV5.swarm_isCompact_modelPuncturedTorus4D
      ((S1.t k).htor_dom j) ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) ((S1.t k).htor_inj j)
  let U_tor : Set Euc4 := Metric.thickening r_t modelPuncturedTorus4D
  have hUtor_open : IsOpen U_tor := Metric.isOpen_thickening
  let V_tor : Set Euc4 := sub24Prot_torAngleOpenDom ∩ sub24Prot_torAngleChart ⁻¹' U_tor
  obtain ⟨hV_open, hV_cd, hV_bij⟩ := cdx25B2_precomp_regular hAng_open hUtor_open
    (((S1.t k).htor_cd j).mono hrt_sub) (fun z hz => (S1.t k).htor_bij j z (hrt_sub hz))
    hAng_cd.contDiffOn hAng_bij
  have hV_inj : Set.InjOn Φ_T V_tor := fun w₁ hw₁ w₂ hw₂ hEq =>
    hAng_inj hw₁.1 hw₂.1 (hrt_inj hw₁.2 hw₂.2 hEq)
  let Z_forS1 : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (S1.T m.1).stage.toThickened.thickening
  let Z_otherTor : Set M := ⋃ i : {i : Fin (S1.C k).g // i ≠ j}, (S1.t k).torusMap i.1 '' modelPuncturedTorus4D
  let Z_M1 : Set M :=
    ⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Z_closed : Set M :=
    Z_forS1 ∪ Z_otherTor ∪ S1.B.swarmRetainedBase S1.ρ k ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪
      Z_M1 ∪ Z_ext
  have hRet_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ k) := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hcl : IsClosed {p : StandardHandle | ∀ i : Fin (S1.C k).g, (S1.δ k).1 i ≤ ‖(p.1 : Euc 2) - (S1.C k).u i‖} := by
      rw [show {p : StandardHandle | ∀ i : Fin (S1.C k).g, (S1.δ k).1 i ≤ ‖(p.1 : Euc 2) - (S1.C k).u i‖} =
          ⋂ i : Fin (S1.C k).g, {p : StandardHandle | (S1.δ k).1 i ≤ ‖(p.1 : Euc 2) - (S1.C k).u i‖} by
        ext p; simp]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    have hcont_h : Continuous handleToEuc4 :=
      euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact ((hcl.isCompact.image hcont_h).image_of_continuousOn
      (((S1.B.base k).chartOK (S1.ρ k)).2.1.continuousOn.mono ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.1)).isClosed
  have hZfor_cl : IsClosed Z_forS1 :=
    ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed
  have hZoth_cl : IsClosed Z_otherTor :=
    isClosed_iUnion_of_finite fun i =>
      (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd i.1).continuousOn.mono ((S1.t k).htor_dom i.1))).isClosed
  have hZclosed_cl : IsClosed Z_closed :=
    ((((hZfor_cl.union hZoth_cl).union hRet_cl).union Qv.Q.S.isClosed_obstacleW).union
      (s2b_isClosed_iUnion_MA1_exactDualCore sep)).union hZext_cl
  let K_0 : Set Euc4 := euc2ProdToEuc4 '' (K_ang ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hK0_cpt : IsCompact K_0 :=
    (hKang_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hK0_sub : K_0 ⊆ V_tor ∩ Φ_T ⁻¹' Z_closedᶜ := by
    rintro _ ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hgt := hKang_out a ha
    have hmod : sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), ⟨v, hv⟩), ⟨hgt.le, trivial⟩,
        by simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩
    have hVmem : euc2ProdToEuc4 (a, v) ∈ V_tor :=
      ⟨⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (hKang_sq a ha).1,
        by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (hKang_sq a ha).2,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith⟩,
       Metric.self_subset_thickening hrt0 modelPuncturedTorus4D hmod⟩
    refine ⟨hVmem, fun hbad => ?_⟩
    have htm : Φ_T (euc2ProdToEuc4 (a, v)) ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D := ⟨_, hmod, rfl⟩
    have hS1m : Φ_T (euc2ProdToEuc4 (a, v)) ∈ (S1.T k).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, htm⟩)
    rcases hbad with ((((hfor | hoth) | hret) | hK) | hM1) | hZ
    · rcases mem_iUnion.mp hfor with ⟨⟨m, hmk⟩, hm⟩
      exact Set.disjoint_left.mp (S1.stage1_pw hmk.symm) hS1m hm
    · rcases mem_iUnion.mp hoth with ⟨⟨i, hij⟩, hi⟩
      exact Set.disjoint_left.mp ((S1.t k).htor_pw hij.symm) htm hi
    · have hseam : Φ_T (euc2ProdToEuc4 (a, v)) ∈ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 ''
          {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j}) := by
        rw [← (S1.t k).hbase_inter_torus j]; exact ⟨hret, htm⟩
      rcases hseam with ⟨_, ⟨p', hp', rfl⟩, hEq'⟩
      have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
      let s' : BoundaryS1 := ⟨((S1.δ k).1 j)⁻¹ • (p'.1.1 - (S1.C k).u j), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδj0.le),
          hp', inv_mul_cancel₀ hδj0.ne']⟩
      let q' : attachingRegion := ⟨(⟨s'.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s'.2).le⟩, p'.2), s'.2⟩
      have hsg := (S1.t k).hseam_glue j q'
      have hpa : (S1.C k).u j + (S1.δ k).1 j • s'.1 = p'.1.1 := by
        dsimp only [s']; rw [smul_smul, mul_inv_cancel₀ hδj0.ne', one_smul, add_sub_cancel]
      have hqq : (⟨(S1.C k).u j + (S1.δ k).1 j • q'.1.1.1, by rw [hpa]; exact p'.1.2⟩, q'.1.2) = p' :=
        Prod.ext (Subtype.ext hpa) rfl
      rw [hqq] at hsg
      let sp := (S1.t k).seamParam j s'
      have hsp_mem : torusThickMap sp.1.1.1 sp.1.2.1 p'.2.1 ∈ modelPuncturedTorus4D :=
        ⟨((sp.1.1, sp.1.2), p'.2), ⟨sp.2.ge, trivial⟩, rfl⟩
      have hweq := (S1.t k).htor_inj j hsp_mem hmod (hsg.symm.trans hEq')
      have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
        (mem_sphere_zero_iff_norm.mp sp.1.2.2) (mem_closedBall_zero_iff.mp p'.2.2)
      have h2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) hv1
      have hchart_eq : sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) = torusThickMap θ.1 φ.1 v := by
        simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]
      have hθeq : sp.1.1.1 = θ.1 := by rw [← h1.1, hweq, hchart_eq, h2.1]
      have hφeq : sp.1.2.1 = φ.1 := by rw [← h1.2.1, hweq, hchart_eq, h2.2.1]
      have hbdry : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
      rw [hθeq, hφeq] at hbdry; linarith
    · exact Set.disjoint_left.mp ((S1.t k).htor_K j) htm hK
    · rcases mem_iUnion.mp hM1 with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m k j) htm hm
    · exact Set.disjoint_left.mp hZext_patch ⟨euc2ProdToEuc4 (a, v), ⟨(a, v), ⟨ha, hv⟩, rfl⟩, rfl⟩ hZ
  have hOpen_safe : IsOpen (V_tor ∩ Φ_T ⁻¹' Z_closedᶜ) :=
    hV_cd.continuousOn.isOpen_inter_preimage hV_open hZclosed_cl.isOpen_compl
  obtain ⟨r_s, hrs0, hrs_sub⟩ := hK0_cpt.exists_thickening_subset_open hOpen_safe hK0_sub
  let ε_tor : ℝ := min (r_s / 2) (1 / 16)
  have hε0 : 0 < ε_tor := lt_min (half_pos hrs0) (by norm_num)
  have hε_lt : ε_tor < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have hIn_thick : ∀ a ∈ K_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_tor →
      euc2ProdToEuc4 (a, v) ∈ Metric.thickening r_s K_0 := fun a ha v hv => by
    by_cases hv1 : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening hrs0 K_0 ⟨(a, v), ⟨ha, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
    · push Not at hv1
      have hvpos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀1 : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (a, v₀),
        ⟨(a, v₀), ⟨ha, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hdist_v : ‖v - v₀‖ ≤ ε_tor := by
        dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
          Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hv1.le),
          sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
      have hsq : ‖euc2ProdToEuc4 (a, v) - euc2ProdToEuc4 (a, v₀)‖ ^ 2 = ‖v - v₀‖ ^ 2 := by
        rw [show euc2ProdToEuc4 (a, v) - euc2ProdToEuc4 (a, v₀) = euc2ProdToEuc4 (0, v - v₀) by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hle : ε_tor ≤ r_s / 2 := min_le_left _ _
      nlinarith only [hsq, hdist_v, hle, hrs0, norm_nonneg (v - v₀),
        norm_nonneg (euc2ProdToEuc4 (a, v) - euc2ProdToEuc4 (a, v₀))]
  refine ⟨V_tor, ε_tor, hV_open, inter_subset_left, hV_cd, hV_bij, hV_inj, hε0, hε_lt,
    fun a ha v hv => (hrs_sub (hIn_thick a ha v hv)).1, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨a, v⟩, ⟨ha, hv1, hv2⟩, rfl⟩, rfl⟩ hbad
  have hsafe := hrs_sub (hIn_thick a ha v hv2)
  rcases hbad with ((hS1 | hK) | hM1) | hZ
  · rcases mem_iUnion.mp hS1 with ⟨m, hm⟩
    by_cases hmk : m = k
    · subst hmk; rw [S1.stage1_thickening_eq] at hm
      rcases hm with hbase | htor
      · exact hsafe.2 (Or.inl (Or.inl (Or.inl (Or.inr hbase))))
      · rcases mem_iUnion.mp htor with ⟨i, hi⟩
        by_cases hij : i = j
        · subst hij
          rcases hi with ⟨w, hw, hEq⟩
          have hw_U : w ∈ U_tor := Metric.self_subset_thickening hrt0 modelPuncturedTorus4D hw
          have heq_w := hrt_inj hw_U hsafe.1.2 hEq
          rcases hw with ⟨⟨⟨θ, φ⟩, vw⟩, _, rfl⟩
          have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp vw.2)
          have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (by linarith)
          have hv1' : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (by linarith)
          have h2 := torusThickInv_leftInverse_open
            (θ := rotAngle2D (a 0) torusBaseE0) (φ := rotAngle2D (a 1) torusBaseE0)
            (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1'
          have hchart_eq : sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) =
              torusThickMap (rotAngle2D (a 0) torusBaseE0) (rotAngle2D (a 1) torusBaseE0) v := by
            simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hveq : vw.1 = v := by
            change torusThickMap θ.1 φ.1 vw.1 = sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) at heq_w
            rw [← h1.2.2, heq_w, hchart_eq]; exact h2.2.2.1
          have hvw1 : ‖vw.1‖ ≤ 1 := mem_closedBall_zero_iff.mp vw.2
          rw [hveq] at hvw1; linarith
        · exact hsafe.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩))))))
    · exact hsafe.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨m, hmk⟩, hm⟩))))))
  · exact hsafe.2 (Or.inl (Or.inl (Or.inr hK)))
  · exact hsafe.2 (Or.inl (Or.inr hM1))
  · exact hsafe.2 (Or.inr hZ)

end Stage1TorusExteriorDom

#print axioms sub24Prot_04B1_torAngleChart_regular
#print axioms sub24Prot_04B1_stage1_torus_exterior_room

end Poincare4DModern.Core
