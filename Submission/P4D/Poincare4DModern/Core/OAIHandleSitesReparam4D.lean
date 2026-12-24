import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIHandleSitesBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An actual smooth change of base coordinates from the OAI smaller
puncture sites to the native model's puncture sites. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

/-- The native and OAI punctured base disks are identified by an
actual global smooth diffeomorphism, affine on each closed site disk
and fixing a fixed neighborhood of the outer boundary. -/
theorem exists_oaiHandleSites_halfRadiusReparam (g : ℕ) (hg : 1 ≤ g) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ u : Euc2, 7/8 ≤ ‖u‖ → ψ.toEquiv u = u) ∧
      (∀ j : Fin g, ∀ w : Euc2, ‖w‖ ≤ 1 →
        ψ.toEquiv (punctureCenter g j + (punctureRadius g/2) • w) =
          punctureCenter g j + punctureRadius g • w) ∧
      (∀ u : Euc2, ‖ψ.toEquiv u‖ ≤ 1 ↔ ‖u‖ ≤ 1) ∧
      (∀ j : Fin g, ∀ u : Euc2,
        punctureRadius g ≤ ‖ψ.toEquiv u - punctureCenter g j‖ ↔
          punctureRadius g/2 ≤ ‖u-punctureCenter g j‖) ∧
      (∀ j : Fin g, ∀ u : Euc2,
        ‖ψ.toEquiv u - punctureCenter g j‖ = punctureRadius g ↔
          ‖u-punctureCenter g j‖ = punctureRadius g/2) := by
  let c := punctureCenter g
  let r := punctureRadius g
  have hr : 0 < r := punctureRadius_pos hg
  have hrhalf : 0 < r/2 := half_pos hr
  have hc (j : Fin g) : ‖c j‖ + r < 1/4 :=
    punctureCenter_norm_add_radius_lt_quarter hg j
  have hsep (i j : Fin g) (hij : i ≠ j) :
      2*r < ‖c i-c j‖ := by
    have h := punctureCenter_sep hg hij
    change 4 * r ≤ ‖c i - c j‖ at h
    linarith
  obtain ⟨ψ,hfix,hmap⟩ := exists_2d_disc_moving_diffeo
    (η := 1/2) (by norm_num) (by norm_num) c c (fun _ => r) (fun _ => r/2)
    (fun _ => hr) (fun _ => hrhalf) (fun j => by linarith [hc j])
    (fun j => by linarith [hc j]) (fun i j hij => by linarith [hsep i j hij])
    (fun i j hij => by linarith [hsep i j hij])
  have hfix' (u : Euc2) (hu : 7/8 ≤ ‖u‖) : ψ.toEquiv u = u := hfix u (by linarith)
  have hunit (u : Euc2) : ‖ψ.toEquiv u‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
    constructor <;> intro h
    · by_contra hgt
      push Not at hgt
      rw [hfix' u (by linarith)] at h
      linarith
    · by_contra hgt
      push Not at hgt
      have hEq : ψ.toEquiv u = u :=
        ψ.toEquiv.injective (hfix' (ψ.toEquiv u) (by linarith))
      rw [hEq] at hgt
      linarith
  have hball (j : Fin g) (u : Euc2) :
      ‖ψ.toEquiv u-c j‖ < r ↔ ‖u-c j‖ < r/2 := by
    constructor
    · intro hlt
      let w : Euc2 := r⁻¹ • (ψ.toEquiv u-c j)
      have hw : ‖w‖ < 1 := by
        dsimp only [w]
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_eq_div,div_lt_one hr]
        exact hlt
      have hM := hmap j w hw.le
      have hEq : c j + r • w = ψ.toEquiv u := by
        dsimp only [w]
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
      rw [hEq] at hM
      have hu := ψ.toEquiv.injective hM
      rw [← hu,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hrhalf]
      nlinarith
    · intro hlt
      let w : Euc2 := (r/2)⁻¹ • (u-c j)
      have hw : ‖w‖ < 1 := by
        dsimp only [w]
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hrhalf,inv_mul_eq_div,div_lt_one hrhalf]
        exact hlt
      have hu : c j + (r/2) • w = u := by
        dsimp only [w]
        rw [smul_smul,mul_inv_cancel₀ hrhalf.ne',one_smul,add_sub_cancel]
      rw [← hu,hmap j w hw.le,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      nlinarith
  have hsphere (j : Fin g) (u : Euc2) :
      ‖ψ.toEquiv u-c j‖ = r ↔ ‖u-c j‖ = r/2 := by
    constructor
    · intro heq
      let w : Euc2 := r⁻¹ • (ψ.toEquiv u-c j)
      have hw : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,heq,inv_mul_cancel₀ hr.ne']
      have hM := hmap j w hw.le
      have hEq : c j + r • w = ψ.toEquiv u := by
        dsimp only [w]
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
      rw [hEq] at hM
      have hu := ψ.toEquiv.injective hM
      rw [← hu,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hrhalf,hw,mul_one]
    · intro heq
      let w : Euc2 := (r/2)⁻¹ • (u-c j)
      have hw : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hrhalf,heq,inv_mul_cancel₀ hrhalf.ne']
      have hu : c j + (r/2) • w = u := by
        dsimp only [w]
        rw [smul_smul,mul_inv_cancel₀ hrhalf.ne',one_smul,add_sub_cancel]
      rw [← hu,hmap j w hw.le,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hw,mul_one]
  refine ⟨ψ,hfix',hmap,hunit,fun j u => ?_,hsphere⟩
  exact not_lt.symm.trans ((not_congr (hball j u)).trans not_lt)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_oaiHandleSites_halfRadiusReparam
