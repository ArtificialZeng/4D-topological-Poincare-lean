import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_67_WideVerticalBaseExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Quantitative seam-stage budgets. Choose the three descending radii
before the torus exit width; the quadratic proximity budget absorbs the
inverse width in the Taylor-based transition estimate. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A positive radial window and a uniform horizontal proximity budget
for the two Taylor estimates in the seam transition. The outer radius
is not changed. -/
theorem cdx25B2_seam_radii_budget
    {R_out δ₀ c_A M_T M_st : ℝ}
    (hR : 1 < R_out) (hδ : 0 < δ₀) (hc : 0 < c_A)
    (hM : 1 ≤ M_T) (hS : 1 ≤ M_st) :
    ∃ (r_end r_mid₁ r_mid e : ℝ),
      1 < r_end ∧ r_end < r_mid₁ ∧ r_mid₁ < r_mid ∧ r_mid < R_out ∧
      r_mid-r_mid₁ = r_end-1 ∧ r_mid₁-r_end = r_end-1 ∧
      0 < e ∧ e ≤ δ₀/2 ∧
      ∀ qdist : ℝ, 0 ≤ qdist → qdist ≤ e →
        M_T * (qdist + (r_mid - 1)) ≤ min (1/8) (c_A / (32*M_T)) ∧
        (2*M_st/(r_mid-r_mid₁)) *
          (2*M_T*(qdist+(r_mid-1)^2)) ≤ 1/8 := by
  have hm : 0 < M_T := by linarith
  have hs : 0 < M_st := by linarith
  let C := min (1/8 : ℝ) (c_A/(32*M_T))
  have hC : 0 < C := lt_min (by norm_num) (div_pos hc (by positivity))
  let t := min 1 (min ((R_out-1)/4) (min (C/(4*M_T)) (1/(320*M_st*M_T))))
  have ht : 0 < t := lt_min zero_lt_one (lt_min (by linarith)
    (lt_min (div_pos hC (by positivity)) (by positivity)))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htR : t ≤ (R_out-1)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have htC : t ≤ C/(4*M_T) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have htS : t ≤ 1/(320*M_st*M_T) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let e := min (t^2) (δ₀/2)
  refine ⟨1+t,1+2*t,1+3*t,e,by linarith,by linarith,by linarith,
    by linarith,by ring,by ring,lt_min (sq_pos_of_pos ht) (half_pos hδ),min_le_right _ _,?_⟩
  intro qdist _hq hqe
  have hqt : qdist ≤ t^2 := hqe.trans (min_le_left _ _)
  have htt : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have htC' := (le_div_iff₀ (show 0 < 4*M_T by positivity)).mp htC
  have htS' := (le_div_iff₀ (show 0 < 320*M_st*M_T by positivity)).mp htS
  constructor
  · change M_T * (qdist + (1 + 3*t - 1)) ≤ C
    calc
      _ ≤ M_T * (4*t) := mul_le_mul_of_nonneg_left (by linarith) hm.le
      _ ≤ C := by nlinarith only [htC']
  · rw [show 1+3*t-(1+2*t) = t by ring,show 1+3*t-1 = 3*t by ring]
    calc
      _ ≤ (2*M_st/t) * (2*M_T*(10*t^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hqt]
      _ = 40*M_st*M_T*t := by field_simp [ht.ne']; ring
      _ ≤ 1/8 := by nlinarith only [htS']

/-- The terminal disk radius can be made arbitrarily small while
satisfying all three thin-transition bounds. -/
theorem cdx25B2_seam_thin_budget
    {δ₀ c_A M_T M_st r_end r_mid₁ r_mid b : ℝ}
    (hδ : 0 < δ₀) (hc : 0 < c_A) (hM : 1 ≤ M_T)
    (hS : 1 ≤ M_st) (h₁ : r_end < r_mid₁) (h₂ : r_mid₁ < r_mid) (hb : 0 < b) :
    ∃ δ_tor : ℝ, 0 < δ_tor ∧ δ_tor ≤ b ∧ δ_tor ≤ δ₀/4 ∧
      M_T*δ_tor ≤ min (c_A/4) (min (1/16) ((r_mid-r_mid₁)/4)) ∧
      (2*M_st/(r_mid₁-r_end))*(M_T*δ_tor) ≤ 1/8 ∧
      (3+2*M_st/(r_mid₁-r_end)*δ_tor)*(M_T*δ_tor) ≤ c_A/(32*M_T) := by
  have hm : 0 < M_T := by linarith
  have hs : 0 < M_st := by linarith
  let K := 2*M_st/(r_mid₁-r_end)
  have hK : 0 < K := div_pos (by positivity) (sub_pos.mpr h₁)
  let C := min (c_A/4) (min (1/16) ((r_mid-r_mid₁)/4))
  have hC : 0 < C := lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  let δ := min b (min (δ₀/4) (min (C/M_T) (min
    (1/(8*K*M_T)) (c_A/(128*M_T*M_T)))))
  have hd : 0 < δ := lt_min hb (lt_min (by positivity)
    (lt_min (div_pos hC hm) (lt_min (by positivity) (by positivity))))
  have hdC : δ ≤ C/M_T := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hdK : δ ≤ 1/(8*K*M_T) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdA : δ ≤ c_A/(128*M_T*M_T) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hdK' := (le_div_iff₀ (show 0 < 8*K*M_T by positivity)).mp hdK
  have hdA' := (le_div_iff₀ (show 0 < 128*M_T*M_T by positivity)).mp hdA
  have hKδ : K*δ ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hM (show 0 ≤ K*δ by positivity)
    nlinarith only [hh,hdK']
  refine ⟨δ,hd,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_,?_,?_⟩
  · change M_T*δ ≤ C
    exact (mul_comm δ M_T ▸ (le_div_iff₀ hm).mp hdC)
  · change K*(M_T*δ) ≤ 1/8
    nlinarith only [hdK']
  · change (3+K*δ)*(M_T*δ) ≤ c_A/(32*M_T)
    apply (le_div_iff₀ (show 0 < 32*M_T by positivity)).mpr
    calc
      _ ≤ (4*(M_T*δ))*(32*M_T) := by
        gcongr
        linarith
      _ ≤ c_A := by nlinarith only [hdA']

/-- The quantitative Taylor and thin-disk estimates also force the
entire estimated normal fiber to stay strictly above unit radius,
provided the middle interval is no wider than the terminal margin.
This converts the model error estimate into carrier-side clearance
without reducing to the central circle. -/
theorem cdx25B2_seam_radial_clear
    {M_T M_st r_end r_mid₁ r_mid qdist δ_tor : ℝ}
    (_hM : 1 ≤ M_T) (hS : 1 ≤ M_st) (_hδ : 0 < δ_tor)
    (hr : 1 < r_end) (hgap : r_mid₁ < r_mid)
    (hwidth : r_mid-r_mid₁ ≤ r_end-1)
    (hB2 : (2*M_st/(r_mid-r_mid₁)) *
      (2*M_T*(qdist+(r_mid-1)^2)) ≤ 1/8)
    (hthin : M_T*δ_tor ≤ (r_mid-r_mid₁)/4)
    {v w : Euc 2} (hv : r_end ≤ ‖v‖)
    (herr : ‖w-v‖ ≤ 2*M_T*(qdist+(r_mid-1)^2)+M_T*δ_tor) :
    1 < ‖w‖ := by
  have hg : 0 < r_mid-r_mid₁ := sub_pos.mpr hgap
  let a := 2*M_T*(qdist+(r_mid-1)^2)
  have hA : a ≤ (r_mid-r_mid₁)/16 := by
    by_cases ha : 0 ≤ a
    · have h := mul_le_mul_of_nonneg_right (show 1 ≤ M_st from hS) ha
      have h' : (2*M_st)*a ≤ (1/8)*(r_mid-r_mid₁) := by
        apply (div_le_iff₀ hg).mp
        have hEq : (2*M_st*a)/(r_mid-r_mid₁) =
          (2*M_st/(r_mid-r_mid₁))*a := by ring
        rw [hEq]
        exact hB2
      linarith [show 2*a ≤ (2*M_st)*a by nlinarith only [h]]
    · linarith [hg]
  have hW : ‖v‖ ≤ ‖w-v‖+‖w‖ := by
    have h := norm_sub_le w (w-v)
    rwa [sub_sub_cancel,add_comm] at h 
  linarith [hA,hthin,herr,hW,hv,hwidth]

#print axioms cdx25B2_seam_radii_budget
#print axioms cdx25B2_seam_thin_budget
#print axioms cdx25B2_seam_radial_clear
end Poincare4DModern.Core
