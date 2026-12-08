import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_35_SeamBudget4D

/-! Quantitative endpoint compatibility with the torus-side regular
tube: its outgoing radius lies in the interval [1+3e/2,1+2e] and
its positive angular displacement is chosen linear in e, rather than
requiring an independent angular parameter after the tube exists. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25B_linear_seam_budget
    {R_out δ₀ c_A M_T M_st : ℝ}
    (hR : 1 < R_out) (hδ : 0 < δ₀) (hc : 0 < c_A)
    (hM : 1 ≤ M_T) (hSt : 1 ≤ M_st) :
    ∃ (ell e_cap : ℝ), 0 < ell ∧ ell ≤ 1/8 ∧ 0 < e_cap ∧
      ∀ e r_end qdist : ℝ, 0 < e → e ≤ e_cap →
        1+3*e/2 ≤ r_end → r_end ≤ 1+2*e →
        (3/4:ℝ)*ell*e ≤ qdist → qdist ≤ (5/4:ℝ)*ell*e →
        let r_mid₁ := r_end+e
        let r_mid := r_end+2*e
        1 < r_end ∧ r_end < r_mid₁ ∧ r_mid₁ < r_mid ∧ r_mid < R_out ∧
        0 < qdist ∧ qdist ≤ δ₀/2 ∧ r_mid-r_mid₁ ≤ r_end-1 ∧
        M_T * (qdist+(r_mid-1)) ≤ min (1/8) (c_A/(32*M_T)) ∧
        (2*M_st/(r_mid-r_mid₁))*(2*M_T*(qdist+(r_mid-1)^2)) ≤ 1/8 := by
  have hm : 0 < M_T := by linarith
  have hs : 0 < M_st := by linarith
  let C := min (1/8 : ℝ) (c_A/(32*M_T))
  have hC : 0 < C := lt_min (by norm_num) (div_pos hc (by positivity))
  let ell := min (1/8 : ℝ) (1/(128*M_st*M_T))
  have hell : 0 < ell := lt_min (by norm_num) (by positivity)
  have hell₁ : ell ≤ 1/8 := min_le_left _ _
  have hell₂ : ell ≤ 1/(128*M_st*M_T) := min_le_right _ _
  let e_cap := min ((R_out-1)/8) (min (δ₀/2)
    (min (C/(5*M_T)) (1/(4096*M_st*M_T))))
  have he_cap : 0 < e_cap := lt_min (by linarith) (lt_min (half_pos hδ)
    (lt_min (div_pos hC (by positivity)) (by positivity)))
  refine ⟨ell,e_cap,hell,hell₁,he_cap,?_⟩
  intro e r_end qdist he hec hrl hrh hql hqh r_mid₁ r_mid
  have heR : e ≤ (R_out-1)/8 := hec.trans (min_le_left _ _)
  have heδ : e ≤ δ₀/2 := hec.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heC : e ≤ C/(5*M_T) := hec.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have heM : e ≤ 1/(4096*M_st*M_T) := hec.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hq : 0 < qdist := lt_of_lt_of_le (by positivity) hql
  have hqe : qdist ≤ e := by
    have h := mul_le_mul_of_nonneg_right hell₁ he.le
    linarith
  have hgap : r_mid-r_mid₁ = e := by dsimp [r_mid,r_mid₁]; ring
  have hmid : 0 < r_mid-1 := by dsimp [r_mid]; linarith
  have hmide : r_mid-1 ≤ 4*e := by dsimp [r_mid]; linarith
  refine ⟨by linarith,by dsimp [r_mid₁]; linarith,by dsimp [r_mid₁,r_mid]; linarith,
    by dsimp [r_mid]; linarith,hq,hqe.trans heδ,by rw [hgap]; linarith,?_,?_⟩
  · change M_T*(qdist+(r_mid-1)) ≤ C
    exact (mul_le_mul_of_nonneg_left (by linarith : qdist+(r_mid-1) ≤ 5*e) hm.le).trans
      (by nlinarith only [(le_div_iff₀ (show 0 < 5*M_T by positivity)).mp heC])
  · rw [hgap]
    have hsq : (r_mid-1)^2 ≤ 16*e^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hmide) (show 0 ≤ 4*e+(r_mid-1) by linarith)]
    have hell' := (le_div_iff₀ (show 0 < 128*M_st*M_T by positivity)).mp hell₂
    have he' := (le_div_iff₀ (show 0 < 4096*M_st*M_T by positivity)).mp heM
    calc
      _ ≤ (2*M_st/e)*(2*M_T*((5/4:ℝ)*ell*e+16*e^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = 5*M_st*M_T*ell+64*M_st*M_T*e := by field_simp [he.ne']; ring
      _ ≤ 1/8 := by nlinarith only [hell',he']

#print axioms cdx25B_linear_seam_budget
end Poincare4DModern.Core
