import NormalDiskRoundTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualContinuousNormalDiskRounding
open Set Function Filter Metric Topology

theorem radialRound_zero (L : ℂ →L[ℝ] ℂ) : radialRound L 0=0 := by
  simp [radialRound]

theorem radialRound_norm {L : ℂ →L[ℝ] ℂ} (hL : L.IsInvertible) (w : ℂ) :
    ‖radialRound L w‖=‖w‖ := by
  by_cases hw : w=0
  · subst w
    simp [radialRound_zero]
  obtain ⟨E,hE⟩ := hL
  have hLw : L w≠0 := by
    rw [←hE]
    exact fun h => hw (E.injective (h.trans (map_zero E).symm))
  rw [radialRound,norm_smul,Real.norm_of_nonneg
    (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hLw)

theorem radialRound_smul_nonneg (L : ℂ →L[ℝ] ℂ) (c : ℝ) (hc : 0≤c) (w : ℂ) :
    radialRound L (c • w)=c • radialRound L w := by
  by_cases hc0 : c=0
  · subst c
    simp [radialRound_zero]
  unfold radialRound
  rw [map_smul,norm_smul,norm_smul,Real.norm_of_nonneg hc,
    mul_div_mul_left _ _ hc0]
  simp only [smul_smul]
  congr 1
  ring

theorem radialRound_inverse_equiv (E : ℂ ≃L[ℝ] ℂ) (w : ℂ) :
    radialRound E.symm (radialRound E w)=w := by
  by_cases hw : w=0
  · subst w
    simp [radialRound_zero]
  have hEw : E w≠0 := fun h => hw (E.injective (h.trans (map_zero E).symm))
  have hratio : (‖w‖/‖E w‖)*(‖E w‖/‖w‖)=1 := by
    field_simp [norm_ne_zero_iff.mpr hw,norm_ne_zero_iff.mpr hEw]
  calc
    radialRound E.symm (radialRound E w)=
        (‖w‖/‖E w‖) • radialRound E.symm (E w) :=
      radialRound_smul_nonneg _ _ (div_nonneg (norm_nonneg _) (norm_nonneg _)) _
    _ = ((‖w‖/‖E w‖)*(‖E w‖/‖w‖)) • w := by
      change (‖w‖/‖E w‖) • ((‖E w‖/‖E.symm (E w)‖) • E.symm (E w))=_
      rw [E.symm_apply_apply,smul_smul]
    _ = w := by rw [hratio,one_smul]

theorem radialRound_inverse {L : ℂ →L[ℝ] ℂ} (hL : L.IsInvertible) (w : ℂ) :
    radialRound L.inverse (radialRound L w)=w := by
  obtain ⟨E,rfl⟩ := hL
  rw [ContinuousLinearMap.inverse_equiv]
  exact radialRound_inverse_equiv E w

theorem radialRound_inverse_right {L : ℂ →L[ℝ] ℂ} (hL : L.IsInvertible) (w : ℂ) :
    radialRound L (radialRound L.inverse w)=w := by
  obtain ⟨E,rfl⟩ := hL
  rw [ContinuousLinearMap.inverse_equiv]
  exact radialRound_inverse_equiv E.symm w

theorem inverse_invertible {L : ℂ →L[ℝ] ℂ} (hL : L.IsInvertible) : L.inverse.IsInvertible := by
  obtain ⟨E,rfl⟩ := hL
  rw [ContinuousLinearMap.inverse_equiv]
  exact ContinuousLinearMap.isInvertible_equiv

end Poincare4D.ActualContinuousNormalDiskRounding
