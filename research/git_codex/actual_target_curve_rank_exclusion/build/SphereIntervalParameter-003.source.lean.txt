import TargetCurveRankTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualTargetCurveRankExclusion
open ActualFixedSheetTransverseStep ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology (CellBoundary)

/-- Smoothness uses the existing canonical sphere inclusion and a linear projection. -/
theorem smooth_theta : ContMDiff SphereModel 𝓘(ℝ, ℝ) ∞ theta := by
  have hp : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun v : E3 => (v 2 + 1) / 2) := by
    apply ContDiff.contMDiff
    exact ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 2).contDiff.add
      contDiff_const).div_const 2
  exact hp.comp cellBoundary3_val_smooth

/-- Both endpoint values and every intermediate parameter occur on the genuine sphere. -/
theorem range_theta : Set.range theta = Set.Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · rintro t ⟨u, rfl⟩
    have hb : |u.val 2| ≤ 1 := by
      simpa only [Real.norm_eq_abs, u.property] using PiLp.norm_apply_le u.val (2 : Fin 3)
    obtain ⟨hl, hr⟩ := abs_le.mp hb
    constructor <;> dsimp [theta] <;> linarith
  · intro t ht
    let a : ℝ := 2 * t - 1
    have ha : -1 ≤ a ∧ a ≤ 1 := by dsimp [a]; constructor <;> linarith [ht.1, ht.2]
    have hsq : 0 ≤ 1 - a ^ 2 := by nlinarith [sq_nonneg (a + 1), sq_nonneg (a - 1)]
    let v : E3 := !₂[Real.sqrt (1 - a ^ 2), 0, a]
    have hv : ‖v‖ = 1 := by
      have hnorm := EuclideanSpace.real_norm_sq_eq v
      have hroot := Real.sq_sqrt hsq
      simp [v, Fin.sum_univ_succ] at hnorm
      nlinarith [norm_nonneg v]
    refine ⟨⟨v, hv⟩, ?_⟩
    change (v 2 + 1) / 2 = t
    simp [v, a]

end Poincare4D.ActualTargetCurveRankExclusion
