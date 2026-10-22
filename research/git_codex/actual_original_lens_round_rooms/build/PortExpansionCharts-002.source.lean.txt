import ReflectedEuclideanChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms

def euclideanAffineChart (q : ℂ) (s : ℝ) (hs : s ≠ 0) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ :=
  ((euclideanCoordinates.symm.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph).trans
    (affineDiff q s hs).toPartialDiffeomorph).trans
      euclideanCoordinates.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph

theorem euclideanAffineChart_apply (q : ℂ) (s : ℝ) (hs : s ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    euclideanAffineChart q s hs u = euclideanCoordinates q + s • u := by
  change euclideanCoordinates (q + s • euclideanCoordinates.symm u) = _
  rw [map_add, map_smul, euclideanCoordinates.apply_symm_apply]

theorem euclideanAffineChart_source (q : ℂ) (s : ℝ) (hs : s ≠ 0) :
    (euclideanAffineChart q s hs).source = univ := by
  ext u
  change ((True ∧ True) ∧ True) ↔ True
  tauto

theorem euclideanAffineChart_derivative (q : ℂ) (s : ℝ) (hs : s ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (euclideanAffineChart q s hs)
      (s • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) u := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul s).const_add (euclideanCoordinates q)
  convert h using 1
  funext x
  exact euclideanAffineChart_apply q s hs x

theorem euclideanAffineChart_det (q : ℂ) (s : ℝ) (hs : s ≠ 0) :
    (fderiv ℝ (euclideanAffineChart q s hs) 0).det = s ^ 2 := by
  rw [(euclideanAffineChart_derivative q s hs 0).fderiv]
  change LinearMap.det (s • (1 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = _
  rw [LinearMap.det_smul]
  simp

/-- All source and image bounds for the actual expansion from radius a to literal 1/4.
The open support neighborhood has radius 1/2, so its frontier is never used as support. -/
theorem port_expansion_chart_inputs (q : ℂ) (a : ℝ) (ha : 0 < a)
    (haA : a < GlobalSelfPlumbing.portRadius) :
    let A := GlobalSelfPlumbing.portRadius
    let s := A / a
    let hs : s ≠ 0 := ne_of_gt (div_pos (by norm_num [A, GlobalSelfPlumbing.portRadius]) ha)
    Metric.closedBall 0 a ⊆ (euclideanAffineChart q 1 one_ne_zero).source ∧
    Metric.closedBall 0 a ⊆ (euclideanAffineChart q s hs).source ∧
    (euclideanAffineChart q 1 one_ne_zero) '' Metric.closedBall 0 a ⊆
      Metric.ball (euclideanCoordinates q) (1/2) ∧
    (euclideanAffineChart q s hs) '' Metric.closedBall 0 a ⊆
      Metric.ball (euclideanCoordinates q) (1/2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      (1-t) • euclideanAffineChart q 1 one_ne_zero 0 +
        t • euclideanAffineChart q s hs 0 ∈ Metric.ball (euclideanCoordinates q) (1/2)) ∧
    0 < (fderiv ℝ (euclideanAffineChart q 1 one_ne_zero) 0).det *
      (fderiv ℝ (euclideanAffineChart q s hs) 0).det := by
  dsimp only
  have hA : (0 : ℝ) < GlobalSelfPlumbing.portRadius := by norm_num [GlobalSelfPlumbing.portRadius]
  have hs : 0 < GlobalSelfPlumbing.portRadius / a := div_pos hA ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [euclideanAffineChart_source]; exact subset_univ _
  · rw [euclideanAffineChart_source]; exact subset_univ _
  · rintro _ ⟨u,hu,rfl⟩
    rw [euclideanAffineChart_apply, one_smul, Metric.mem_ball, dist_self_add_left]
    have hu' : ‖u‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
    norm_num [GlobalSelfPlumbing.portRadius] at haA
    linarith
  · rintro _ ⟨u,hu,rfl⟩
    rw [euclideanAffineChart_apply, Metric.mem_ball, dist_self_add_left,
      norm_smul, Real.norm_of_nonneg hs.le]
    have hu' : ‖u‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
    have hb := mul_le_mul_of_nonneg_left hu' hs.le
    have he : (GlobalSelfPlumbing.portRadius / a) * a = GlobalSelfPlumbing.portRadius :=
      div_mul_cancel₀ _ (ne_of_gt ha)
    rw [he] at hb
    norm_num [GlobalSelfPlumbing.portRadius] at hb ⊢
    linarith
  · intro t ht
    rw [euclideanAffineChart_apply, euclideanAffineChart_apply]
    simp only [smul_zero, add_zero]
    rw [← add_smul, sub_add_cancel, one_smul]
    exact Metric.mem_ball_self (by norm_num)
  · rw [euclideanAffineChart_det, euclideanAffineChart_det]
    simpa using sq_pos_of_pos hs
end Poincare4D.ActualOriginalLensRoundRooms
