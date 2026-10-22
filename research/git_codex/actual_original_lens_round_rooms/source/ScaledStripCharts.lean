import LensStripDeterminant
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms

theorem scaled_strip_fderiv_det (R : ℝ) {z : ℂ} (hz : z ∈ sourceStrip) :
    (fderiv ℝ (fun w => R • stripF w) z).det = -8 * R ^ 2 / Real.sqrt (lensQ z.re) := by
  change (fderiv ℝ (R • stripF) z).det = _
  rw [((hasFDerivAt_stripF hz).const_smul R).fderiv]
  change LinearMap.det (R • ((stripDerivative z) : ℂ →ₗ[ℝ] ℂ)) = _
  rw [LinearMap.det_smul, Complex.finrank_real_complex]
  have hd := strip_fderiv_det hz
  rw [(hasFDerivAt_stripF hz).fderiv] at hd
  change LinearMap.det ((stripDerivative z) : ℂ →ₗ[ℝ] ℂ) = _ at hd
  rw [hd]
  ring

theorem scaled_strip_det_negative {R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : z ∈ sourceStrip) :
    (fderiv ℝ (fun w => R • stripF w) z).det < 0 := by
  rw [scaled_strip_fderiv_det R hz]
  apply div_neg_of_neg_of_pos
  · nlinarith [sq_pos_of_pos hR]
  · exact Real.sqrt_pos.mpr (lensQ_pos hz)

def affineDiff (c : ℂ) (R : ℝ) (hR : R ≠ 0) : ℂ ≃ₘ[ℝ] ℂ where
  toEquiv :=
    { toFun := fun z => c + R • z
      invFun := fun z => R⁻¹ • (z - c)
      left_inv := by intro z; simp [smul_smul, hR]
      right_inv := by intro z; simp [smul_smul, hR] }
  contMDiff_toFun := (contDiff_const.add (contDiff_id.const_smul R)).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).const_smul R⁻¹).contMDiff

/-- The actual original centered/scaled chart for the compact isotopy API. -/
def centeredStripChart (p : ℂ) (R : ℝ) (hR : R ≠ 0) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
  ((affineDiff p 1 one_ne_zero).toPartialDiffeomorph.trans stripPartialDiffeomorph).trans
    (affineDiff 0 R hR).toPartialDiffeomorph

theorem centeredStripChart_apply (p u : ℂ) (R : ℝ) (hR : R ≠ 0) :
    centeredStripChart p R hR u = R • stripF (p + u) := by
  change 0 + R • stripF (p + (1 : ℝ) • u) = _
  simp

def euclideanStripChart (p : ℂ) (R : ℝ) (hR : R ≠ 0) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ :=
  ((euclideanCoordinates.symm.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph).trans
    (centeredStripChart p R hR)).trans
      euclideanCoordinates.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph

theorem euclideanStripChart_apply (p : ℂ) (R : ℝ) (hR : R ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    euclideanStripChart p R hR u =
      euclideanCoordinates (R • stripF (p + euclideanCoordinates.symm u)) := by
  change euclideanCoordinates (centeredStripChart p R hR (euclideanCoordinates.symm u)) = _
  rw [centeredStripChart_apply]
end Poincare4D.ActualOriginalLensRoundRooms
