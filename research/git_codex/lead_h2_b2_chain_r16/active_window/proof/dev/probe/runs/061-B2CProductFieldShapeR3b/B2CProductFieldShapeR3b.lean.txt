import B2CProductCubicBackgroundR3b
import B2CProductDynamicsDataR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace B2CProductBornStateR3b
variable (B : B2CProductBornStateR3b)

theorem read_cubicField {y : E5} (hy : y ∈ B.box) :
    B.readV y (B.cubicFiveField (B.e5 y)) = B.cubicVector y := by
  let e := B.e5.toOpenPartialHomeomorph
  have he : e.MDifferentiable 𝓘(ℝ,E5) fiveModel :=
    ⟨B.e5.contMDiffOn.mdifferentiableOn (by simp),
      B.e5.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  have hm := he.symm_comp_deriv (B.box_source5 hy)
  have hinv := e.left_inv (B.box_source5 hy)
  have hz : B.cubicFiveField (B.e5 y) =
      mfderiv 𝓘(ℝ,E5) fiveModel B.e5 y (B.cubicVector y) := by
    change mfderiv 𝓘(ℝ,E5) fiveModel B.e5 (e.symm (e y))
      (B.cubicVector (e.symm (e y))) = _
    rw [hinv]
  rw [hz]
  exact DFunLike.congr_fun hm (B.cubicVector y)

theorem background_velocity {y : E5} (hy : y ∈ B.box)
    (V : (x : ProductNativeR3b) → TangentSpace nativeModel x)
    (hc : ¬ IsCriticalPointAt nativeModel B.T.val.f (B.e y))
    (he : V (B.e y) = (-b2cNativeRateR3b B.T.val.f B.cubicNativeField (B.e y))⁻¹ •
      B.cubicNativeField (B.e y)) :
    B2CBirthVelocityR3b B.r y (B.readV y (toFiveField V (B.e5 y))) := by
  let c := (-b2cNativeRateR3b B.T.val.f B.cubicNativeField (B.e y))⁻¹
  have hc' : 0 < c := inv_pos.mpr (neg_pos.mpr (B.cubicField_neg hy hc))
  have hchange : toFiveField V (B.e5 y) = c • B.cubicFiveField (B.e5 y) := by
    unfold toFiveField
    change mfderiv nativeModel fiveModel (modelChange productCapR2) (B.e y) (V (B.e y)) = _
    rw [he,map_smul]
    have hBack := toFiveField_toNativeField B.cubicFiveField (B.e y)
    exact congrArg (fun u : TangentSpace fiveModel (B.e y) => c • u) hBack
  rw [hchange,map_smul,B.read_cubicField hy]
  unfold cubicVector
  rw [birthNegativeGradient_eq_vectorR3b]
  exact (birthVector_velocityR3b B.r y).smul hc'

/-- The normal model, read in the literal birth coordinates, has the same
axial sign and the same transverse expanding and contracting axes. -/
theorem aligned_model_velocity {upper : Bool} (N : B2CAlignedBirthChartR3b B upper)
    {y : E5} (hy : y ∈ B.box) (hBump : N.d.pushFun N.d.bumpY (B.e y) ≠ 0) :
    B2CBirthVelocityR3b B.r y
      (B.readV y (N.d.push N.d.modelY (B.e5 y))) := by
  obtain ⟨z,hz,hze⟩ := N.d.mem_of_pushFun_bumpY_ne_zero hBump
  have hz' : morseNorm 5 z < 3 * N.d.R / 4 := hz
  have hzBall : z ∈ ball 0 N.d.R' := by
    rw [mem_ball,dist_zero_right]
    have := b2c_norm_le_morseNorm z
    linarith [N.d.R_pos,N.d.hRR']
  have hzJ := N.d.hball hzBall
  rw [N.read] at hzJ hze
  let j := N.n.symm.trans B.e5
  have hjy : j z = B.e y := hze
  have hzs : z ∈ N.n.target := hzJ.1
  have hnz : N.n.symm z ∈ N.n.source := N.n.map_target hzs
  have hen : B.e (N.n.symm z) = B.e y := hjy
  have hy' : N.n.symm z = y :=
    B.e.toOpenPartialHomeomorph.injOn (B.box_source (B.openBox_sub (N.source_in hnz).1))
      (B.box_source hy) hen
  have hyn : y ∈ N.n.source := hy' ▸ hnz
  have hn : N.n y = z := by rw [← hy']; exact N.n.toOpenPartialHomeomorph.right_inv hzs
  have hax := N.axial_in y hyn
  have hΦ := N.d.pullback_push_modelY hz'.le
  have hfsub : (N.d.χ.symm : ProductNativeR3b → E5) = N.n ∘ B.e5.symm := by
    rw [N.read]
    rfl
  have hd : MDifferentiableAt fiveModel 𝓘(ℝ,E5) B.e5.symm (B.e5 y) :=
    B.e5.symm.mdifferentiableAt (by simp) (B.e5.map_source (B.box_source5 hy))
  have hi : B.e5.symm (B.e5 y) = y := B.e5.toOpenPartialHomeomorph.left_inv (B.box_source5 hy)
  have hnD : MDifferentiableAt 𝓘(ℝ,E5) 𝓘(ℝ,E5) N.n (B.e5.symm (B.e5 y)) := by
    rw [hi]
    exact N.n.mdifferentiableAt (by simp) hyn
  have hchain := mfderiv_comp (I := fiveModel) (I' := 𝓘(ℝ,E5)) (I'' := 𝓘(ℝ,E5))
    (B.e5 y) hnD hd
  rw [hi] at hchain
  have hNder : mfderiv 𝓘(ℝ,E5) 𝓘(ℝ,E5) N.n y =
      (birthNormalDifferentialR3b B.r upper y (birthAxialSlope_posR3b B.r_pos hax).ne').toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv,N.coord]
    exact (birthNormalCoord_derivR3b (birthFactor_posR3b B.r_pos hax)
      (birthAxialSlope_posR3b B.r_pos hax).ne').fderiv
  rw [hNder] at hchain
  have hzEq : N.d.χ z = B.e5 y := by rw [N.read]; exact hjy
  rw [hzEq,hfsub,hchain,N.index] at hΦ
  have hzRead : z = birthNormalCoordR3b B.r upper y := by rw [← hn,N.coord]
  rw [hzRead] at hΦ
  exact birthNormal_model_velocityR3b B.r_pos N.d.hr₀ hax hΦ

end B2CProductBornStateR3b
end Poincare4D.B2S
