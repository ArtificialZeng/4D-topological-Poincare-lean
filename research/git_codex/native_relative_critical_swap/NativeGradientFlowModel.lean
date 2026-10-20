import ActualNativeGradientDynamics

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem toFiveField_toNativeField
    (V : (x:CappedCylinder (U:Set P))→TangentSpace fiveModel x)
    (x:CappedCylinder (U:Set P)) : toFiveField (toNativeField V) x=V x := by
  have h := mfderiv_comp x
    (((modelChange U).contMDiff x).mdifferentiableAt (by simp))
    (((modelChange U).symm.contMDiff x).mdifferentiableAt (by simp))
  have heq : ((modelChange U) ∘ (modelChange U).symm) =
      (id:CappedCylinder (U:Set P)→CappedCylinder (U:Set P)) := rfl
  rw [heq,mfderiv_id] at h
  exact (DFunLike.congr_fun h (V x)).symm

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- A real native integral curve solves the actual five-coordinate field
too. This is a chain-rule proof through the identity model diffeomorphism,
not a boundaryless reinterpretation of an ODE theorem. -/
theorem integralCurve_five_of_native
    (V : (x:CappedCylinder (U:Set P))→TangentSpace fiveModel x)
    (γ : ℝ→CappedCylinder (U:Set P))
    (hγ : IsMIntegralCurve γ (toNativeField V)) : IsMIntegralCurve γ V := by
  intro t
  have hd := ((modelChange U).contMDiff (γ t)).mdifferentiableAt (by simp)
  have h := hd.hasMFDerivAt.comp t (hγ t)
  have heq : (mfderiv nativeModel fiveModel (modelChange U) (γ t)).comp
      ((1:ℝ→L[ℝ]ℝ).smulRight (toNativeField V (γ t))) =
      (1:ℝ→L[ℝ]ℝ).smulRight (V (γ t)) := by
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self,map_smul]
    change r • toFiveField (toNativeField V) (γ t)=r • V (γ t)
    rw [toFiveField_toNativeField]
  exact h.congr_mfderiv heq

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Global native joint C∞ flow dependence is transported on BOTH the
source and target models, with the literal same point function. -/
theorem jointFlow_smooth_five_of_native
    (Φ : CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P))
    (hΦ : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
      (fun z:ℝ×CappedCylinder (U:Set P)=>Φ z.2 z.1)) :
    ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
      (fun z:ℝ×CappedCylinder (U:Set P)=>Φ z.2 z.1) := by
  have hpre : ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) (𝓘(ℝ,ℝ).prod nativeModel) ∞
      (fun z:ℝ×CappedCylinder (U:Set P)=>(z.1,(modelChange U).symm z.2)) :=
    contMDiff_fst.prodMk ((modelChange U).symm.contMDiff.comp contMDiff_snd)
  exact (modelChange U).contMDiff.comp (hΦ.comp hpre)

end Poincare4D.NativeRelativeCriticalSwap
