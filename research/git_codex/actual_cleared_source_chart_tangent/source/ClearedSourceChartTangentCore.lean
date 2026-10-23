import ClearedSourceChartTangentTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualClearedSourceChartTangent
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality
open ManifoldRelativeImmersion ActualNativeStartData ActualNativeRoundPositionProducer
open ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The given source germ is transported through the SAME inverse source
chart. Its differential is the original sphere differential composed with
an actual derivative equivalence, preserving the literal ambient image. -/
theorem clearedSourceChartTangentTarget_holds : clearedSourceChartTangentTarget := by
  intro X _ _ _ _ r O T a c cleared z hz hsame
  have hc : ContMDiffAt IPlane sphereComplexModel ∞ c.symm z :=
    c.symm.contMDiffOn_toFun.contMDiffAt (c.open_target.mem_nhds hz)
  have hcomp : (cleared ∘ c.symm) =ᶠ[𝓝 z] (originalSphereMap O T a ∘ c.symm) :=
    hsame.comp_tendsto hc.continuousAt
  have horig := originalSphereMap_smooth O T a
  have hsmooth : ContMDiffAt IPlane JFour ∞ (originalSphereMap O T a ∘ c.symm) z :=
    horig.contMDiffAt.comp z hc
  have hder : mfderiv IPlane JFour (cleared ∘ c.symm) z =
      mfderiv IPlane JFour (originalSphereMap O T a ∘ c.symm) z := by
    ext v
    exact congrArg (fun L => L v) (hcomp.mfderiv_eq (I := IPlane) (I' := JFour))
  have hcinj : Injective (mfderiv IPlane sphereComplexModel c.symm z) :=
    ((c.symm.isLocalDiffeomorphAt IPlane sphereComplexModel ∞ hz).mfderivToContinuousLinearEquiv (by simp)).injective
  have hcsurj : Surjective (mfderiv IPlane sphereComplexModel c.symm z) :=
    ((c.symm.isLocalDiffeomorphAt IPlane sphereComplexModel ∞ hz).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hinj : Injective (mfderiv sphereComplexModel JFour (originalSphereMap O T a)
      (c.symm z)) :=
    injective_mfderiv_complex_model (normalSlice_smooth O T a) (c.symm z)
      (normalSlice_derivative_injective O T a (c.symm z))
  have hr : (mfderiv sphereComplexModel JFour (originalSphereMap O T a) (c.symm z)).range =
      originalSheetTangent O T a (c.symm z) :=
    range_mfderiv_complex_model (normalSlice_smooth O T a) (c.symm z)
  refine ⟨hsmooth.congr_of_eventuallyEq hcomp, ?_, ?_⟩
  · rw [hder, mfderiv_comp z (horig.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    exact hinj.comp hcinj
  · rw [hder, mfderiv_comp z (horig.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)), ← hr]
    apply SetLike.coe_injective
    change Set.range ((mfderiv sphereComplexModel JFour (originalSphereMap O T a) (c.symm z)).comp
      (mfderiv IPlane sphereComplexModel c.symm z)) =
      Set.range (mfderiv sphereComplexModel JFour (originalSphereMap O T a) (c.symm z))
    exact hcsurj.range_comp _

end Poincare4D.ActualClearedSourceChartTangent
