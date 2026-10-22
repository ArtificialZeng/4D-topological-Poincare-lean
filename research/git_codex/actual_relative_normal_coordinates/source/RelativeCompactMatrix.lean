import RelativeCompactApproximation
import RelativeReframe
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeNormalCoordinates
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



/-- Compact-source version: the original comparison need only be continuous
on the actual closed disk; no global continuous extension is an input. -/
theorem smooth_relative_normal_matrix_on_compact
    (K A0 U0 : Set ℂ) (hK : IsCompact K) (hA : IsClosed A0) (hU : IsOpen U0)
    (hAK : A0⊆K) (hAU : A0⊆U0) (f g : ℂ→NormalMatrix)
    (hf : ContinuousOn f K) (hg : ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞ g U0)
    (hfg : EqOn f g A0) (hfinv : ∀ z∈K,Bijective (f z)) :
    ∃ h : ℂ→NormalMatrix,ContMDiff IPlane 𝓘(ℝ,NormalMatrix) ∞ h ∧
      EqOn h g A0 ∧ ∃ W0 : Set ℂ,IsOpen W0 ∧ K⊆W0 ∧
        (∀ z∈W0,Bijective (h z)) ∧
        ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞
          (fun z=>ContinuousLinearMap.inverse (h z)) W0 := by
  have hopen : IsOpen {M : NormalMatrix | IsUnit M} := Units.isOpen
  have himage : f '' K ⊆ {M : NormalMatrix | IsUnit M} := by
    rintro M ⟨z,hz,rfl⟩
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr (hfinv z hz)
  obtain ⟨ε,hε,hnear⟩ := (hK.image_of_continuousOn hf).exists_thickening_subset_open hopen himage
  obtain ⟨h,hsmooth,hmatch,hclose⟩ := smooth_relative_approximation_on_closed
    K A0 U0 hK.isClosed hA hU hAK hAU f g hf hg hfg ε hε
  let W0 : Set ℂ := {z | IsUnit (h z)}
  have hW : IsOpen W0 := hopen.preimage hsmooth.continuous
  have hKW : K⊆W0 := by
    intro z hz
    apply hnear
    exact Metric.mem_thickening_iff.mpr ⟨f z,⟨z,hz,rfl⟩,hclose z hz⟩
  refine ⟨h,hsmooth,hmatch,W0,hW,hKW,
    fun z hz=>ContinuousLinearMap.isUnit_iff_bijective.mp hz,?_⟩
  intro z hz
  let L := matrixEquiv (h z) (ContinuousLinearMap.isUnit_iff_bijective.mp hz)
  have he : (L : NormalMatrix)=h z := rfl
  have hinv : ContMDiffAt 𝓘(ℝ,NormalMatrix) 𝓘(ℝ,NormalMatrix) ∞
      ContinuousLinearMap.inverse (L : NormalMatrix) := (contDiffAt_map_inverse L).contMDiffAt
  exact (hinv.comp_of_eq hsmooth.contMDiffAt he).contMDiffWithinAt

end Poincare4D.ActualRelativeNormalCoordinates
