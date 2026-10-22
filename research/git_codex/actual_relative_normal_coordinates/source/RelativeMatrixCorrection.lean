import RelativeSmoothApproximation
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Thickening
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



abbrev NormalMatrix := ℂ→L[ℝ]ℂ

/-- A genuine smooth relative GL(2,R) correction, with smooth inverse on
an OPEN neighborhood of the entire compact source. Every old germ matrix
value on the closed relative set is preserved exactly. -/
theorem smooth_relative_normal_matrix
    (K A U : Set ℂ) (hK : IsCompact K) (hA : IsClosed A) (hU : IsOpen U)
    (hAU : A⊆U) (f g : ℂ→NormalMatrix) (hf : Continuous f)
    (hg : ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞ g U)
    (hfg : EqOn f g A) (hfinv : ∀ z∈K,Bijective (f z)) :
    ∃ h : ℂ→NormalMatrix,ContMDiff IPlane 𝓘(ℝ,NormalMatrix) ∞ h ∧
      EqOn h g A ∧ ∃ W : Set ℂ,IsOpen W ∧ K⊆W ∧
        (∀ z∈W,Bijective (h z)) ∧
        ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞
          (fun z=>ContinuousLinearMap.inverse (h z)) W := by
  have hopen : IsOpen {M : NormalMatrix | IsUnit M} := Units.isOpen
  have himage : f '' K ⊆ {M : NormalMatrix | IsUnit M} := by
    rintro M ⟨z,hz,rfl⟩
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr (hfinv z hz)
  obtain ⟨ε,hε,hnear⟩ := (hK.image hf).exists_thickening_subset_open hopen himage
  obtain ⟨h,hsmooth,hmatch,hclose⟩ := smooth_relative_approximation A U hA hU hAU f g hf hg hfg ε hε
  let W : Set ℂ := {z | IsUnit (h z)}
  have hW : IsOpen W := hopen.preimage hsmooth.continuous
  have hKW : K⊆W := by
    intro z hz
    apply hnear
    exact Metric.mem_thickening_iff.mpr ⟨f z,⟨z,hz,rfl⟩,hclose z⟩
  refine ⟨h,hsmooth,hmatch,W,hW,hKW,
    fun z hz=>ContinuousLinearMap.isUnit_iff_bijective.mp hz,?_⟩
  intro z hz
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hz
  let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (h z)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have he : (L : NormalMatrix)=h z := rfl
  have hinv : ContMDiffAt 𝓘(ℝ,NormalMatrix) 𝓘(ℝ,NormalMatrix) ∞
      ContinuousLinearMap.inverse (L : NormalMatrix) := (contDiffAt_map_inverse L).contMDiffAt
  exact (hinv.comp_of_eq hsmooth.contMDiffAt he).contMDiffWithinAt

end Poincare4D.ActualRelativeNormalCoordinates
