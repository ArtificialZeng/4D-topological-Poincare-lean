import MatchingQuotient
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeNormalMatching
open ActualRelativeNormalCoordinates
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



variable {d0 d1 : ℂ→X} {hd0 : ContMDiff IPlane JFour ∞ d0}
  {hd1 : ContMDiff IPlane JFour ∞ d1} {K : Set ℂ}

/-- The transported NEW native vector is actually smooth in the OLD
native bundle, locally where the two base maps agree on a neighborhood. -/
theorem transported_frame_smoothAt (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (i : Fin 2) (z : ℂ)
    (hz : z∈equalityRoom C0 C1) :
    ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨d0 y,tangentSpaceCast JFour (d1 y) (d0 y) (C1.frame i y)⟩ :
        TangentBundle JFour X)) z := by
  have he : (fun y=>(⟨d0 y,tangentSpaceCast JFour (d1 y) (d0 y) (C1.frame i y)⟩ :
      TangentBundle JFour X)) =ᶠ[𝓝 z]
      (fun y=>(⟨d1 y,C1.frame i y⟩ : TangentBundle JFour X)) := by
    filter_upwards [equalityRoom_eventually C0 C1 hz] with y hy
    apply Bundle.TotalSpace.ext hy.symm
    exact HEq.rfl
  exact ((C1.frame_smooth i).contMDiffAt
    (C1.room.omega.isOpen.mem_nhds hz.1.2)).congr_of_eventuallyEq he

theorem comparisonColumn_smoothAt (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (i : Fin 2) (z : ℂ)
    (hz : z∈equalityRoom C0 C1) :
    ContMDiffAt IPlane IPlane ∞ (comparisonColumn C0 C1 i) z := by
  let w : ∀ y,TangentSpace JFour (d0 y) :=
    fun y=>tangentSpaceCast JFour (d1 y) (d0 y) (C1.frame i y)
  have hw := transported_frame_smoothAt C0 C1 i z hz
  letI : ChartedSpace ℂ (C0.room.omega:Set ℂ) := openRoomChartedSpace C0.room.omega
  letI := normalFiberBundle hd0 (C0.room.omega:Set ℂ) C0.charts
  letI := normalVectorBundle hd0 (C0.room.omega:Set ℂ) C0.charts
  letI := quotient_contMDiffVectorBundle hd0 C0.room.omega C0.charts
  have hq := quotientSection_contMDiffAt hd0 C0.room.omega C0.charts w
    (z:=⟨z,hz.1.1⟩) hw
  have hh : ContMDiffAt IPlane IPlane ∞
      (fun y : (C0.room.omega:Set ℂ)=>basisCoordinate (C0.basis y)
        (Submodule.Quotient.mk (w y))) ⟨z,hz.1.1⟩ :=
    (C0.smooth.1.contMDiffAt.comp_of_eq hq rfl).snd
  have hh' : ContMDiffAt IPlane IPlane ∞
      (fun y : (C0.room.omega:Set ℂ)=>comparisonColumn C0 C1 i y) ⟨z,hz.1.1⟩ := by
    apply hh.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y=>by simp [comparisonColumn,y.property,w])
  exact (contMDiffAt_subtype_iff (U:=C0.room.omega)).mp hh'

theorem comparisonMatrix_smooth (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) :
    ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞ (comparisonMatrix C0 C1) (equalityRoom C0 C1) := by
  intro z hz
  have h0 := comparisonColumn_smoothAt C0 C1 0 z hz
  have h1 := comparisonColumn_smoothAt C0 C1 1 z hz
  exact (((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).contMDiff.contMDiffAt.comp_of_eq h0 rfl).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contMDiff.contMDiffAt.comp_of_eq h1 rfl)).contMDiffWithinAt

end Poincare4D.ActualRelativeNormalMatching
