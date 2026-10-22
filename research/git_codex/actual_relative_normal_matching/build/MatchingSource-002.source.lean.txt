import RelativeMatchingTarget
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



def unchangedSource (τ ε : ℝ) : Set ℂ := {z | z∈complexLens ∧ z∉relativePatchInterior τ ε}

theorem unchangedSource_closed (τ ε : ℝ) (he : 0<ε) : IsClosed (unchangedSource τ ε) := by
  have hset : unchangedSource τ ε=complexLens ∩
      (ActualGlobalBoundaryTwistInsertion.inverseSource τ ε) ⁻¹'
        ActualLensSourceComplementRetraction.outside := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1,(ActualLensSourceComplementRetraction.inverse_outside_iff he ⟨z,hz.1⟩).mpr hz.2⟩
    · intro hz
      exact ⟨hz.1,(ActualLensSourceComplementRetraction.inverse_outside_iff he ⟨z,hz.1⟩).mp hz.2⟩
  rw [hset]
  exact ((compact_coordinate_preimage isCompact_lens).isClosed).inter
    (ActualLensSourceComplementRetraction.isClosed_outside.preimage
      (ActualGlobalBoundaryTwistInsertion.inverseSource_smooth τ ε).continuous)

variable {d0 d1 : ℂ→X} {hd0 : ContMDiff IPlane JFour ∞ d0}
  {hd1 : ContMDiff IPlane JFour ∞ d1} {K : Set ℂ}

def equalityRoom (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) : Set ℂ :=
  (C0.room.omega:Set ℂ) ∩ (C1.room.omega:Set ℂ) ∩ interior {z | d1 z=d0 z}

theorem equalityRoom_open (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) : IsOpen (equalityRoom C0 C1) :=
  (C0.room.omega.isOpen.inter C1.room.omega.isOpen).inter isOpen_interior

theorem equalityRoom_eventually (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) {z : ℂ} (hz : z∈equalityRoom C0 C1) :
    d1 =ᶠ[𝓝 z] d0 := by
  filter_upwards [isOpen_interior.mem_nhds hz.2] with y hy
  exact (show interior {z : ℂ | d1 z=d0 z} ⊆ {z : ℂ | d1 z=d0 z} from interior_subset) hy

theorem equalityRoom_contains (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (A0 : Set ℂ) (hAK : A0⊆K)
    (hgerm : ∀ z∈A0,d1 =ᶠ[𝓝 z] d0) : A0⊆equalityRoom C0 C1 := by
  intro z hz
  exact ⟨⟨C0.room.contains (hAK hz),C1.room.contains (hAK hz)⟩,
    mem_interior_iff_mem_nhds.mpr (hgerm z hz)⟩

end Poincare4D.ActualRelativeNormalMatching
