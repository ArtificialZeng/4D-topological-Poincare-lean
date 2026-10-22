import RelativeCorrectionMain
import RelativeCompactMatrix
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



/-- Actual SMOOTH-upgrade leaf for the original inserted sigma. A comparison continuous ONLY on the actual disk and
invertible there with a coherent smooth open germ is smoothed relatively;
ALL new SmoothNormalCoordinateData and ActualIntegerFramingData fields are
constructed. This is NOT the still-open producer of that comparison from G/D. -/
theorem smooth_relative_inserted_integer_correction_on_disk
    (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (C : SmoothNormalCoordinateData B'.beta B'.smooth complexLens)
    (A0 U0 : Set ℂ) (hA0 : IsClosed A0) (hU0 : IsOpen U0) (hAU : A0⊆U0)
    (f g : ℂ→NormalMatrix) (hf : ContinuousOn f complexLens)
    (hg : ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞ g U0)
    (hAK : A0⊆complexLens) (hfg : EqOn f g A0) (hfinv : ∀ z∈complexLens,Bijective (f z)) :
    ∃ J : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he),
      ∀ (z : complexLens),z.val∈A0 → ∀ q : DiskNormalQuotient B'.beta z,
        (J.diskCoordinates ⟨z,q⟩).2=g z ((diskTrivialization C ⟨z,q⟩).2) := by
  obtain ⟨M,_hMsmooth,hmatch,W0,hW0,hKW,hM,hInv⟩ :=
    smooth_relative_normal_matrix_on_compact complexLens A0 U0
      (compact_coordinate_preimage isCompact_lens) hA0 hU0 hAK hAU f g hf hg hfg hfinv
  obtain ⟨C',_hframe,hcoord⟩ := reframe_smooth_normal_coordinates C M W0 hW0 hKW hM hInv
  obtain ⟨J,_hJC,hJCcoord⟩ := integer_data_with_coordinates B'.beta B'.smooth complexLens
    (sameSourceDiskHomeo e) (insertedSigma G e he) C'
  refine ⟨J,?_⟩
  intro z hz q
  rw [hJCcoord,hcoord,hmatch hz]

end Poincare4D.ActualRelativeNormalCoordinates
