import MatchingExtension
import MatchingDiskReading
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



/-- EXACT original primary. All comparison/germ/extension data are produced
internally on the ENTIRE unchanged complement before the sealed smooth upgrade. -/
theorem actualRelativeMatchingTarget_holds : actualRelativeMatchingTarget
    (X:=X) (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) (A:=A) (E:=E)
    (W:=W) (F:=F) (N:=N) := by
  intro B B' theta room τ ε sg U V G e he D
  letI : ContractibleSpace ClosedDisk :=
    (convex_closedBall (0:ℂ) (1:ℝ)).contractibleSpace ⟨0,by simp⟩
  letI : ContractibleSpace complexLens := (sameSourceDiskHomeo e).contractibleSpace
  obtain ⟨C1⟩ := actualSmoothNormalCoordinatesTarget_holds X B'.beta B'.smooth complexLens
    (compact_coordinate_preimage isCompact_lens) B'.rank B'.interior_target
  let C0 := D.integer.coordinates
  let A0 := unchangedSource τ ε
  let U0 := equalityRoom C0 C1
  let g := comparisonMatrix C0 C1
  have hAK : A0⊆complexLens := fun _ hz=>hz.1
  have hAU : A0⊆U0 := equalityRoom_contains C0 C1 A0 hAK
    (fun z hz=>G.outside_germ z hz.1 hz.2)
  have hgs : ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞ g U0 := comparisonMatrix_smooth C0 C1
  have hgi : ∀ z∈U0,Bijective (g z) := comparisonMatrix_bijective C0 C1
  obtain ⟨f,hf,hfg,hfi⟩ := actual_comparison_extension room τ ε U V G.fitting U0 g hgs hAU hgi
  obtain ⟨J,hJ⟩ := smooth_relative_inserted_integer_correction_on_disk B B' theta room τ ε sg U V G e he
    C1 A0 U0 (unchangedSource_closed τ ε G.fitting.1) (equalityRoom_open C0 C1) hAU f g hf hgs hAK hfg hfi
  refine ⟨J,?_⟩
  intro z hz v
  rw [hJ z ⟨z.property,hz⟩]
  exact comparisonMatrix_disk_identity D.integer C1 z (hAU ⟨z.property,hz⟩) v

end Poincare4D.ActualRelativeNormalMatching
