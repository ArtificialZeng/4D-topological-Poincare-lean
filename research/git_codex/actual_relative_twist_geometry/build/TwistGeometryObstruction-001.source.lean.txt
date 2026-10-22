import CutoffObstruction
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeTwistGeometry
open ActualRelativeNormalCoordinates
open ActualInsertedPrescribedInteger
open ActualPrescribedFramingConsumerSpec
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



/-- The mandatory full-V new_patch field contradicts the literal negative-cutoff
replacement and its required support/domain inclusion. -/
theorem no_literal_relative_geometry
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    {τ ε η : ℝ} {χ : ℝ→ℝ} {U : Set X}
    {V D : Set ActualBoundaryTwistStrip.Plane} (Bnew : Bool→InsertedDisk (X:=X))
    (hf : fittingData room U τ ε V) (h0 : 1/4<τ) (h1 : τ<3/4)
    (ht : flatTime τ=1/4)
    (hbeta : ∀ sg,(Bnew sg).beta=
      ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg)
    (hil : ActualGlobalBoundaryTwistInsertion.insertionLaws room τ ε η χ V D
      (fun sg=>(Bnew sg).beta)) :
    ¬Nonempty (RelativeTwistGeometry B (Bnew false) theta room τ ε false U V) := by
  rcases hil with ⟨hη,_,_,_,_,_,_,_,_,_,_,_,hKD,hDV,_⟩
  rintro ⟨G⟩
  apply not_replacement_full_V_patch room hf h0 h1 ht hη hKD hDV
  simpa only [hbeta false] using G.new_patch

/-- Refutation of the unchanged requested target for its original actual inputs.
It does not refute the geometric twist on the lens: the conflicting equality
is the spec's uncut-patch assertion at a negative point outside the lens. -/
theorem requested_target_impossible
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) (hcompat : EndpointCompatibility E) :
    ¬actualRelativeTwistGeometryTarget (B:=B) := by
  intro H
  obtain ⟨theta,room,τ,ε,η,χ,V,D,Bnew,hlit,h0,h1,ht,hp,hf,hn,hg,hbeta,hil,hG⟩ :=
    H e he hcompat Set.univ isOpen_univ (Set.mem_univ _)
  exact no_literal_relative_geometry theta room Bnew hf h0 h1 ht hbeta hil (hG false)
end Poincare4D.ActualRelativeTwistGeometry
