import RelativeMatchingMain
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGeneralRelativeMatching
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



/-- Actual original exterior matching, independent of the integer local model.
The only geometry inputs are source containment and ambient equality germs.
The actual new section is explicit; producing that prescribed section remains
its own geometric task. No coordinate-matching success is accepted as input. -/
def generalRelativeMatchingTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (sigma : ActualBoundarySection B'.beta complexLens (sameSourceDiskHomeo e))
    (τ ε : ℝ),
    0<ε →
    (∀ q∈ClosedBoundaryTwistPatch.rectangle,
      ActualGlobalBoundaryTwistInsertion.sourceMap τ ε q∈complexLens) →
    (∀ z∈complexLens, z∉relativePatchInterior τ ε → B'.beta =ᶠ[𝓝 z] B.beta) →
    ∃ D' : ActualIntegerFramingData B'.beta B'.smooth complexLens (sameSourceDiskHomeo e) sigma,
      ∀ z:complexLens,z.val∉relativePatchInterior τ ε →
        ∀ v:TangentSpace JFour (B.beta z),
          (D.integer.diskCoordinates ⟨z,Submodule.Quotient.mk v⟩).2=
            (D'.diskCoordinates ⟨z,Submodule.Quotient.mk
              (tangentSpaceCast JFour (B.beta z) (B'.beta z) v)⟩).2
end Poincare4D.ActualGeneralRelativeMatching
#print axioms Poincare4D.ActualGeneralRelativeMatching.generalRelativeMatchingTarget
