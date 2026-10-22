import RetainedSignedLedger
import InsertionFinal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPostInsertionSelfpairSpec
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}



/-- The literal closed source rectangle, not a new collar or a disk equivalence. -/
def insertedRectangle (τ ε : ℝ) : Set ℂ := sourceMap τ ε '' rectangle

/-- Required NEW conclusions only. This is not an input certificate and does not
claim the old normal-only collar is preserved. -/
def postInsertionLedger (room : NativeRoom A E W F N B) (τ ε : ℝ)
    (β : Bool → ℂ → X) : Prop :=
  (∀ p ∈ selfPairs B.beta complexLens,
    p.1 ∉ insertedRectangle τ ε ∧ p.2 ∉ insertedRectangle τ ε) ∧
  ∀ sg : Bool,
    EqOn (β sg) B.beta (complexLens \ insertedRectangle τ ε) ∧
    (∀ q ∈ rectangle, ∀ z ∈ complexLens,
      (β sg (sourceMap τ ε q) = B.beta z ↔
        z = sourceMap τ ε q ∧ patch sg q = straightBaseline q)) ∧
    selfPairs (β sg) complexLens = selfPairs B.beta complexLens ∧
    (∀ p ∈ selfPairs B.beta complexLens,
      β sg =ᶠ[𝓝 p.1] B.beta ∧ β sg =ᶠ[𝓝 p.2] B.beta) ∧
    NativeSelfTransverse (β sg) complexLens ∧
    selfTriples (β sg) complexLens = ∅ ∧
    (selfPairs (β sg) complexLens).Finite ∧
    (∀ z ∈ planeCoordinates ⁻¹' frontier lens, ∀ y ∈ complexLens,
      β sg z = β sg y → z = y) ∧
    (∀ z ∈ complexLens,
      (β sg z ∈ range (normalSlice O T a) ↔
        B.beta z ∈ range (normalSlice O T a) ∨ z = sourceMap τ ε (τ,1/2))) ∧
    B.beta (sourceMap τ ε (τ,1/2)) ∉ range (normalSlice O T a) ∧
    (∀ z ∈ complexLens,
      (β sg z ∈ range (normalSlice Q S b) ↔
        B.beta z ∈ range (normalSlice Q S b)))

/-- Bounded genuine consumer of existing SAME room, isolator and fitting.
None of the NEW global collision, germ, genericity or sheet conclusions is input.
The eventual-equality clauses are essential to transport native derivatives. -/
def sameFittingPostInsertionTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε : ℝ)
    (V : Set ActualBoundaryTwistStrip.Plane),
    1/4 < τ → τ < 3/4 →
    Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)) →
    Disjoint U (range (normalSlice Q S b)) →
    fittingData room U τ ε V → nativeLaws room τ ε V → originalGermLaws room τ ε V →
    ∃ (η : ℝ) (D : Set ActualBoundaryTwistStrip.Plane),
      insertionLaws room τ ε η (negativeCutoff η) V D (replacement room τ ε η D) ∧
      postInsertionLedger room τ ε (replacement room τ ε η D)

/-- Final original retained-family consumer: room and both isolations are internally
produced by the sealed C2 ledger, then the SAME fitting is extended by C4. -/
def retainedSignedPostInsertionTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (mate : ActualIntersection f g ≃ ActualIntersection f g)
    (sign : ActualIntersection f g→ℤ)
    (P : PositiveIndex sign→LiftedSmoothPair JFour f g)
    (Dold : PositiveIndex sign→C(ClosedDisk,X)),
    SignedFamilyGeometry f g mate sign (fun p=>(P p).smooth.pair) Dold →
    ∀ p : PositiveIndex sign,
    A.arcs.leftExtension=(P p).smooth.leftExtension →
    A.arcs.rightExtension=(P p).smooth.rightExtension →
    (∀ u,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    ∃ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane),
      IsOpen U ∧ B.beta ActualOriginalDiskIsolation.p0 ∈ U ∧
      Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      Disjoint U (range (normalSlice Q S b)) ∧
      1/4 < τ ∧ τ < 3/4 ∧ flatTime τ = 1/4 ∧ 0 < deriv flatTime τ ∧
      fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V ∧
      insertionLaws room τ ε η (negativeCutoff η) V D (replacement room τ ε η D) ∧
      postInsertionLedger room τ ε (replacement room τ ε η D)

#print axioms insertedRectangle
#print axioms postInsertionLedger
#print axioms sameFittingPostInsertionTarget
#print axioms retainedSignedPostInsertionTarget
end Poincare4D.ActualPostInsertionSelfpairSpec
