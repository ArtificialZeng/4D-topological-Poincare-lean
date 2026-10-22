import RetainedSignedLedger
import InsertionFinal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSheetCrossingTransversalitySpec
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




/-- Literal normal coordinates of the actual SAME fitted signed model. The two
signs use identical normal coordinates 2,3; coordinate 1 reflection is tangential. -/
def actualSheetReading (sg : Bool) : ActualBoundaryTwistStrip.Plane → ActualBoundaryTwistStrip.Plane :=
  normalProjection ∘ patch sg

/-- Already supplied mathematically: the same actual derivative and bijectivity
for both signs. A consumer below reuses the sealed proofs, never launches a model. -/
def existingModelCrossingTarget : Prop :=
  ∀ (sg : Bool) (τ : ℝ), flatTime τ=1/4 → 0<deriv flatTime τ →
    (∀ a b : ℝ, fderiv ℝ (actualSheetReading sg) (τ,1/2) (a,b)=
      (-Real.pi*deriv flatTime τ*a,Real.pi*deriv flatTime τ*a/2+b/2)) ∧
    Bijective (fderiv ℝ (actualSheetReading sg) (τ,1/2))

/-- The genuinely new native conclusion. Its second tangent plane is that of
THE ORIGINAL whole first sphere, at the actual point selected by the fitting.
The equality merely permits native target-fibre transport; it is OUTPUT. -/
def NativeOriginalSheetCrossing (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (β : Bool → ℂ → X) : Prop :=
  ∀ sg : Bool,
    let z := sourceMap τ ε (τ,1/2)
    let p := room.sphere.chart (1/2,extraTransverse sg ε)
    ∃ h : normalSlice O T a p = β sg z,
      IsCompl (mfderiv IPlane JFour (β sg) z).range
        (((ActualImmersionSelfPairs.tangentTransport h).toContinuousLinearMap.comp
          (mfderiv ActualNativeTwistRoom.sphereModel JFour (normalSlice O T a) p)).range)

/-- Exact local producer for every SAME actual C4 replacement. No desired
transversality, successful chart derivative or tangent-plane identification is input. -/
def nativeSheetCrossingTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ)
    (V D : Set ActualBoundaryTwistStrip.Plane),
    1/4<τ → τ<3/4 → flatTime τ=1/4 → 0<deriv flatTime τ →
    fittingData room U τ ε V → nativeLaws room τ ε V →
    0<η → IsOpen D → rectangle⊆D →
    NativeOriginalSheetCrossing room τ ε (replacement room τ ε η D)

/-- Real original-data consumer. A NativeRoom and successful replacement are
not raw inputs. The proposed local theorem must discharge original sheet crossing. -/
def originalNativeSheetCrossingTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (U : Set X), IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (τ ε η : ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane),
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V ∧
      insertionLaws room τ ε η (negativeCutoff η) V D (replacement room τ ε η D) ∧
      NativeOriginalSheetCrossing room τ ε (replacement room τ ε η D)

#print axioms existingModelCrossingTarget
#print axioms NativeOriginalSheetCrossing
#print axioms nativeSheetCrossingTarget
#print axioms originalNativeSheetCrossingTarget
end Poincare4D.ActualSheetCrossingTransversalitySpec
