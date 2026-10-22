import IntegerFrequencyFinal
import PostInsertionAssembly

/-! Frozen native all-integer insertion target; no proof is asserted by this file.
All fitting witnesses may depend on m. The literal multiPatch, not old Bool patch, is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerGlobalInsertionSpec
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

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


/-- Literal integer-frequency version of the already justified negative-strip paste. -/
def multiCut (η : ℝ) (m : ℤ) (q : ActualBoundaryTwistStrip.Plane) : ActualBoundaryTwistStrip.Four :=
  straightBaseline q + negativeCutoff η q.2 • (multiPatch m q - straightBaseline q)

def multiNative (room : NativeRoom A E W F N B) (τ ε : ℝ) (m : ℤ)
    (q : ActualBoundaryTwistStrip.Plane) : X := room.chart (affine τ ε (multiPatch m q))

def multiReplacement (room : NativeRoom A E W F N B) (τ ε η : ℝ)
    (D : Set ActualBoundaryTwistStrip.Plane) (m : ℤ) (z : ℂ) : X :=
  if inverseSource τ ε z ∈ D then
    room.chart (affine τ ε (multiCut η m (inverseSource τ ε z))) else B.beta z

/-- SAME two-dimensional open plateau, separate from the auxiliary support domain D. -/
def multiPlateau (η : ℝ) (D : Set ActualBoundaryTwistStrip.Plane) : Set ActualBoundaryTwistStrip.Plane :=
  D ∩ {q | -η/2 < q.2}

/-- Physical relative-open strip, including its bottom edge in the source lens. -/
def relativeStrip (τ ε : ℝ) : Set ℂ :=
  sourceMap τ ε '' {q : ActualBoundaryTwistStrip.Plane | 0<q.1 ∧ q.1<1 ∧ 0≤q.2 ∧ q.2<2}

/-- Concrete fitting outputs for the actual integer model, not Bool fitting reused by an invalid cast. -/
def multiFittingLaws (room : NativeRoom A E W F N B) (U : Set X) (τ ε : ℝ)
    (m : ℤ) (V : Set ActualBoundaryTwistStrip.Plane) : Prop :=
  0<ε ∧ IsOpen V ∧ rectangle⊆V ∧
  originalGermLaws room τ ε V ∧
  (∀ q∈V, affine τ ε (straightBaseline q)∈room.chart.source ∧
    affine τ ε (multiPatch m q)∈room.chart.source ∧
    nativeBaseline room τ ε q∈U ∧ multiNative room τ ε m q∈U) ∧
  (∀ q∈rectangle, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta ∧
    oldSource τ ε q∈interior B.K ∧
    oldSource τ ε q∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    oldSource τ ε q∈lens ∧ (0<q.2 → oldSource τ ε q∈interior lens))

/-- Literal global map and actual native open-germ/derivative outputs. -/
def multiInsertionLaws (room : NativeRoom A E W F N B) (U : Set X)
    (τ ε η : ℝ) (m : ℤ) (V D Vg : Set ActualBoundaryTwistStrip.Plane) : Prop :=
  let β := multiReplacement room τ ε η D m
  0<η ∧ IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
  Vg=multiPlateau η D ∧ IsOpen Vg ∧ rectangle⊆Vg ∧ Vg⊆V ∧
  ContDiff ℝ ∞ (sourceMap τ ε) ∧ ContDiff ℝ ∞ (inverseSource τ ε) ∧
  (∀ q, inverseSource τ ε (sourceMap τ ε q)=q) ∧
  (∀ z, sourceMap τ ε (inverseSource τ ε z)=z) ∧
  IsCompact (sourceMap τ ε '' sourceSupport η) ∧
  (∀ q∈D, affine τ ε (multiCut η m q)∈room.chart.source ∧
    room.chart (affine τ ε (multiCut η m q))∈U) ∧
  (∀ q∈D, planeCoordinates (sourceMap τ ε q)∈lens → 0≤q.2) ∧
  ContMDiff IPlane JFour ∞ β ∧
  (∀ z∈complexLens, Injective (mfderiv IPlane JFour β z)) ∧
  (∀ z∈complexLens, JFour.IsInteriorPoint (β z)) ∧
  (∀ z∈planeCoordinates ⁻¹' frontier lens, β z=B.beta z) ∧
  -- Global, not merely within-lens support control.
  (∀ z, z∉sourceMap τ ε '' sourceSupport η → β z=B.beta z) ∧
  -- Genuine ambient germs on ENTIRE unchanged physical complement, including all three gluing sides.
  (∀ z∈complexLens, z∉relativeStrip τ ε → β =ᶠ[𝓝 z] B.beta) ∧
  -- SAME original two corner germs, not just their point values.
  β =ᶠ[𝓝 (planeCoordinates.symm (0,0))] B.beta ∧
  β =ᶠ[𝓝 (planeCoordinates.symm (1,0))] B.beta ∧
  -- Uncut model equality on a TWO-DIMENSIONAL OPEN neighborhood of the whole rectangle.
  EqOn (fun q=>β (sourceMap τ ε q)) (multiNative room τ ε m) Vg ∧
  (∀ q∈Vg, β =ᶠ[𝓝 (sourceMap τ ε q)]
    (fun z=>multiNative room τ ε m (inverseSource τ ε z))) ∧
  (∀ q∈Vg, room.chart.symm (β (sourceMap τ ε q))=affine τ ε (multiPatch m q)) ∧
  -- Native derivative, with actual equality-dependent target-fiber transport.
  (∀ q∈Vg,
    mfderiv IPlane JFour β (sourceMap τ ε q)=
      (tangentSpaceCast JFour (multiNative room τ ε m q) (β (sourceMap τ ε q)) :
        TangentSpace JFour (multiNative room τ ε m q) →L[ℝ]
        TangentSpace JFour (β (sourceMap τ ε q))) ∘L
      ((mfderiv sourceModel JFour room.chart (affine τ ε (multiPatch m q))) ∘L
        ((fderiv ℝ (affine τ ε ∘ multiPatch m) q) ∘L
          fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)))) ∧
  -- Exact first-sheet incidence and finite literal added source; no unit-frequency tau substitution.
  (∀ q∈rectangle, β (sourceMap τ ε q)∈range (normalSlice O T a) ↔
    q.2=0 ∨ q∈addedSource m) ∧
  (sourceMap τ ε '' addedSource m).Finite ∧
  (m=0 → β=B.beta)

/-- FIRST full original producer. Quantifier order explicitly allows fitting to depend on m.
Room and exterior isolation are constructed from original B and the requested open U.
No successful map, fitting, finiteness, isolation, transversality or framing input. -/
def integerGlobalInsertionTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N) (U : Set X),
    IsOpen U → A.arcs.leftExtension (1/2)∈U → ∀ m : ℤ,
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ)
      (V D Vg : Set ActualBoundaryTwistStrip.Plane),
      room.chart ActualNativeTwistRoom.center=B.beta ActualOriginalDiskIsolation.p0 ∧
      collarReadout room ∧ IsOpen Ui ∧ B.beta ActualOriginalDiskIsolation.p0∈Ui ∧ Ui⊆U ∧
      Disjoint Ui (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      multiFittingLaws room Ui τ ε m V ∧
      multiInsertionLaws room Ui τ ε η m V D Vg

/-- Precisely specified NEXT ledger; definition only, not an input or result of CP1.
The second whole-sheet equality needs the original retained-family avoidance producer. -/
def integerPostInsertionLedger (_room : NativeRoom A E W F N B) (τ ε : ℝ) (m : ℤ) (β : ℂ→X) : Prop :=
  (∀ p∈selfPairs B.beta complexLens,
    p.1∉sourceMap τ ε '' rectangle ∧ p.2∉sourceMap τ ε '' rectangle) ∧
  EqOn β B.beta (complexLens \ (sourceMap τ ε '' rectangle)) ∧
  (∀ q∈rectangle, ∀ z∈complexLens,
    (β (sourceMap τ ε q)=B.beta z ↔
      z=sourceMap τ ε q ∧ multiPatch m q=straightBaseline q)) ∧
  selfPairs β complexLens=selfPairs B.beta complexLens ∧
  (∀ p∈selfPairs B.beta complexLens, β =ᶠ[𝓝 p.1] B.beta ∧ β =ᶠ[𝓝 p.2] B.beta) ∧
  NativeSelfTransverse β complexLens ∧
  selfTriples β complexLens=∅ ∧ (selfPairs β complexLens).Finite ∧
  (∀ z∈planeCoordinates ⁻¹' frontier lens, ∀ y∈complexLens, β z=β y → z=y) ∧
  (∀ z∈complexLens, β z∈range (normalSlice O T a) ↔
    B.beta z∈range (normalSlice O T a) ∨ z∈sourceMap τ ε '' addedSource m) ∧
  (∀ z∈sourceMap τ ε '' addedSource m, B.beta z∉range (normalSlice O T a)) ∧
  (∀ z∈complexLens, β z∈range (normalSlice Q S b) ↔ B.beta z∈range (normalSlice Q S b))

end Poincare4D.ActualIntegerGlobalInsertionSpec

#print axioms Poincare4D.ActualIntegerGlobalInsertionSpec.integerGlobalInsertionTarget
#print axioms Poincare4D.ActualIntegerGlobalInsertionSpec.integerPostInsertionLedger
