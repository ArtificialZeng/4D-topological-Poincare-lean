import ZeroCornerSignConsumer
import OneCornerLowerContinuity
import SameRichConsumers
import NormalBundleConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeWhitneyBoundarySection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
abbrev Frontier := ↥(frontier lens)
def complexLens : Set ℂ := planeCoordinates ⁻¹' lens
def frontierBase (p : Frontier) : complexLens :=
  ⟨planeCoordinates.symm p.val,by
    change planeCoordinates (planeCoordinates.symm p.val) ∈ lens
    rw [planeCoordinates.apply_symm_apply]
    exact (congrArg (fun U : Set WholeWhitneyCollar.Plane => p.val ∈ U)
      CollarFillingInsertion.isClosed_lens.closure_eq).mp p.property.1⟩
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- A literal positive physical time room at both original corners. -/
def endpointRoom (E : OpenTwoMatchedEdges O T Q S a b A γL γR) : ℝ :=
  min (1/4 : ℝ) (E.edges.F.width/16)

/-- The explicit actual ZERO-corner coefficient, with its positive denominator. -/
def zeroRatio (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℝ :=
  actualLowerDeterminant O T Q S a b A E t /
    normalDet
      (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t)
      (normalQuarterTurn
        (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t))

/-- GENUINELY OPEN geometric pairing input. Two explicitly computed ACTUAL
coefficient signs agree at the specified physical midpoint times. The second
coefficient uses the REVERSED source at one. This is not a section-existence,
frame, extension, homotopy or integer-vanishing premise. -/
def EndpointCompatibility (E : OpenTwoMatchedEdges O T Q S a b A γL γR) : Prop :=
  0 < zeroRatio E (endpointRoom E/2) *
    oneCornerDeterminantRatio E (1-endpointRoom E/2)

def lowerFrontier (t : unitInterval) : Frontier :=
  ⟨(lensDiam t).val,(CollarFillingInsertion.lens_frontier_iff _).mpr (Or.inl rfl)⟩
def upperFrontier (t : unitInterval) : Frontier :=
  ⟨(lensUpper t).val,(CollarFillingInsertion.lens_frontier_iff _).mpr (Or.inr rfl)⟩

/-- Actual continuous native lift and actual quotient section on the ENTIRE
literal source frontier of the SAME final beta. In particular the quotient
topology is the canonical native quotient topology, never declared E4
continuity. Middle prescriptions are actual native quotient equalities. -/
structure WholeBoundarySection
    {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk W.collar F N) where
  sign : ℝ
  sign_unit : sign = 1 ∨ sign = -1
  lift : ∀ p : Frontier, TangentSpace JFour (B.beta (frontierBase p))
  native_continuous : Continuous (fun p : Frontier =>
    (⟨B.beta (frontierBase p),lift p⟩ : TangentBundle JFour X))
  quotient_continuous : Continuous (fun p : Frontier =>
    (⟨frontierBase p,Submodule.Quotient.mk (lift p)⟩ : NormalTotal B.beta complexLens))
  nonzero : ∀ p : Frontier,
    (Submodule.Quotient.mk (lift p) : DiskNormalQuotient B.beta (frontierBase p)) ≠ 0
  lower_middle : ∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
    (Submodule.Quotient.mk (lift (lowerFrontier t)) : DiskNormalQuotient B.beta
      (frontierBase (lowerFrontier t))) =
    Submodule.Quotient.mk (sign • (tangentSpaceCast JFour
      (normalSlice O T a (γL t)) (B.beta (frontierBase (lowerFrontier t)))
      (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t)))
  upper_middle : ∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
    (Submodule.Quotient.mk (lift (upperFrontier t)) : DiskNormalQuotient B.beta
      (frontierBase (upperFrontier t))) =
    Submodule.Quotient.mk (tangentSpaceCast JFour
      (normalSlice Q S b (γR t)) (B.beta (frontierBase (upperFrontier t)))
      (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))))

/-- Frozen exact conditional local target. Chosen E/W/beta and the ACTUAL
endpoint sign compatibility are visible. No successful boundary section or
zero framing obstruction is supplied. Original A-only compatibility remains
an unclosed geometric pairing obligation. -/
def actualWholeBoundarySectionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E)
    (F : C(Lens,X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk W.collar F N),
    EndpointCompatibility E → Nonempty (WholeBoundarySection B)
end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actualWholeBoundarySectionTarget
