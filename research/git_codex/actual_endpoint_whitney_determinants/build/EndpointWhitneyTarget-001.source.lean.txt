import OneCornerLowerContinuity
import ZeroCornerSignConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointWhitneyDeterminants
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient
open ActualZeroCornerLowerDeterminant ActualZeroCornerSignConstancy
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- Literal FORWARD arc reading at the actual original point. -/
def forwardNormalReading (_E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) : E2 :=
  mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
    (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1)

/-- Actual normalized-tube determinant, defined at every physical time,
including the literal intersections 0 and 1; no prescribed sign input. -/
def endpointDelta (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℝ :=
  normalDet (forwardNormalReading E t) (canonicalSecondNormalReading E t)

def endpointRoom (E : OpenTwoMatchedEdges O T Q S a b A γL γR) : ℝ :=
  min (1:ℝ) (E.edges.F.width/8)

/-- One single sign acts on the SAME canonical class at BOTH original
corners. Positive coefficients are actual quotient equations, not inputs. -/
def SingleSignPositiveCorners (W : OpenWholeCollar O T Q S a b E) : Prop :=
  ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
    (∀ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hs : t < E.edges.F.width/8),
      ∃ c : ℝ, 0<c ∧ σ • canonicalLowerClass W t ht = c • zeroCornerLowerClass W t ht hs) ∧
    (∀ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hs : 1-t < E.edges.F.width/8),
      ∃ c : ℝ, 0<c ∧ σ • canonicalLowerClass W t ht = c • oneCornerLowerClass W t ht hs)

/-- Frozen original endpoint bridge. The determinant product condition is
VISIBLE in an equivalence, and is never inferred from mere transversality. -/
def endpointWhitneyDeterminantsTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E),
    0 < endpointRoom E ∧ endpointDelta E 0 ≠ 0 ∧ endpointDelta E 1 ≠ 0 ∧
    ContinuousOn (endpointDelta E) (Ico 0 (endpointRoom E)) ∧
    ContinuousOn (endpointDelta E) (Ioc (1-endpointRoom E) 1) ∧
    (∀ t ∈ Ico 0 (endpointRoom E), 0 < endpointDelta E t * endpointDelta E 0) ∧
    (∀ t ∈ Ioc (1-endpointRoom E) 1, 0 < endpointDelta E t * endpointDelta E 1) ∧
    (SingleSignPositiveCorners W ↔ endpointDelta E 0 * endpointDelta E 1 < 0)

end Poincare4D.ActualEndpointWhitneyDeterminants
#print axioms Poincare4D.ActualEndpointWhitneyDeterminants.endpointWhitneyDeterminantsTarget
