import CrossOpenMain
import FiniteProtectedCurveFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedCurveCapAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- Arbitrary FIXED target curves. All regularity, protected injection, actual
relative replacement and arbitrary compact-open control concern the SAME beta. -/
def fixedCurveCapAvoidanceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (c : κ → ℝ → X) (K : κ → Set ℝ)
    (d : ℂ → X),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ) JFour ∞ (c i)) →
    (∀ i, IsCompact (K i)) → ContMDiff IPlane JFour ∞ d →
    ∀ (S U A B : Set ℂ) (O : Set X),
    IsCompact S → IsOpen U → IsCompact A → A ⊆ S →
    (∀ z ∈ S, Function.Injective (mfderiv IPlane JFour d z)) →
    (∀ z ∈ S, JFour.IsInteriorPoint (d z)) →
    NativeSelfTransverse d S → selfTriples d S = ∅ →
    (∀ x ∈ A, ∀ y ∈ S, d x = d y → x = y) →
    (∀ i, ∀ z ∈ S \ U, ∀ t ∈ K i, d z ≠ c i t) →
    IsCompact B → IsOpen O → Set.MapsTo d B O →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z ∈ S, Function.Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z ∈ S, JFour.IsInteriorPoint (β z)) ∧
      NativeSelfTransverse β S ∧ selfTriples β S = ∅ ∧
      (∀ x ∈ A, ∀ y ∈ S, β x = β y → x = y) ∧
      RelativeReplacement d β U ∧
      (∀ i, Disjoint (β '' S) (c i '' K i)) ∧ Set.MapsTo β B O

end Poincare4D.ActualFixedCurveCapAvoidance
#print axioms Poincare4D.ActualFixedCurveCapAvoidance.fixedCurveCapAvoidanceTarget
