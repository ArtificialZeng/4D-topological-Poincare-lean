import ActualReflectedIsotopyInputs
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection

/-- Literal expanded consumer of the actual independent geometric producer.
This does not assert an isotopy endpoint or the still-open full room target. -/
theorem raw_actual_reflected_chart_inputs :
  ∀ (n : ℕ) (p : FiniteKinkPorts.Label n → ℂ),
    Injective p → (∀ l, p l ∈ interior complexLens) →
    let R := FiniteKinkPorts.outerRadius n
    let hR := FiniteKinkPorts.outerRadius_pos n
    let q := fun l => R • stripF (p l)
    ∃ d ρ : ℝ, 0 < d ∧ 0 < ρ ∧
      (∀ l, Metric.closedBall (p l) ρ ⊆ interior complexLens) ∧
      (∀ l, Metric.ball (euclideanCoordinates (q l)) d ⊆ Metric.ball 0 R) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (euclideanCoordinates (q i)) d)
        (Metric.ball (euclideanCoordinates (q j)) d)) ∧
      ∀ l,
        Metric.closedBall 0 ρ ⊆ (euclideanStripChart (p l) R (ne_of_gt hR)).source ∧
        Metric.closedBall 0 ρ ⊆ (euclideanReflectedChart (q l)).source ∧
        IsOpen (Metric.ball (euclideanCoordinates (q l)) d) ∧
        (euclideanStripChart (p l) R (ne_of_gt hR)) '' Metric.closedBall 0 ρ ⊆
          Metric.ball (euclideanCoordinates (q l)) d ∧
        (euclideanReflectedChart (q l)) '' Metric.closedBall 0 ρ ⊆
          Metric.ball (euclideanCoordinates (q l)) d ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          (1-t) • euclideanStripChart (p l) R (ne_of_gt hR) 0 +
            t • euclideanReflectedChart (q l) 0 ∈ Metric.ball (euclideanCoordinates (q l)) d) ∧
        0 < (fderiv ℝ (euclideanStripChart (p l) R (ne_of_gt hR)) 0).det *
          (fderiv ℝ (euclideanReflectedChart (q l)) 0).det := by
  intro n p hp hpint
  exact actual_reflected_chart_isotopy_inputs n p hp hpint
end Poincare4D.ActualOriginalLensRoundRooms
