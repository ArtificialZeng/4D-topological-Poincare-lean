import PreparedOriginalCharts
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection

/-- Every geometric premise of the first generic isotopy is produced from the raw
original finite configuration. No isotopy, successful germ, or orientation certificate
is an input; no endpoint isotopy is asserted by this independent theorem. -/
theorem actual_reflected_chart_isotopy_inputs (n : ℕ)
    (p : FiniteKinkPorts.Label n → ℂ) (hp : Injective p)
    (hpint : ∀ l, p l ∈ interior complexLens) :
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
  obtain ⟨d,ρ,hd,hρ,hroom,hVU,hdis,h₀,h₁,hi₀,hi₁⟩ := prepared_original_charts n p hp hpint
  refine ⟨d,ρ,hd,hρ,hroom,hVU,hdis,?_⟩
  intro l
  refine ⟨h₀ l,h₁ l,Metric.isOpen_ball,hi₀ l,hi₁ l,?_,?_⟩
  · intro t ht
    rw [(actual_chart_centers (p l) (FiniteKinkPorts.outerRadius n) (ne_of_gt (FiniteKinkPorts.outerRadius_pos n))).1, (actual_chart_centers (p l) (FiniteKinkPorts.outerRadius n) (ne_of_gt (FiniteKinkPorts.outerRadius_pos n))).2,
      ← add_smul, sub_add_cancel, one_smul]
    exact Metric.mem_ball_self hd
  · exact actual_chart_orientation_product (p l) (FiniteKinkPorts.outerRadius n) (FiniteKinkPorts.outerRadius_pos n)
      ⟨(interior_complex_lens_strict (hpint l)).1, (interior_complex_lens_strict (hpint l)).2.1⟩
end Poincare4D.ActualOriginalLensRoundRooms
