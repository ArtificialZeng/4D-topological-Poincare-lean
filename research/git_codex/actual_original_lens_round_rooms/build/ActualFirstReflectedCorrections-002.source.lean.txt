import LensIsotopySupplier
import ActualReflectedIsotopyInputs
import EuclideanSupportTransport
import OriginalRoomSeparation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport WholeWhitneyCollar ActualWhitneyCircle
  ActualCollarImmersionBridge ActualWholeWhitneyBoundarySection

/-- Actual first endpoints, internally produced by the released smooth isotopy theorem
and composed on disjoint supports. No successful local map is a raw input. -/
theorem actual_first_reflected_corrections (n : ℕ) (p : FiniteKinkPorts.Label n → ℂ)
    (hp : Injective p) (hpint : ∀ l, p l ∈ interior complexLens) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ l, Metric.closedBall (p l) ρ ⊆ interior complexLens) ∧
      Pairwise (fun i j => Disjoint (Metric.closedBall (p i) ρ) (Metric.closedBall (p j) ρ)) ∧
      ∃ G : Supported (Metric.ball 0 (FiniteKinkPorts.outerRadius n)),
        ∀ l u, ‖u‖ ≤ ρ →
          G.f ((FiniteKinkPorts.outerRadius n) • stripF (p l + u)) =
            (FiniteKinkPorts.outerRadius n) • stripF (p l) + star u := by
  classical
  let R := FiniteKinkPorts.outerRadius n
  have hR : 0 < R := FiniteKinkPorts.outerRadius_pos n
  let q := fun l => R • stripF (p l)
  obtain ⟨d,ρ,hd,hρ,hroom,hVU,hdis,hinputs⟩ := actual_reflected_chart_isotopy_inputs n p hp hpint
  have hVUC : ∀ l, Metric.ball (q l) d ⊆ Metric.ball 0 R := by
    intro l x hx
    have he : euclideanCoordinates x ∈ Metric.ball (euclideanCoordinates (q l)) d := by
      simpa only [Metric.mem_ball, euclideanCoordinates.dist_map] using hx
    have h := hVU l he
    simpa only [Metric.mem_ball, dist_zero_right, euclideanCoordinates_norm] using h
  have hdisC : Pairwise (fun i j => Disjoint (Metric.ball (q i) d) (Metric.ball (q j) d)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hei : euclideanCoordinates x ∈ Metric.ball (euclideanCoordinates (q i)) d := by
      simpa only [Metric.mem_ball, euclideanCoordinates.dist_map] using hxi
    have hej : euclideanCoordinates x ∈ Metric.ball (euclideanCoordinates (q j)) d := by
      simpa only [Metric.mem_ball, euclideanCoordinates.dist_map] using hxj
    exact Set.disjoint_left.mp (hdis hij) hei hej
  have hlocal : ∀ l, ∃ F : Supported (Metric.ball (q l) d),
      ∀ u, ‖u‖ ≤ ρ → F.f (R • stripF (p l + u)) = q l + star u := by
    intro l
    obtain ⟨h₀,h₁,hV,hi₀,hi₁,hseg,hori⟩ := hinputs l
    obtain ⟨J,_,_,_,hmove,K,hK,hKV,hout⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius
        (euclideanStripChart (p l) R (ne_of_gt hR)) (euclideanReflectedChart (q l))
        hρ h₀ h₁ hV hi₀ hi₁ hseg hori
    let F := pullbackSupported (J 1) K hK (q l) d hKV
      (fun x hx => (hout 1 x hx).1) (fun x hx => (hout 1 x hx).2)
    exact ⟨F, pullback_reflected_closedBall_action (J 1) (p l) R (ne_of_gt hR) ρ hmove⟩
  choose F hF using hlocal
  obtain ⟨G,hG⟩ := finite_disjoint_supported_corrections F hVUC hdisC
  have hmem : ∀ l u, ‖u‖ ≤ ρ → R • stripF (p l + u) ∈ Metric.ball (q l) d := by
    intro l u hu
    have hv : euclideanCoordinates u ∈ Metric.closedBall (0 : EucPlane) ρ := by
      simpa only [Metric.mem_closedBall,dist_zero_right,euclideanCoordinates_norm] using hu
    have he := (hinputs l).2.2.2.1 ⟨euclideanCoordinates u,hv,rfl⟩
    rw [euclideanStripChart_apply,euclideanCoordinates.symm_apply_apply] at he
    simpa only [Metric.mem_ball,euclideanCoordinates.dist_map] using he
  refine ⟨ρ,hρ,hroom,?_,G,?_⟩
  · exact original_rooms_disjoint_from_chart_images p R ρ d (ne_of_gt hR) hdis
      (fun l => (hinputs l).2.2.2.1)
  · intro l u hu
    rw [hG l (hmem l u hu),hF l u hu]
end Poincare4D.ActualOriginalLensRoundRooms
