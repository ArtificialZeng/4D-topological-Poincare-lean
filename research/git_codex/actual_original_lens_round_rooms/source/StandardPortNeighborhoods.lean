import PortExpansionCharts
import FiniteChartNeighborhoods
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport

theorem standard_port_closed_neighborhoods (n : ℕ) :
    (∀ l : FiniteKinkPorts.Label n,
      Metric.closedBall (FiniteKinkPorts.center l) (1/2 : ℝ) ⊆
        Metric.ball 0 (FiniteKinkPorts.outerRadius n)) ∧
    Pairwise (fun i j : FiniteKinkPorts.Label n =>
      Disjoint (Metric.closedBall (FiniteKinkPorts.center i) (1/2 : ℝ))
        (Metric.closedBall (FiniteKinkPorts.center j) (1/2 : ℝ))) := by
  constructor
  · intro l
    apply round_room_contained (b := 1)
    · have h := FiniteKinkPorts.norm_center_le l
      dsimp [FiniteKinkPorts.outerRadius]
      linarith
    · norm_num
  · intro i j hij
    exact round_rooms_disjoint (FiniteKinkPorts.center_separation i j hij) (by norm_num)

theorem standard_port_open_neighborhoods (n : ℕ) :
    (∀ l : FiniteKinkPorts.Label n,
      Metric.ball (FiniteKinkPorts.center l) (1/2 : ℝ) ⊆
        Metric.ball 0 (FiniteKinkPorts.outerRadius n)) ∧
    Pairwise (fun i j : FiniteKinkPorts.Label n =>
      Disjoint (Metric.ball (FiniteKinkPorts.center i) (1/2 : ℝ))
        (Metric.ball (FiniteKinkPorts.center j) (1/2 : ℝ))) := by
  obtain ⟨hsub,hdis⟩ := standard_port_closed_neighborhoods n
  exact ⟨fun l => Metric.ball_subset_closedBall.trans (hsub l), fun i j hij =>
    (hdis hij).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall⟩
end Poincare4D.ActualOriginalLensRoundRooms
