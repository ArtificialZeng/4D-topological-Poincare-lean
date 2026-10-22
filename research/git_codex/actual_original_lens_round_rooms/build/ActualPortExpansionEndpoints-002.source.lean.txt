import LensIsotopySupplier
import StandardPortNeighborhoods
import EuclideanSupportTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport

theorem actual_port_expansion_endpoints (n : ℕ) (a : ℝ) (ha : 0 < a)
    (haA : a < GlobalSelfPlumbing.portRadius) :
    ∃ G : Supported (Metric.ball 0 (FiniteKinkPorts.outerRadius n)),
      ∀ (l : FiniteKinkPorts.Label n) (u : ℂ), ‖u‖ ≤ a → G.f (FiniteKinkPorts.center l + u) =
        FiniteKinkPorts.center l + (GlobalSelfPlumbing.portRadius / a) • u := by
  classical
  let s := GlobalSelfPlumbing.portRadius / a
  have hs : 0 < s := div_pos (by norm_num [GlobalSelfPlumbing.portRadius]) ha
  have hlocal : ∀ l : FiniteKinkPorts.Label n,
      ∃ F : Supported (Metric.ball (FiniteKinkPorts.center l) (1/2 : ℝ)),
        ∀ u, ‖u‖ ≤ a → F.f (FiniteKinkPorts.center l + u) = FiniteKinkPorts.center l + s • u := by
    intro l
    obtain ⟨h₀,h₁,hi₀,hi₁,hseg,hori⟩ := port_expansion_chart_inputs (FiniteKinkPorts.center l) a ha haA
    obtain ⟨J,_,_,_,hmove,K,hK,hKV,hout⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius
        (euclideanAffineChart (FiniteKinkPorts.center l) 1 one_ne_zero)
        (euclideanAffineChart (FiniteKinkPorts.center l) s (ne_of_gt hs))
        ha h₀ h₁ Metric.isOpen_ball hi₀ hi₁ hseg hori
    let F := pullbackSupported (J 1) K hK (FiniteKinkPorts.center l) (1/2) hKV
      (fun x hx => (hout 1 x hx).1) (fun x hx => (hout 1 x hx).2)
    refine ⟨F,?_⟩
    intro u hu
    have hv : euclideanCoordinates u ∈ Metric.closedBall (0 : EucPlane) a := by
      simpa only [Metric.mem_closedBall,dist_zero_right,euclideanCoordinates_norm] using hu
    have he := hmove (euclideanCoordinates u) hv
    rw [euclideanAffineChart_apply,euclideanAffineChart_apply,one_smul] at he
    change euclideanCoordinates.symm (J 1 (euclideanCoordinates (FiniteKinkPorts.center l + u))) = _
    rw [map_add,he,← map_smul,← map_add,euclideanCoordinates.symm_apply_apply]
  choose F hF using hlocal
  obtain ⟨hVU,hdis⟩ := standard_port_open_neighborhoods n
  obtain ⟨G,hG⟩ := finite_disjoint_supported_corrections F hVU hdis
  refine ⟨G,?_⟩
  intro l u hu
  have hm : FiniteKinkPorts.center l + u ∈ Metric.ball (FiniteKinkPorts.center l) (1/2 : ℝ) := by
    rw [Metric.mem_ball,dist_self_add_left]
    norm_num [GlobalSelfPlumbing.portRadius] at haA
    linarith
  rw [hG l hm,hF l u hu]
end Poincare4D.ActualOriginalLensRoundRooms
