import FiniteSupportedCorrections
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport

/-- One actual finite composition preserves every room equation in both directions
and fixes every parameter of the whole outer circle. Local endpoints are explicit
data for this composition lemma, not an assumed producer for the original target. -/
theorem finite_corrections_rooms_and_outer_circle {ι : Type*} [Fintype ι]
    {V : ι → Set ℂ} (F : ∀ i, Supported (V i)) (R : ℝ)
    (hVU : ∀ i, V i ⊆ Metric.ball 0 R)
    (hdis : Pairwise (fun i j => Disjoint (V i) (V j))) :
    ∃ G : Supported (Metric.ball 0 R),
      (∀ i, EqOn G.f (F i).f (V i)) ∧
      (∀ i, EqOn G.f.symm (F i).f.symm (V i)) ∧
      ∀ x : ℂ, ‖x‖ = R → G.f x = x ∧ G.f.symm x = x := by
  obtain ⟨G,hG⟩ := finite_disjoint_supported_corrections F hVU hdis
  refine ⟨G,hG,?_,?_⟩
  · intro i x hx
    have hx' : (F i).f.symm x ∈ V i := supported_mapsTo_own_room (F i).symm hx
    have he : G.f ((F i).f.symm x) = x := by simpa using hG i hx'
    calc
      G.f.symm x = G.f.symm (G.f ((F i).f.symm x)) := congrArg G.f.symm he.symm
      _ = (F i).f.symm x := G.f.symm_apply_apply _
  · intro x hx
    constructor
    · exact supported_fixes_round_sphere G.f R G.carrier G.inside G.outside hx
    · exact supported_fixes_round_sphere G.f.symm R G.carrier G.inside G.outside_inv hx
end Poincare4D.ActualOriginalLensRoundRooms
