import ActualTransportedReflectedGerms
import ActualPortExpansionEndpoints
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport WholeWhitneyCollar ActualWhitneyCircle
  ActualCollarImmersionBridge ActualWholeWhitneyBoundarySection CollarFillingInsertion

/-- Actual original closed rooms with the SAME selected-e entire frontier law. All local
corrections, finite transport and port expansions are constructed internally. -/
theorem actual_original_lens_rooms_with_frontier (n : ℕ)
    (p : FiniteKinkPorts.Label n → ℂ) (hp : Injective p)
    (hpint : ∀ l, p l ∈ interior complexLens) (A : ℝ) (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ a < min A GlobalSelfPlumbing.portRadius ∧
    ∃ hroom : ∀ l, Metric.closedBall (p l) a ⊆ interior complexLens,
    ∃ h : complexLens ≃ₜ ↥(Metric.closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n)),
      Pairwise (fun l k => Disjoint (Metric.closedBall (p l) a) (Metric.closedBall (p k) a)) ∧
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val) ∧
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val) ∧
      (∀ (l : FiniteKinkPorts.Label n) (u : ℂ) (hu : ‖u‖ ≤ a),
        (h ⟨p l + u, interior_subset (hroom l (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu))⟩).val =
          FiniteKinkPorts.center l + (GlobalSelfPlumbing.portRadius / a) • star u) ∧
      ∀ (E : Lens ≃ₜ ClosedDisk), BoundaryComparison E →
        ∀ z : complexLens, z.val ∈ frontier complexLens →
          (h z).val = (FiniteKinkPorts.outerRadius n) • (sameSourceDiskHomeo E z).val := by
  obtain ⟨a,ha,haA,hroom,hdis,F,hF⟩ := actual_transported_original_reflections n p hp hpint A hA
  obtain ⟨G,hG⟩ := actual_port_expansion_endpoints n a ha (haA.trans_le (min_le_right _ _))
  let T := F.trans G
  obtain ⟨h,hl,hu,hi,hfront⟩ := actual_scaled_original_comparison n
  let H := h.trans (supportedRoundRestriction T.f (FiniteKinkPorts.outerRadius n)
    T.carrier T.inside T.outside T.outside_inv)
  have hfix : ∀ w : Circle, T.f ((FiniteKinkPorts.outerRadius n) • w.val) =
      (FiniteKinkPorts.outerRadius n) • w.val := by
    intro w
    apply supported_fixes_round_sphere T.f _ T.carrier T.inside T.outside
    rw [norm_smul,Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos n).le,w.norm_coe,mul_one]
  refine ⟨a,ha,haA,hroom,H,hdis,?_,?_,?_,?_⟩
  · intro t
    change T.f (h (sourceLensHomeo.symm (lensDiam t))).val = _
    rw [hl,hfix]
  · intro t
    change T.f (h (sourceLensHomeo.symm (lensUpper t))).val = _
    rw [hu,hfix]
  · intro l u hub
    have hint : p l + u ∈ interior complexLens := hroom l (by
      simpa [Metric.mem_closedBall,dist_eq_norm] using hub)
    change G.f (F.f (h ⟨p l + u,interior_subset hint⟩).val) = _
    rw [hi _ hint,hF l u hub]
    exact hG l (star u) (by simpa only [norm_star] using hub)
  · intro E hE z hz
    change T.f (h z).val = _
    rw [hfront E hE z hz]
    apply supported_fixes_round_sphere T.f _ T.carrier T.inside T.outside
    rw [norm_smul,Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos n).le]
    have hzf : (sourceLensHomeo z).val ∈ frontier lens := by
      change z.val ∈ planeCoordinates.toHomeomorph ⁻¹' frontier lens
      rw [planeCoordinates.toHomeomorph.preimage_frontier]
      exact hz
    rw [show ‖(sameSourceDiskHomeo E z).val‖ = 1 from comparison_frontier_norm E hE _ hzf,mul_one]

theorem originalLensRoundRoomsTarget_holds : originalLensRoundRoomsTarget := by
  intro n p hp hpint A hA
  obtain ⟨a,ha,haA,hroom,h,hdis,hl,hu,hlocal,_⟩ :=
    actual_original_lens_rooms_with_frontier n p hp hpint A hA
  exact ⟨a,ha,haA,hroom,h,hdis,hl,hu,hlocal⟩
end Poincare4D.ActualOriginalLensRoundRooms
