import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_FullGuardCollar4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The compact inward product guard can be made small enough that
its entire outer rim misses the old model interior support. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

open private exists_annular_box_of_mem_nhdsSet_ST from Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BodyStagesRecovery4D

section Guard
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}
  {G : SmoothModelHeight2Grope4D b} {U : Set M}

theorem swarm_body_local_inlet_model (B : BodyStagesChart_ST G U) :
    ∀ x ∈ attachingCircle, ∀ᶠ y in 𝓝 x,
      y ∈ B.bodyTower.support ↔ y ∈ zeroSlice closedUnitDisk := by
  let kid (o : B.r₁.Outlet) := Tower.attach (B.r₂ o) (fun p => Tower.terminal ((B.r₂ o).outletCircle p))
  let F : Set complexTwoSpace := ⋃ o, (kid o).support
  have hFc : IsClosed F := (isCompact_iUnion fun o => (kid o).compact_support).isClosed
  have hAtt : B.r₁.surface.attachingBoundary.support = attachingCircle := by
    change B.r₁.surface.attachingBoundary.chart '' attachingCircle = _
    rw [B.stage1_attaching_germ.image_attachingCircle_eq,image_id]
  have hAttF : Disjoint F attachingCircle := by
    rw [← hAtt,disjoint_iUnion_left]
    intro o
    exact B.bodyTower_admissible.internal o
  intro x hx
  have hxF : x ∈ Fᶜ := fun h => disjoint_left.mp hAttF h hx
  have hModel : BoundaryModel standardFramedCircle_A8 B.r₁.surface.image closedUnitDisk :=
    B.r₁.surface.boundaryModel.congrNear B.stage1_attaching_germ.symm
  filter_upwards [hFc.isOpen_compl.mem_nhds hxF,hModel x hx] with y hy hm
  have he : B.bodyTower.support = B.r₁.surface.image ∪ F := by
    change (Tower.attach B.r₁ kid).support = _
    rw [Tower.support,B.r₁.support_of_single_sheet (by simp)]
  rw [he]
  change (y ∈ B.r₁.surface.image ∨ y ∈ F) ↔ _
  exact ⟨fun h => hm.mp (h.resolve_right hy),fun h => Or.inl (hm.mpr h)⟩

/-- Shrink an already preserved incoming product guard, keeping its
whole scaled products and excluding any old interior point on the rim. -/
theorem swarm_incoming_guard_shrink_rim (B : BodyStagesChart_ST G U)
    {t R : ℝ} (ht : 3/4 < t) (ht1 : t < 1) (hR : 0 < R)
    (hProd : ∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let z : complexTwoSpace := (oaiEuc2Iso u,R • oaiEuc2Iso v)
      z ∈ swarmIncomingGuard t R ∧
      B.bodyTower.attachingBoundary.chart z = z ∧
      B.Φ z = G.stage1.baseMap (euc2ProdToEuc4 (u,(2*R) • v))) :
    ∃ t' R' : ℝ, 3/4 < t' ∧ t' < 1 ∧ 0 < R' ∧ R' ≤ R ∧
      swarmIncomingGuard t' R' ⊆ swarmIncomingGuard t R ∧
      (∀ z ∈ swarmIncomingGuard t' R', ‖z.1‖ = 1 → z ∉ B.bodyTower.interiorSupport) ∧
      (∀ u v : Euc2, t' ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        let z : complexTwoSpace := (oaiEuc2Iso u,R' • oaiEuc2Iso v)
        z ∈ swarmIncomingGuard t' R' ∧ B.bodyTower.attachingBoundary.chart z = z ∧
        B.Φ z = G.stage1.baseMap (euc2ProdToEuc4 (u,(2*R') • v))) := by
  have hN : {z : complexTwoSpace | z ∈ B.bodyTower.support ↔ z ∈ zeroSlice closedUnitDisk} ∈ 𝓝ˢ attachingCircle := by
    rw [mem_nhdsSet_iff_forall]
    exact swarm_body_local_inlet_model B
  obtain ⟨d,hd,_,hBox⟩ := exists_annular_box_of_mem_nhdsSet_ST hN
  let t' := max t (1-d/2)
  let R' := min R (d/2)
  have ht' : t' < 1 := max_lt ht1 (by linarith)
  have hR' : 0 < R' := lt_min hR (half_pos hd)
  have hRle : R' ≤ R := min_le_left _ _
  have htq : 3/4 < t' := ht.trans_le (le_max_left _ _)
  have hLsub : swarmIncomingGuard t' R' ⊆ swarmIncomingGuard t R := fun z hz =>
    ⟨(le_max_left _ _).trans hz.1,hz.2.1,hz.2.2.trans hRle⟩
  have hAtt : B.bodyTower.attachingBoundary.support = attachingCircle := by
    change B.r₁.surface.attachingBoundary.chart '' attachingCircle = _
    rw [B.stage1_attaching_germ.image_attachingCircle_eq,image_id]
  refine ⟨t',R',htq,ht',hR',hRle,hLsub,?_,?_⟩
  · intro z hz hnorm hInt
    have hm := hBox z
      (by rw [hnorm]; linarith)
      (by rw [hnorm]; linarith)
      (by have h := hz.2.2; dsimp [R'] at h; linarith [min_le_right R (d/2)])
    have hz0 := (hm.mp hInt.1).2
    exact hInt.2 (hAtt.symm ▸ attachingCircle_iff.mpr ⟨hnorm,hz0⟩)
  · intro u v hu hu1 hv
    let v' : Euc2 := (R'/R) • v
    have hv' : ‖v'‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg hR'.le hR.le)]
      exact (mul_le_mul_of_nonneg_left hv (div_nonneg hR'.le hR.le)).trans
        (by simpa using (div_le_one hR).mpr hRle)
    have h := hProd u v' ((le_max_left _ _).trans hu) hu1 hv'
    have heq : R • oaiEuc2Iso v' = R' • oaiEuc2Iso v := by
      unfold v'
      rw [LinearIsometryEquiv.map_smul]
      change R • ((R'/R) • oaiEuc2Iso v) = R' • oaiEuc2Iso v
      rw [smul_smul,show R*(R'/R)=R' by field_simp [hR.ne']]
    have heq' : (2*R) • v' = (2*R') • v := by
      dsimp [v']; rw [smul_smul,show 2*R*(R'/R)=2*R' by field_simp [hR.ne']]
    rw [heq,heq'] at h
    refine ⟨?_,h.2⟩
    exact ⟨by simpa using hu,by simpa using hu1,by rw [norm_smul,Real.norm_of_nonneg hR'.le,LinearIsometryEquiv.norm_map]; nlinarith⟩

end Guard
#print axioms swarm_body_local_inlet_model
#print axioms swarm_incoming_guard_shrink_rim
end Poincare4DModern.Core
