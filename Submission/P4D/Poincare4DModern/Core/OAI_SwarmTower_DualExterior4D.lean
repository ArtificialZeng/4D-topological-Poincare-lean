import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Interface4D
import Submission.P4D.Poincare4DModern.Core.OAISpherePatchExterior4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Retain the support of the parallel-meridian witness in the actual
dual framing. This support information is needed on Route (b) before
any chart into the Euclidean tower model is chosen. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section DualExterior

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
  {Q : P1BGeometricHandoffV3 OG N₀ G_W} {N_sep : OG.κ → Set M}

/-- The witness used in `exists_parallelMeridianExteriorFills`, with the
additional range inclusion retained and the interior meridian fibers
certified disjoint from every separated first-layer cap frame. No chart
extension across the dual sphere is needed. -/
theorem P1BGeometricHandoffV3.exists_parallelMeridianExteriorFills_retained_ST
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (E : V3BalancedCoreCaps_v2 Q N_sep)
    (k : OG.κ) :
    ∃ H : C(ClosedD2 × ClosedD2, M),
      (∀ (z : BoundaryS1) (v : ClosedD2),
        H (boundaryS1ToD2 z,v) =
          (G_W k).stage1.baseMap
            (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1,z.1))) ∧
      range H ⊆ range (Q.dual k).framing ∧
      range H ⊆ interior (N₀ k) ∧
      range H ⊆ N_sep k ∧
      Disjoint (range H) OG.obstacleWExt ∧
      (∀ v : ClosedD2,
        range (fun u : ClosedD2 => H (u,v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
          range (fun z : BoundaryS1 => H (boundaryS1ToD2 z,v))) ∧
      (∀ j, Disjoint (range H) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range H) ((G_W k).stage2B j).toThickened.thickening) ∧
      (∀ l, k ≠ l → Disjoint (range H) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range H) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      (∀ l (i : Height2CapIndex (G_W l)), Disjoint (range H) (range (E.cap l i).disc.framing)) ∧
      Disjoint (range H) (range (OG.outerCollar k).collarMap) := by
  obtain ⟨F,hF,havoid⟩ := exists_spherePatchExteriorFill (Q.patch k) (Q.patch_embedding k)
  let H : C(ClosedD2 × ClosedD2,M) :=
    (Q.dual k).framing.comp ⟨fun p => (F p.1,p.2),
      (F.continuous.comp continuous_fst).prodMk continuous_snd⟩
  have hs : range H ⊆ range (Q.dual k).framing := by
    rintro _ ⟨p,rfl⟩
    exact ⟨(F p.1,p.2),rfl⟩
  have hn := hs.trans (Q.dual_sub k)
  refine ⟨H,?_,hs,hn,hn.trans (interior_subset.trans (E.N_sep_sup k)),
    (Q.dual k).disjoint_K.mono_left hs,?_,
    fun j => (Q.dual_higherA_clear k j).mono_left hs,
    fun j => (Q.dual_higherB_clear k j).mono_left hs,
    fun l h => (Q.dual_foreign_body_clear k l h).mono_left hs,
    fun l => (Q.dual_caps_clear k l).mono_left hs,
    fun l i => (E.cap_dual l i k).symm.mono_left hs,
    (Q.dual_protected_collar_clear k).mono_left hs⟩
  · intro z v
    change (Q.dual k).framing (F (boundaryS1ToD2 z),v) = _
    rw [hF z,Q.product_patch]
    rfl
  · intro v
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    have hp : F x ∈ range (Q.patch k) := by
      by_contra hn'
      exact (Set.disjoint_left.mp (Q.dual_outside_patch_clear k)) ⟨(F x,v),hn',rfl⟩ hx
    obtain ⟨u,hu⟩ := hp
    have hnot : ¬ (u : Euc2) ∈ OpenD2 := by
      intro hm
      exact (Set.disjoint_left.mp havoid) ⟨x,rfl⟩ ⟨u,hm,hu⟩
    have hn1 : ‖(u : Euc2)‖ = 1 :=
      le_antisymm (norm_le_one_of_closedD2 u)
        (le_of_not_gt (fun h => hnot (mem_ball_zero_iff.mpr h)))
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hn1⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    refine ⟨z,?_⟩
    change (Q.dual k).framing (F (boundaryS1ToD2 z),v) = (Q.dual k).framing (F x,v)
    rw [hF z,hz,hu]

/-- The full dual framing has an open neighborhood avoiding *all* separated
first-layer cap frames, not merely finitely many of them. The neighborhood can
be chosen inside the original controlled neighborhood and outside the extended
obstacle. This is the open room needed for a relative smoothing step. -/
theorem V3BalancedCoreCaps_v2.exists_dualExteriorOpenRoom_ST
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hFrameLF : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
      range (E.cap j.1 j.2).disc.framing)) (k : OG.κ) :
    ∃ U : Set M, IsOpen U ∧ range (Q.dual k).framing ⊆ U ∧
      U ⊆ interior (N₀ k) ∧ U ⊆ OG.obstacleWExtᶜ ∧
      (∀ l (i : Height2CapIndex (G_W l)),
        Disjoint U (range (E.cap l i).disc.framing)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F := ⋃ j : Σ k, Height2CapIndex (G_W k), range (E.cap j.1 j.2).disc.framing
  have hF : IsClosed F :=
    hFrameLF.isClosed_iUnion fun j => (isCompact_range (E.cap j.1 j.2).disc.framing.continuous).isClosed
  let U := (interior (N₀ k) ∩ OG.obstacleWExtᶜ) \ F
  refine ⟨U, (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff hF,
    ?_, fun _ hx => hx.1.1, fun _ hx => hx.1.2, ?_⟩
  · intro x hx
    refine ⟨⟨Q.dual_sub k hx, fun h => disjoint_left.mp (Q.dual k).disjoint_K hx h⟩, ?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (E.cap_dual j.1 j.2 k) hj hx
  · intro l i
    exact disjoint_left.mpr fun x hx hy => hx.2 (mem_iUnion.mpr ⟨⟨l,i⟩,hy⟩)

end DualExterior

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_parallelMeridianExteriorFills_retained_ST

#print axioms Poincare4DModern.Core.V3BalancedCoreCaps_v2.exists_dualExteriorOpenRoom_ST
