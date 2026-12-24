import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RouteB4D
import Submission.P4D.Poincare4DModern.Core.OAIV3RegularLatitudeProducer4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Root-relative surgery rooms from the actual frozen V3 patch. The
full normal-framing patch, not just its singleton core hit, is protected.
These statements are geometric constraints on a subsequent perturbation;
they do not assert that a generic perturbation has been constructed. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section DualPatchRoom

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

private lemma swarm_height2_compact_capsCarrier
    (k : OG.κ) : IsCompact (G_W k).toEmbeddedCappedGrope4D.capsCarrier := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G := G_W k
  exact (isCompact_iUnion fun j =>
    (isCompact_iUnion fun l => isCompact_range (G.capAA j l).framing.continuous).union
      (isCompact_iUnion fun l => isCompact_range (G.capAB j l).framing.continuous)).union
    (isCompact_iUnion fun j =>
      (isCompact_iUnion fun l => isCompact_range (G.capBA j l).framing.continuous).union
        (isCompact_iUnion fun l => isCompact_range (G.capBB j l).framing.continuous))

/-- The full product patch lies in the actual root thickening. Conversely,
any dual framed point in the old body comes from this exact patch. -/
theorem swarm_dual_frame_mem_body_iff_patch
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    (p : SphereS2 × ClosedD2) :
    (Q.dual k).framing p ∈ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ↔
      p.1 ∈ range (Q.patch k) := by
  constructor
  · intro hb
    by_contra hp
    exact disjoint_left.mp (Q.dual_outside_patch_clear k) ⟨p,hp,rfl⟩ hb
  · rintro ⟨u,hu⟩
    have he : (Q.dual k).framing p =
        (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • p.2.1,u.1)) := by
      rw [← Q.product_patch k u p.2,hu]
    rw [he]
    exact Or.inl (Or.inl (((G_W k).strictBase_core_and_higher (Q.patchBase_strict k p.2) u).1))

/-- The entire original framed product patch is globally isolated from
any other sheet of the dual framing, not merely locally regular. -/
theorem swarm_dual_frame_patch_unique
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {p q : SphereS2 × ClosedD2} (hp : p.1 ∈ range (Q.patch k))
    (he : (Q.dual k).framing p = (Q.dual k).framing q) : p = q := by
  have hb := (swarm_dual_frame_mem_body_iff_patch Q k p).mpr hp
  have hq := (swarm_dual_frame_mem_body_iff_patch Q k q).mp (he ▸ hb)
  exact Q.dualFraming_injOn_patch k hp hq he

/-- Every double point of the actual full dual framing is outside the
whole old body, and not only outside the stage-one core. -/
theorem swarm_dual_frame_double_off_body
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {p q : SphereS2 × ClosedD2} (hne : p ≠ q)
    (he : (Q.dual k).framing p = (Q.dual k).framing q) :
    (Q.dual k).framing p ∉ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier := by
  intro hb
  exact hne (swarm_dual_frame_patch_unique Q k
    ((swarm_dual_frame_mem_body_iff_patch Q k p).mp hb) he)

/-- The exterior of the actual product patch has an open surgery room
avoiding all old bodies, all old and V2 cap frames, every protected
collar, and the obstacle. In particular it contains *all* double points.
The relative patch stays outside the room. -/
theorem swarm_dual_fullExterior_surgeryRoom
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hlf : LocallyFinite N₀)
    (hOther : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) {U : Set M} (hU : IsOpen U) (hDU : range (Q.dual k).framing ⊆ U) :
    ∃ V : Set M, IsOpen V ∧ V ⊆ U ∩ interior (N₀ k) ∧
      Disjoint V OG.obstacleWExt ∧
      (∀ l, Disjoint V (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint V (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      (∀ l i, Disjoint V (range (E.cap l i).disc.framing)) ∧
      (∀ l, Disjoint V (range (OG.outerCollar l).collarMap)) ∧
      (∀ p : SphereS2 × ClosedD2,
        (Q.dual k).framing p ∈ V ↔ p.1 ∉ range (Q.patch k)) := by
  let B (l : OG.κ) := (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  let C (l : OG.κ) := (G_W l).toEmbeddedCappedGrope4D.capsCarrier
  let Bodies := ⋃ l, B l
  let Caps := ⋃ l, C l
  let Col := range (OG.outerCollar k).collarMap
  have hBclosed : IsClosed Bodies :=
    (hlf.subset (fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW l))).isClosed_iUnion
      (fun l => (G_W l).isCompact_bodyCarrier_v2.isClosed)
  have hCclosed : IsClosed Caps :=
    (hlf.subset (fun l => (G_W l).toEmbeddedCappedGrope4D.capsCarrier_subset_carrier.trans (hGW l))).isClosed_iUnion
      (fun l => (swarm_height2_compact_capsCarrier (G_W := G_W) l).isClosed)
  have hColclosed : IsClosed Col := by
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let : CompactSpace StandardHandle := inferInstance
    let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const
        (continuous_subtype_val.comp continuous_fst).norm :
          IsClosed {q : StandardHandle | (1/4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
    exact (isCompact_range (OG.outerCollar k).isEmbedding.continuous).isClosed
  obtain ⟨R,hRo,hRcontains,hRsub,hRobs,hRcap⟩ :=
    E.exists_dualExteriorOpenRoom_ST (swarm_level4_v2_capFrame_locallyFinite E) k
  let V := (U ∩ R) \ ((Bodies ∪ Caps) ∪ Col)
  have hVsub : V ⊆ U ∩ interior (N₀ k) := fun _ hx => ⟨hx.1.1,hRsub hx.1.2⟩
  refine ⟨V,(hU.inter hRo).sdiff ((hBclosed.union hCclosed).union hColclosed),hVsub,
    disjoint_left.mpr (fun x hx ho => hRobs hx.1.2 ho),?_,?_,?_,?_,?_⟩
  · intro l
    exact disjoint_left.mpr (fun x hx hb => hx.2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨l,hb⟩))))
  · intro l
    exact disjoint_left.mpr (fun x hx hc => hx.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hc⟩))))
  · intro l i
    exact (hRcap l i).mono_left (sdiff_subset.trans inter_subset_right)
  · intro l
    by_cases hkl : k = l
    · subst l
      exact disjoint_left.mpr (fun x hx hc => hx.2 (Or.inr hc))
    · exact (hOther k l hkl).mono_left (hVsub.trans (inter_subset_right.trans interior_subset))
  · intro p
    constructor
    · intro hp hpatch
      exact hp.2 (Or.inl (Or.inl (mem_iUnion.mpr
        ⟨k,(swarm_dual_frame_mem_body_iff_patch Q k p).mpr hpatch⟩)))
    · intro hp
      let x := (Q.dual k).framing p
      have hx : x ∈ range (Q.dual k).framing := mem_range_self p
      refine ⟨⟨hDU hx,hRcontains hx⟩,?_⟩
      rintro ((hb | hc) | hcol)
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hb
        by_cases hkl : k = l
        · subst l
          exact hp ((swarm_dual_frame_mem_body_iff_patch Q k p).mp hl)
        · exact disjoint_left.mp (Q.dual_foreign_body_clear k l hkl) hx hl
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hc
        exact disjoint_left.mp (Q.dual_caps_clear k l) hx hl
      · exact disjoint_left.mp (Q.dual_protected_collar_clear k) hx hcol

#print axioms swarm_dual_frame_mem_body_iff_patch
#print axioms swarm_dual_frame_patch_unique
#print axioms swarm_dual_frame_double_off_body
#print axioms swarm_dual_fullExterior_surgeryRoom

end DualPatchRoom

end Poincare4DModern.Core
