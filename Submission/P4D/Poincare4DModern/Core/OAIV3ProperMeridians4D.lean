import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIRootMeridianPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual V3 meridians can be made proper relative to the whole grope
body, with safe open room chosen from the locally finite carrier
families, and without any new hypothesis at the handoff. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold

private lemma height2_compact_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    IsCompact G.toEmbeddedCappedGrope4D.capsCarrier := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (isCompact_iUnion fun j =>
    (isCompact_iUnion fun l => isCompact_range (G.capAA j l).framing.continuous).union
      (isCompact_iUnion fun l => isCompact_range (G.capAB j l).framing.continuous)).union
    (isCompact_iUnion fun j =>
      (isCompact_iUnion fun l => isCompact_range (G.capBA j l).framing.continuous).union
        (isCompact_iUnion fun l => isCompact_range (G.capBB j l).framing.continuous))

/-- Proper exterior fillings of all parallel normal meridians of the
actual V3 root patch. The open interior of the disk is disjoint from
the *entire* grope body. Full range avoids every foreign body, every
old cap and the old protected collar. The choices need not vary
continuously in v, and are not asserted to be immersed or mutually disjoint. -/
theorem P1BGeometricHandoffV3.exists_properParallelMeridians
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hlf : LocallyFinite N₀)
    (k : OG.κ) (v : ClosedD2) :
    ∃ D : C(ClosedD2,M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1,z.1))) ∧
      range D ⊆ interior (N₀ k) ∧
      Disjoint (range D) OG.obstacleWExt ∧
      Disjoint (D '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
        (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ∧
      (∀ l, k ≠ l → Disjoint (range D) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range D) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      Disjoint (range D) (range (OG.outerCollar k).collarMap) := by
  classical
  obtain ⟨H,hHb,hHs,hHo,hHroot,hHA,hHB,hHF,hHC,hHcol⟩ :=
    Q.exists_parallelMeridianExteriorFills k
  let S := (G_W k).stage1
  let B (l : OG.κ) := (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  let C (l : OG.κ) := (G_W l).toEmbeddedCappedGrope4D.capsCarrier
  let F := ⋃ l : {l : OG.κ // l ≠ k}, B l.1
  let Caps := ⋃ l, C l
  let Higher := (⋃ j, ((G_W k).stage2A j).toThickened.thickening) ∪
    (⋃ j, ((G_W k).stage2B j).toThickened.thickening)
  let Col := range (OG.outerCollar k).collarMap
  have hFclosed : IsClosed F := by
    have hlB : LocallyFinite B := hlf.subset
      (fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW l))
    exact (hlB.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
      (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  have hCclosed : IsClosed Caps := by
    have hlC : LocallyFinite C := hlf.subset
      (fun l => (G_W l).toEmbeddedCappedGrope4D.capsCarrier_subset_carrier.trans (hGW l))
    exact hlC.isClosed_iUnion fun l => (height2_compact_capsCarrier (G_W l)).isClosed
  have hHigherclosed : IsClosed Higher :=
    ((isCompact_iUnion fun j => ((G_W k).stage2A j).toThickened.isCompact_thickening).union
      (isCompact_iUnion fun j => ((G_W k).stage2B j).toThickened.isCompact_thickening)).isClosed
  have hColclosed : IsClosed Col := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const
        (continuous_subtype_val.comp continuous_fst).norm :
          IsClosed {q : StandardHandle | (1/4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
    exact (isCompact_range (OG.outerCollar k).isEmbedding.continuous).isClosed
  let V := (interior (N₀ k) ∩ OG.obstacleWExtᶜ) \ (F ∪ Caps ∪ Higher ∪ Col)
  have hVo : IsOpen V :=
    (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff
      (((hFclosed.union hCclosed).union hHigherclosed).union hColclosed)
  have hVs : range H ⊆ V := by
    intro x hx
    refine ⟨⟨hHs hx,fun h => Set.disjoint_left.mp hHo hx h⟩,?_⟩
    rintro (((h|h)|h)|h)
    · obtain ⟨l,hl⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (hHF l.1 l.2.symm) hx hl
    · obtain ⟨l,hl⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (hHC l) hx hl
    · rcases h with h|h
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact Set.disjoint_left.mp (hHA j) hx hj
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact Set.disjoint_left.mp (hHB j) hx hj
    · exact Set.disjoint_left.mp hHcol hx h
  let f : C(ClosedD2,M) :=
    ⟨fun u => H (u,v),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hfV : range f ⊆ V := by
    rintro _ ⟨u,rfl⟩
    exact hVs ⟨(u,v),rfl⟩
  have hrootSub : S.toThickened.thickening ⊆ B k := subset_union_left.trans subset_union_left
  have hmeet : range f ∩ S.toThickened.thickening ⊆ range (f ∘ boundaryS1ToD2) :=
    fun x hx => hHroot v ⟨hx.1,hrootSub hx.2⟩
  let p := Q.hitBase k + Q.patchRadius k • v.1
  have hv : ‖Q.patchRadius k • v.1‖ ≤ Q.patchRadius k := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Q.patchRadius_pos k)]
    exact mul_le_of_le_one_right (Q.patchRadius_pos k).le (norm_le_one_of_closedD2 v)
  have hp : ‖p‖ < 1 := by
    dsimp [p]
    linarith [norm_add_le (Q.hitBase k) (Q.patchRadius k • v.1),Q.hit_room k]
  have hpj (j : Fin S.toThickened.genus) :
      punctureRadius S.toThickened.genus < ‖p-punctureCenter S.toThickened.genus j‖ := by
    have hnorm := norm_sub_le
      (p-punctureCenter S.toThickened.genus j) (Q.patchRadius k • v.1)
    rw [show p-punctureCenter S.toThickened.genus j-Q.patchRadius k • v.1 =
      Q.hitBase k-punctureCenter S.toThickened.genus j by dsimp [p]; abel] at hnorm
    linarith [Q.hit_avoids_punctures k j]
  obtain ⟨D,hDb,hDV,hDroot⟩ :=
    S.exists_rootMeridianProperFill p hp hpj hVo f hfV (fun z => hHb z v) hmeet
  refine ⟨D,fun z => (hDb z).trans (hHb z v),
    fun x hx => (hDV hx).1.1,?_,?_,?_,?_,?_⟩
  · exact Set.disjoint_left.mpr fun x hx ho => (hDV hx).1.2 ho
  · rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ hb
    rcases hb with (h|h)|h
    · exact Set.disjoint_left.mp hDroot ⟨u,hu,rfl⟩ h
    · exact (hDV ⟨u,rfl⟩).2 (Or.inl (Or.inr (Or.inl h)))
    · exact (hDV ⟨u,rfl⟩).2 (Or.inl (Or.inr (Or.inr h)))
  · intro l hl
    exact Set.disjoint_left.mpr fun x hx hb =>
      (hDV hx).2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l,hl.symm⟩,hb⟩))))
  · intro l
    exact Set.disjoint_left.mpr fun x hx hc =>
      (hDV hx).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hc⟩))))
  · exact Set.disjoint_left.mpr fun x hx hc => (hDV hx).2 (Or.inr hc)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_properParallelMeridians
