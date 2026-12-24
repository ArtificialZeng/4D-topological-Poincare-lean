import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIControlledInessential4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18ControlledGropeContraction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local finiteness of the actual controlled grope neighborhoods and
simultaneous upper contraction avoiding every other root/upper body.
Cap-cap separation remains a separate geometric step. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

/-- Local finiteness of N₀ follows from proper control and the attaching
seam anchor in the already locally finite Whitney family. -/
theorem gropeNeighborhoods_locallyFinite
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (N₀ : OG.κ → Set M)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (G_W : ∀ k, SmoothModelHeight2Grope4D (OG.b_W k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) :
    LocallyFinite N₀ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r OG.whitney_lf ?_
  intro R
  obtain ⟨B,_,hB⟩ := exists_bound_controlRadius_on_Iic (gropeHeightRaisingRadius δ_out) R
  refine ⟨R+B,fun k x hx hrx => ?_⟩
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1,⟨0,mem_closedBall_self zero_le_one⟩),basePointS1.2⟩
  let y₀ := (OG.b_W k).map p₀
  have hyW : y₀ ∈ range (OG.whitney k).framing := ⟨p₀.1,(OG.whitney k).agrees_boundary p₀⟩
  have hyN : y₀ ∈ N₀ k := hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bdry_subset_carrier ⟨p₀,rfl⟩)
  have hdist := hN₀_small k x hx y₀ hyN
  have hsub : |(r x).1 - (r y₀).1| < gropeHeightRaisingRadius δ_out (r x) := by
    simpa [Subtype.dist_eq,Real.dist_eq] using hdist
  exact ⟨y₀,hyW,by linarith [(abs_lt.mp hsub).1,hB (r x) hrx]⟩

lemma SmoothModelHeight2Grope4D.isCompact_bodyCarrier_v2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    IsCompact G.toEmbeddedCappedGrope4D.bodyCarrier := by
  exact (G.stage1.toThickened.isCompact_thickening.union
    (isCompact_iUnion fun j => (G.stage2A j).toThickened.isCompact_thickening)).union
    (isCompact_iUnion fun j => (G.stage2B j).toThickened.isCompact_thickening)

lemma SmoothModelHeight2Grope4D.carrier_subset_body_union_caps_v2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    G.toEmbeddedCappedGrope4D.carrier ⊆
      G.toEmbeddedCappedGrope4D.bodyCarrier ∪ G.toEmbeddedCappedGrope4D.capsCarrier := by
  intro x hx
  rcases hx with (h|h)|h
  · exact Or.inl (Or.inl (Or.inl h))
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    rcases hj with (h|h)|h
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,h⟩)))
    · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j,Or.inl h⟩))
    · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j,Or.inr h⟩))
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    rcases hj with (h|h)|h
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j,Or.inl h⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j,Or.inr h⟩))

/-- The portion of the cap-separation construction involving cross-body
avoidance needs no extra hypothesis: shrink N₀ by the closed union of all
other bodies, then contract. No cap-cap disjointness is claimed. -/
theorem exists_controlled_upperCaps_avoiding_otherBodies
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (G_W : ∀ k, SmoothModelHeight2Grope4D (OG.b_W k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) :
    ∃ (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
        SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
      (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
        SmoothCap4D ((G_W k).stage1.toThickened.basisB j)),
      (∀ k j, range (CA k j).disc.framing ⊆ N₀ k) ∧
      (∀ k j, range (CB k j).disc.framing ⊆ N₀ k) ∧
      (∀ k j, Disjoint ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).stage1.toThickened.thickening) ∧
      (∀ k j, Disjoint ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).stage1.toThickened.thickening) ∧
      (∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
      (∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
      (∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) := by
  let B (k : OG.κ) := (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
  have hB_lf : LocallyFinite B := (gropeNeighborhoods_locallyFinite OG N₀ hN₀_small G_W hGW_sub).subset
    (fun k => (G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub k))
  let F (k : OG.κ) := ⋃ l : {l : OG.κ // l ≠ k}, B l.1
  have hF_closed (k : OG.κ) : IsClosed (F k) :=
    (hB_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
      (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  have hG_F (k : OG.κ) : Disjoint (G_W k).toEmbeddedCappedGrope4D.carrier (F k) := by
    refine Disjoint.mono_left (G_W k).carrier_subset_body_union_caps_v2 ?_
    apply Disjoint.union_left
    · exact disjoint_iUnion_right.mpr fun l => hBody_pw l.2.symm
    · exact disjoint_iUnion_right.mpr fun l => hCapBody_cross k l.1 l.2.symm
  let N (k : OG.κ) := N₀ k ∩ (F k)ᶜ
  have hNsub (k : OG.κ) : N k ⊆ N₀ k := inter_subset_left
  have hGN (k : OG.κ) : (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N k :=
    fun x hx => ⟨hGW_sub k hx,fun h => Set.disjoint_left.mp (hG_F k) hx h⟩
  have hG_int (k : OG.κ) : (G_W k).toEmbeddedCappedGrope4D.carrier \
      range (OG.b_W k).map ⊆ interior (N k) := by
    apply subset_trans _ (interior_maximal (inter_subset_inter interior_subset Subset.rfl)
      (isOpen_interior.inter (hF_closed k).isOpen_compl))
    intro x hx
    exact ⟨hGW_int k hx, fun h => Set.disjoint_left.mp (hG_F k) hx.1 h⟩
  have hE k := (G_W k).contract_upperStages_controlled (hGN k) (hG_int k)
    ((hN₀_disj k).mono_left (hNsub k))
  choose CA CB hCA hCB hCAd hCBd hCAi hCBi using hE
  refine ⟨CA,CB,fun k j => (hCA k j).trans (hNsub k),
    fun k j => (hCB k j).trans (hNsub k), hCAd,hCBd,
    fun k j => (hCAi k j).trans (interior_mono (hNsub k)),
    fun k j => (hCBi k j).trans (interior_mono (hNsub k)),?_,?_⟩
  · intro k l hkl j
    rw [Set.disjoint_left]
    intro x hx hy
    exact (hCA k j hx).2 (mem_iUnion.mpr ⟨⟨l,hkl.symm⟩,hy⟩)
  · intro k l hkl j
    rw [Set.disjoint_left]
    intro x hx hy
    exact (hCB k j hx).2 (mem_iUnion.mpr ⟨⟨l,hkl.symm⟩,hy⟩)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.gropeNeighborhoods_locallyFinite
#print axioms Poincare4DModern.Core.exists_controlled_upperCaps_avoiding_otherBodies
