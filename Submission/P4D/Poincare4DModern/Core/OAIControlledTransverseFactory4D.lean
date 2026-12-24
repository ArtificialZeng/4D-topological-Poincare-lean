import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18Height2TransverseCopies4D
import Submission.P4D.Poincare4DModern.Core.OAIV3ControlledCapPerturbation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Existence of the controlled transverse-copy factory on every selected
height-two grope simultaneously, with a closed foreign-body exclusion
chosen before applying the actual punctured-grope construction. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- All finite parallel-copy choices for an actual height-two body.
This is a proved auxiliary property, not a new residual. -/
def HeightTwoTransverseCopyProperty
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}
    {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b 2) (N : Set M) : Prop :=
    ∀ (j : Fin G.stage.toThickened.genus) (m : ℕ),
    ∃ (α ρ : ℝ) (hα0 : 0 < α) (hα : α ≤ gropeShiftBound 1)
      (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4),
      let hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 1)).trans (by norm_num)
      let b_link := linkAnnMeridBdry G.stage j hα0 hα16 hρ0 hρ
      let D₀ := linkAnnMeridCap G.stage j hα0 hα16 hρ0 hρ
      ∃ T₀ : SmoothModelGrope4D b_link 1,
        (SmoothModelGrope4D.bodyCarrier (h := 1) T₀) ⊆ N ∧
        (SmoothModelGrope4D.capsCarrier (h := 1) T₀) ⊆ (SmoothModelGrope4D.capsCarrier (h := 1) (G.childA j)) ∧
        (SmoothModelGrope4D.openCapsCarrier (h := 1) T₀) ⊆ (SmoothModelGrope4D.openCapsCarrier (h := 1) (G.childA j)) ∧
        range D₀.1.disc.framing ⊆ G.stage.torusMap j '' modelPuncturedTorus4D ∧
        ∃ (β : Fin m → ℝ) (s : ℝ) (hβ : ∀ i, |β i| ≤ gropeShiftBound 1)
          (hs0 : 0 < s) (hs32 : s ≤ 1 / 32)
          (T : ∀ i, SmoothModelGrope4D (b_link.subDisc
            (((hβ i).trans (gropeShiftBound_le_200 1)).trans (by norm_num)) hs0 hs32) 1)
          (D : ∀ i, SmoothCap4D (b_link.subDisc
            (((hβ i).trans (gropeShiftBound_le_200 1)).trans (by norm_num)) hs0 hs32)),
          (∀ i, (SmoothModelGrope4D.bodyCarrier (h := 1) (T i)) ⊆ (SmoothModelGrope4D.bodyCarrier (h := 1) T₀)) ∧
          (∀ i, (SmoothModelGrope4D.capsCarrier (h := 1) (T i)) ⊆ (SmoothModelGrope4D.capsCarrier (h := 1) T₀)) ∧
          (∀ i, (SmoothModelGrope4D.openCapsCarrier (h := 1) (T i)) ⊆ (SmoothModelGrope4D.openCapsCarrier (h := 1) T₀)) ∧
          (∀ i, range (D i).disc.framing ⊆ range D₀.1.disc.framing) ∧
          Pairwise (fun i i' => Disjoint (SmoothModelGrope4D.bodyCarrier (h := 1) (T i)) (SmoothModelGrope4D.bodyCarrier (h := 1) (T i'))) ∧
          Pairwise (fun i i' => Disjoint (range (D i).disc.framing) (range (D i').disc.framing)) ∧
          (∀ i, (SmoothModelGrope4D.carrier (h := 1) (T i)) ⊆ N) ∧
          (∀ i, range (D i).disc.framing ⊆ N)

/-- The controlled copy factory is not an assumption: the geometric
construction gives it on the actual smooth model. -/
theorem heightTwoTransverseCopyProperty_of_model
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}
    {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b 2) {N : Set M}
    (hGN : G.carrier ⊆ N) (hGint : G.carrier \ range b.map ⊆ interior N)
    (hNK : Disjoint N K) : HeightTwoTransverseCopyProperty G N :=
  fun j m => G.exists_heightTwo_transverse_copies hGN hGint hNK j m

/-- All V3 grope labels have a controlled copy factory in a working
set avoiding every foreign closed body; no pairwise cap separation
or cross-index disjointness of the chosen copy carriers is claimed. -/
theorem exists_controlled_heightTwoTransverseCopyFactory
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hlf : LocallyFinite N₀) :
    ∃ N : OG.κ → Set M,
      (∀ k, N k ⊆ N₀ k) ∧
      (∀ k l, k ≠ l → Disjoint (N k) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 (N k)) := by
  let B (k : OG.κ) := (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
  have hB_lf : LocallyFinite B := hlf.subset
    (fun k => (G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW k))
  let F (k : OG.κ) := ⋃ l : {l : OG.κ // l ≠ k}, B l.1
  have hF_closed (k : OG.κ) : IsClosed (F k) :=
    (hB_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
      (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  have hG_F (k : OG.κ) : Disjoint (G_W k).toEmbeddedCappedGrope4D.carrier (F k) := by
    refine Disjoint.mono_left (G_W k).carrier_subset_body_union_caps_v2 ?_
    apply Disjoint.union_left
    · exact disjoint_iUnion_right.mpr fun l => hBody_pw l.2.symm
    · exact disjoint_iUnion_right.mpr fun l => hCross k l.1 l.2.symm
  let N (k : OG.κ) := N₀ k ∩ (F k)ᶜ
  have hNsub (k : OG.κ) : N k ⊆ N₀ k := inter_subset_left
  have hGN (k : OG.κ) : (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N k :=
    fun x hx => ⟨hGW k hx,fun h => Set.disjoint_left.mp (hG_F k) hx h⟩
  have hG_int (k : OG.κ) : (G_W k).toEmbeddedCappedGrope4D.carrier \
      range (OG.b_W k).map ⊆ interior (N k) := by
    apply subset_trans _ (interior_maximal (inter_subset_inter interior_subset Subset.rfl)
      (isOpen_interior.inter (hF_closed k).isOpen_compl))
    intro x hx
    exact ⟨hGW_int k hx, fun h => Set.disjoint_left.mp (hG_F k) hx.1 h⟩
  refine ⟨N,hNsub,fun k l hl => ?_,fun k => ?_⟩
  · exact Set.disjoint_left.mpr fun x hx hb => hx.2 (mem_iUnion.mpr ⟨⟨l,hl.symm⟩,hb⟩)
  · apply heightTwoTransverseCopyProperty_of_model
    · exact (G_W k).toSmoothModelGrope2_carrier_subset.trans (hGN k)
    · exact (sdiff_subset_sdiff_left (G_W k).toSmoothModelGrope2_carrier_subset).trans (hG_int k)
    · exact (hN₀_disj k).mono_left (hNsub k)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.heightTwoTransverseCopyProperty_of_model
#print axioms Poincare4DModern.Core.exists_controlled_heightTwoTransverseCopyFactory
