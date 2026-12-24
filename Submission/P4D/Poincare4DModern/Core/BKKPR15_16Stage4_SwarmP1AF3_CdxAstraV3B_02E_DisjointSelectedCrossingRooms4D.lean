import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_85_AdaptiveActualTransferFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_02_TightWhitneySmooth4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous pairwise disjoint source chart rooms at the selected
crossings. Each room excludes all original core parameters outside the two
specified patches, even when both patches belong to the same disc. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem isClosed_guard {X : Type} [TopologicalSpace X] (e : Prop) {s : Set X} (hs : IsClosed s) :
    IsClosed {x | e → x ∈ s} := by
  by_cases he : e
  · simpa [he] using hs
  · simp [he]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {Idx : Type} {Kobs : Set M} {b : Idx → FramedDiskBoundary M Kobs}
  {C₀ : ∀ x, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Zo : Set M} {Zc : Idx → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Zo Zc}


private theorem selectedHit_injective (Sel : Extra05EPunctureSelection G) :
    Injective fun p : S2BPuncIdx Sel => (G.C p.1).disc.core p.2.1 := by
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  have h := Sel.partner_unique x u y v.1 ((Sel.partner_hit x u).symm.trans he)
  rcases h with h | h
  · have hxy : y = x := congrArg Prod.fst h
    subst y
    have huv : v.1 = u.1 := congrArg Prod.snd h
    have he' : v = u := Subtype.ext huv
    rw [he']
  · exfalso
    apply Sel.partner_not_P x u
    rw [← h]
    exact v.2

private theorem selectedHit_lf (Sel : Extra05EPunctureSelection G) :
    LocallyFinite fun p : S2BPuncIdx Sel => ({(G.C p.1).disc.core p.2.1} : Set M) := by
  intro z
  obtain ⟨U,hU,hfin⟩ := G.lf z
  refine ⟨U,hU,(hfin.sigma (t := fun x => (Set.univ : Set (Sel.P x))) (fun _ _ => Set.toFinite _)).subset ?_⟩
  rintro ⟨x,u⟩ ⟨_,he,hz⟩
  rcases Set.mem_singleton_iff.mp he with rfl
  exact ⟨⟨_,(G.C x).disc.range_core_subset ⟨u.1,rfl⟩,hz⟩,Set.mem_univ _⟩

/-- Simultaneously choose disjoint chart rooms excluding all remote core
parameters and respecting each prescribed open neighborhood. In particular,
an ambient operation supported in one room meets just the two indicated
source patches. -/
theorem cdxAstraV3B_disjoint_selected_crossing_rooms
    (Sel : Extra05EPunctureSelection G)
    (a b' : S2BPuncIdx Sel → ℝ) (ha : ∀ p, 0 < a p) (hb : ∀ p, 0 < b' p)
    (W : S2BPuncIdx Sel → Set M) (hW : ∀ p, IsOpen (W p))
    (hWmem : ∀ p, (G.C p.1).disc.core p.2.1 ∈ W p) :
    ∃ U : S2BPuncIdx Sel → Set M, (∀ p, IsOpen (U p)) ∧
      (∀ p, (G.C p.1).disc.core p.2.1 ∈ U p) ∧
      (∀ p, U p ⊆ W p) ∧ Pairwise (Disjoint on U) ∧
      ∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ U p →
        (i = p.1 ∧ q.1 ∈ Metric.ball p.2.1.1 (a p)) ∨
        (i = (Sel.partner p.1 p.2).1 ∧ q.1 ∈ Metric.ball (Sel.partner p.1 p.2).2.1 (b' p)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let s (p : S2BPuncIdx Sel) := (G.C p.1).disc.core p.2.1
  obtain ⟨V,hV,hVmem,hVpw⟩ := r2b_voronoi_open_sep (fun p => ({s p} : Set M))
    (fun _ => isCompact_singleton) (fun _ => singleton_nonempty _)
    (fun p q hpq => Set.disjoint_singleton.mpr ((selectedHit_injective Sel).ne hpq))
    (selectedHit_lf Sel)
  let far (p : S2BPuncIdx Sel) (i : Idx) : Set ClosedD2 :=
    {q | (i = p.1 → a p ≤ dist q.1 p.2.1.1) ∧
      (i = (Sel.partner p.1 p.2).1 → b' p ≤ dist q.1 (Sel.partner p.1 p.2).2.1)}
  let obs (p : S2BPuncIdx Sel) := ⋃ i : Idx, (G.C i).disc.core '' far p i
  have hcl (p) : IsClosed (obs p) := by
    have hf (i) : IsClosed (far p i) := by
      exact (isClosed_guard (i = p.1) (s := {q : ClosedD2 | a p ≤ dist q.1 p.2.1.1})
        (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const))).inter
        (isClosed_guard (i = (Sel.partner p.1 p.2).1)
          (s := {q : ClosedD2 | b' p ≤ dist q.1 (Sel.partner p.1 p.2).2.1})
          (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)))
    exact (G.lf.subset (fun i => (image_subset_range _ _).trans (G.C i).disc.range_core_subset)).isClosed_iUnion
      (fun i => ((hf i).isCompact.image (G.C i).disc.core.continuous).isClosed)
  have hmiss (p) : s p ∉ obs p := by
    intro h
    obtain ⟨i,q,hq,he⟩ := mem_iUnion.mp h
    rcases Sel.partner_unique p.1 p.2 i q ((Sel.partner_hit p.1 p.2).symm.trans he.symm) with h | h
    · have hq' : q = p.2.1 := congrArg Prod.snd h
      exact (not_le_of_gt (ha p)) (by simpa [hq'] using hq.1 (congrArg Prod.fst h))
    · have hq' : q = (Sel.partner p.1 p.2).2 := congrArg Prod.snd h
      exact (not_le_of_gt (hb p)) (by simpa [hq'] using hq.2 (congrArg Prod.fst h))
  let U p := V p ∩ W p ∩ (obs p)ᶜ
  refine ⟨U,fun p => ((hV p).inter (hW p)).inter (hcl p).isOpen_compl,
    fun p => ⟨⟨hVmem p rfl,hWmem p⟩,hmiss p⟩,fun _ _ hz => hz.1.2,
    fun p q hpq => (hVpw hpq).mono (fun _ h => h.1.1) (fun _ h => h.1.1),?_⟩
  intro p i q hq
  by_contra he
  apply hq.2
  refine mem_iUnion.mpr ⟨i,q,⟨fun h => le_of_not_gt (fun ht => he (Or.inl ⟨h,ht⟩)),
    fun h => le_of_not_gt (fun ht => he (Or.inr ⟨h,ht⟩))⟩,rfl⟩

#print axioms cdxAstraV3B_disjoint_selected_crossing_rooms
end Poincare4DModern.Core
