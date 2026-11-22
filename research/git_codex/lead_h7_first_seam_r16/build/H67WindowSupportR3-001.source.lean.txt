import H2FSanityR2
import H2FFrameR3
import H345CarrierR2

/-! The window and collar clauses consumed on the exact H2 layout. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R3

open OriginalCountableMorseDecomposition Section10Skeleton H1.Handle.H1F H2F H2R5 H345

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O}

private theorem tail_inside_previous {n m : ℕ} (h : n < m) :
    O.ends.raw.tail m ⊆ interior (O.ends.raw.tail n) :=
  (tail_antitone (O := O) (Nat.succ_le_of_lt h)).trans (O.ends.raw.nested n)

theorem raw_inter_of_adjacent (h : E1SelectionR2 w) (adj : H6ConsecutiveWindows w)
    (i : ℕ) : w.whole i ∩ w.whole (i + 1) = frontier (tail w (w.finish i)) := by
  rw [frontier, (O.ends.raw.closed (w.finish i)).closure_eq]
  ext x
  constructor
  · rintro ⟨hi, hnext⟩
    exact ⟨adj i ▸ hnext.1, hi.2⟩
  · intro hx
    have hf := (h.1.2.2.1 i).1.trans (h.1.2.2.1 i).2.1
    have hn := (h.1.2.2.1 (i+1)).1.trans (h.1.2.2.1 (i+1)).2.1
    have hfinish : w.finish i < w.finish (i+1) := adj i ▸ hn
    refine ⟨⟨tail_antitone (O := O) hf.le hx.1, hx.2⟩, ⟨adj i ▸ hx.1, ?_⟩⟩
    intro hnext
    exact hx.2 (tail_inside_previous hfinish (interior_subset hnext))

theorem adjacent_of_raw_overlap (h : E1SelectionR2 w) (adj : H6ConsecutiveWindows w)
    {i j : ℕ} (hij : i < j) {x : W U} (hi : x ∈ w.whole i) (hj : x ∈ w.whole j) :
    j = i + 1 := by
  by_contra ne
  have hn : i + 1 < j := by omega
  have ht : w.finish i < w.first j := by rw [adj]; exact e1_first_strict h.1 hn
  exact hi.2 (tail_inside_previous ht hj.1)

/-- The closed tail escape yields neighbourhood-wise local finiteness
of the raw windows, even without a push or a common-cut hypothesis. -/
theorem raw_windows_locallyFinite (h : E1SelectionR2 w) :
    LocallyFinite w.whole := by
  intro x
  obtain ⟨m, hm⟩ := O.ends.raw.cofinal {x} isCompact_singleton
  have hx : x ∈ (tail w m)ᶜ := by
    exact fun hmem => disjoint_left.mp hm (mem_singleton x) hmem
  refine ⟨(tail w m)ᶜ, (O.ends.raw.closed m).isOpen_compl.mem_nhds hx, ?_⟩
  apply (finite_lt_nat m).subset
  rintro i ⟨y, hy, hyout⟩
  change i < m
  by_contra! hn
  exact hyout (tail_antitone (O := O) (hn.trans ((e1_first_strict h.1).id_le i)) hy.1)

variable {L : Layout w} {S : SlabLayout L} {push : ∀ i, SlabPushR2 S i}

/-- Every time-one pushed point that can move, plus the four placed slabs.
A source point outside the collar stays at the raw point. -/
def movingPieces (S : SlabLayout L) (push : ∀ i, SlabPushR2 S i) (i : ℕ) : Set (W U) :=
  (fun x : w.whole i => (push i).push (1,x)) '' {x | x.val ∈ range S.collar.map} ∪
    ((S.Yslabs i).carrier ∪ (S.Qslabs i).carrier)

theorem movingPieces_subset_Z (a2 : A2TargetR2 L S push) (i : ℕ) :
    movingPieces S push i ⊆ (L.Z i).carrier := by
  rw [(a2.2 i).2.2.1]
  exact union_subset_union (image_subset_range _ _) subset_rfl

theorem Z_subset_raw_or_moving (a2 : A2TargetR2 L S push) (i : ℕ) :
    (L.Z i).carrier ⊆ w.whole i ∪ movingPieces S push i := by
  rw [(a2.2 i).2.2.1]
  rintro y (⟨x, rfl⟩ | hslab)
  · by_cases hx : x.val ∈ range S.collar.map
    · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
    · left
      change (push i).push (1,x) ∈ w.whole i
      rw [(push i).fixed 1 x hx]
      exact x.property
  · exact Or.inr (Or.inr hslab)

/-- A pre-exchange hole can only occur in the collar where the push can move a source. -/
def PushedCollarCoverLeaf (S : SlabLayout L) : Prop :=
  ∀ x ∈ range S.collar.map, ∃ i, x ∈ (L.Z i).carrier

theorem precover_iff_collar (h : E1SelectionR2 w) (adj : H6ConsecutiveWindows w)
    (a2 : A2TargetR2 L S push) :
    (∀ x : W U, ∃ i, x ∈ (L.Z i).carrier) ↔ PushedCollarCoverLeaf S := by
  refine ⟨fun hcov x _ => hcov x, ?_⟩
  intro hcov x
  by_cases hx : x ∈ range S.collar.map
  · exact hcov x hx
  · obtain ⟨i, hi⟩ := raw_cover_of_consecutiveR2 h adj x
    refine ⟨i, ?_⟩
    rw [(a2.2 i).2.2.1]
    exact Or.inl ⟨⟨x,hi⟩, (push i).fixed 1 ⟨x,hi⟩ hx⟩

/-- The exact escaping subfamily left after removing the fixed raw points. -/
def MovingPiecesEscapeLeaf (S : SlabLayout L) (push : ∀ i, SlabPushR2 S i) : Prop :=
  LocallyFinite (movingPieces S push)

/-- Raw tail escape takes care of all the fixed window points. -/
theorem prefinite_iff_movingPieces (h : E1SelectionR2 w) (a2 : A2TargetR2 L S push) :
    LocallyFinite (fun i => (L.Z i).carrier) ↔ MovingPiecesEscapeLeaf S push := by
  refine ⟨fun hfin => hfin.subset (movingPieces_subset_Z a2), ?_⟩
  intro hfin x
  obtain ⟨V, hV, fV⟩ := raw_windows_locallyFinite h x
  obtain ⟨M, hM, fM⟩ := hfin x
  refine ⟨V ∩ M, inter_mem hV hM, (fV.union fM).subset ?_⟩
  rintro i ⟨y, hy, hVM⟩
  rcases Z_subset_raw_or_moving a2 i hy with hw | hp
  · exact Or.inl ⟨y, hw, hVM.1⟩
  · exact Or.inr ⟨y, hp, hVM.2⟩

end Poincare4D.H67.R3
