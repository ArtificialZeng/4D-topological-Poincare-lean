import Poincare4DModern.Outer.BKKPR20_Step1_Pure23ClosurePart2A

/-! Grounded forests for finite zero/one incidence graphs. An edge is labelled
by the actual one-handle, so multiple edges and loops are allowed. The proof
uses the topology of the pieces to force reachability of the ground, then
chooses a parent edge of minimal-distance rank. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Function Topology

section Forest

variable {V E : Type*}

/-- Reachability of a root in exactly the prescribed number of edge steps.
An edge can be traversed in either direction. -/
def W2ReachesGroundIn (src dst : E → V) (roots : Set V) : ℕ → V → Prop
  | 0, v => v ∈ roots
  | n + 1, v =>
    ∃ e : E, (src e = v ∧ W2ReachesGroundIn src dst roots n (dst e)) ∨
      (dst e = v ∧ W2ReachesGroundIn src dst roots n (src e))

/-- A graph vertex reaches some root by finitely many steps. -/
def W2ReachesGround (src dst : E → V) (roots : Set V) (v : V) : Prop :=
  ∃ n : ℕ, W2ReachesGroundIn src dst roots n v

theorem w2_reachesGround_endpoints_iff (src dst : E → V) (roots : Set V) (e : E) :
    W2ReachesGround src dst roots (src e) ↔ W2ReachesGround src dst roots (dst e) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, ⟨e, Or.inr ⟨rfl, hn⟩⟩⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, ⟨e, Or.inl ⟨rfl, hn⟩⟩⟩

/-- Choose a distinct edge for every non-root vertex, pointing toward a
vertex of lower distance rank. In particular a selected edge is never a
loop. This gives a rooted forest in the labelled multigraph, not merely a
collection of paths that might reuse a cancellation handle. -/
theorem w2_exists_rooted_cancellation_forest
    (src dst : E → V) (roots : Set V)
    (hground : ∀ v, W2ReachesGround src dst roots v) :
    ∃ (rank : V → ℕ) (edge : {v : V // v ∉ roots} → E)
      (parent : {v : V // v ∉ roots} → V),
      (∀ v, rank v = 0 ↔ v ∈ roots) ∧
      (∀ v, (src (edge v) = v.1 ∧ dst (edge v) = parent v) ∨
            (dst (edge v) = v.1 ∧ src (edge v) = parent v)) ∧
      (∀ v, rank (parent v) < rank v.1) ∧
      Injective edge := by
  classical
  let rank (v : V) : ℕ := Nat.find (hground v)
  have hrank (v : V) : W2ReachesGroundIn src dst roots (rank v) v :=
    Nat.find_spec (hground v)
  have hzero (v : V) : rank v = 0 ↔ v ∈ roots := by
    constructor
    · intro h
      have hh := hrank v
      rw [h] at hh
      exact hh
    · intro h
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hground v)
        (show W2ReachesGroundIn src dst roots 0 v from h))
  have hp (v : {v : V // v ∉ roots}) :
      ∃ (e : E) (w : V),
        ((src e = v.1 ∧ dst e = w) ∨ (dst e = v.1 ∧ src e = w)) ∧
        rank w < rank v.1 := by
    have hn : rank v.1 ≠ 0 := fun h => v.2 ((hzero _).mp h)
    have h := hrank v.1
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hn'] at h
    rcases h with ⟨e, hleft | hright⟩
    · refine ⟨e, dst e, Or.inl ⟨hleft.1, rfl⟩, ?_⟩
      rw [hn']
      exact (Nat.find_min' (hground (dst e)) hleft.2).trans_lt (Nat.lt_succ_self _)
    · refine ⟨e, src e, Or.inr ⟨hright.1, rfl⟩, ?_⟩
      rw [hn']
      exact (Nat.find_min' (hground (src e)) hright.2).trans_lt (Nat.lt_succ_self _)
  choose edge parent hend hlt using hp
  refine ⟨rank, edge, parent, hzero, hend, hlt, ?_⟩
  intro v w he
  apply Subtype.ext
  rcases hend v with hv | hv <;> rcases hend w with hw | hw
  · exact hv.1.symm.trans (congrArg src he |>.trans hw.1)
  · have h₁ : parent v = w.1 := hv.2.symm.trans (congrArg dst he |>.trans hw.1)
    have h₂ : parent w = v.1 := hw.2.symm.trans ((congrArg src he).symm.trans hv.1)
    have hh₁ := hlt v
    have hh₂ := hlt w
    rw [h₁] at hh₁
    rw [h₂] at hh₂
    omega
  · have h₁ : parent v = w.1 := hv.2.symm.trans (congrArg src he |>.trans hw.1)
    have h₂ : parent w = v.1 := hw.2.symm.trans ((congrArg dst he).symm.trans hv.1)
    have hh₁ := hlt v
    have hh₂ := hlt w
    rw [h₁] at hh₁
    rw [h₂] at hh₂
    omega
  · exact hv.1.symm.trans (congrArg dst he |>.trans hw.1)

/-- In a finite chamber, all non-root vertices of the forest may be eliminated
in a finite sequence respecting the parent rank. The set of remaining vertices
is kept as an explicit finset; maximal-rank vertices are leaves of the remaining
forest. -/
theorem w2_forest_has_leaf_in_finite_remaining
    (rank : V → ℕ) (roots : Set V)
    (parent : {v : V // v ∉ roots} → V)
    (hlt : ∀ v, rank (parent v) < rank v.1)
    (remaining : Finset {v : V // v ∉ roots}) (hne : remaining.Nonempty) :
    ∃ v ∈ remaining, ∀ w ∈ remaining, parent w ≠ v.1 := by
  obtain ⟨v, hv, hmax⟩ := remaining.exists_max_image (fun v => rank v.1) hne
  exact ⟨v, hv, fun w hw heq => by
    have hl := hlt w
    rw [heq] at hl
    exact (not_lt_of_ge (hmax w hw)) hl⟩

end Forest

section TopologicalIncidence

variable {V E L : Type*} [Finite V] [Finite E] [TopologicalSpace L]

/-- Finite closed vertex and edge pieces cover a 0/1-level. Different pieces
of the same kind are disjoint; a vertex piece meets an edge piece only at one
of its endpoint vertices. Every vertex piece is nonempty. If the clopen
grounding condition holds, all vertices reach a designated root. The proof
is by a genuine separation into two disjoint finite unions of closed pieces,
one containing all the roots. -/
theorem w2_reachable_of_clopen_grounded_pieces
    (src dst : E → V) (roots : Set V) (G : Set L)
    (VP : V → Set L) (EP : E → Set L)
    (hVclosed : ∀ v, IsClosed (VP v)) (hEclosed : ∀ e, IsClosed (EP e))
    (hVne : ∀ v, (VP v).Nonempty)
    (hVdisj : Pairwise (Disjoint on VP)) (hEdisj : Pairwise (Disjoint on EP))
    (hinc : ∀ e v x, x ∈ VP v → x ∈ EP e → v = src e ∨ v = dst e)
    (hcover : (⋃ v, VP v) ∪ (⋃ e, EP e) = Set.univ)
    (hGsub : G ⊆ ⋃ v : roots, VP v.1)
    (hclopen : ∀ C : Set L, IsClopen C → Disjoint C G → C = ∅) :
    ∀ v, W2ReachesGround src dst roots v := by
  classical
  let Reach := W2ReachesGround src dst roots
  let NV := {v : V // ¬ Reach v}
  let NE := {e : E // ¬ Reach (src e)}
  let YV := {v : V // Reach v}
  let YE := {e : E // Reach (src e)}
  let A : Set L := (⋃ v : NV, VP v.1) ∪ (⋃ e : NE, EP e.1)
  let B : Set L := (⋃ v : YV, VP v.1) ∪ (⋃ e : YE, EP e.1)
  have hAclosed : IsClosed A :=
    (isClosed_iUnion_of_finite (fun v : NV => hVclosed v.1)).union
      (isClosed_iUnion_of_finite (fun e : NE => hEclosed e.1))
  have hBclosed : IsClosed B :=
    (isClosed_iUnion_of_finite (fun v : YV => hVclosed v.1)).union
      (isClosed_iUnion_of_finite (fun e : YE => hEclosed e.1))
  have hABdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    change x ∈ (⋃ v : NV, VP v.1) ∪ (⋃ e : NE, EP e.1) at hx
    change x ∈ (⋃ v : YV, VP v.1) ∪ (⋃ e : YE, EP e.1) at hy
    rcases hx with hxV | hxE <;> rcases hy with hyV | hyE
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hxV
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hyV
      have hn : v.1 ≠ w.1 := fun heq => v.2 (heq.symm ▸ w.2)
      exact Set.disjoint_left.mp (hVdisj hn) hv hw
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hxV
      obtain ⟨e, he⟩ := Set.mem_iUnion.mp hyE
      rcases hinc e.1 v.1 x hv he with hv' | hv'
      · exact v.2 (hv'.symm ▸ e.2)
      · exact v.2 (hv'.symm ▸
          (w2_reachesGround_endpoints_iff src dst roots e.1).mp e.2)
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hxE
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hyV
      rcases hinc e.1 v.1 x hv he with hv' | hv'
      · exact e.2 (hv' ▸ v.2)
      · exact e.2 ((w2_reachesGround_endpoints_iff src dst roots e.1).mpr (hv' ▸ v.2))
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hxE
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hyE
      have hn : e.1 ≠ f.1 := fun heq => e.2 (heq.symm ▸ f.2)
      exact Set.disjoint_left.mp (hEdisj hn) he hf
  have hcov (x : L) : x ∈ A ∪ B := by
    have h : x ∈ (⋃ v, VP v) ∪ (⋃ e, EP e) := by rw [hcover]; trivial
    rcases h with hv | he
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hv
      by_cases hreach : Reach v
      · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨(⟨v, hreach⟩ : YV), hv⟩))
      · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨(⟨v, hreach⟩ : NV), hv⟩))
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp he
      by_cases hreach : Reach (src e)
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(⟨e, hreach⟩ : YE), he⟩))
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(⟨e, hreach⟩ : NE), he⟩))
  have hAeq : A = Bᶜ := by
    ext x; constructor
    · intro hx hB
      exact Set.disjoint_left.mp hABdisj hx hB
    · intro hx
      exact (hcov x).resolve_right hx
  have hG_B : G ⊆ B := by
    intro x hx
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hGsub hx)
    exact Or.inl (Set.mem_iUnion.mpr ⟨(⟨v.1, ⟨0, v.2⟩⟩ : YV), hv⟩)
  have hAempty : A = ∅ :=
    hclopen A ⟨hAclosed, hAeq ▸ hBclosed.isOpen_compl⟩
      (hABdisj.mono_right hG_B)
  intro v
  by_contra hNv
  obtain ⟨x, hx⟩ := hVne v
  have hx' : x ∈ A := Or.inl (Set.mem_iUnion.mpr ⟨(⟨v, hNv⟩ : NV), hx⟩)
  rw [hAempty] at hx'
  exact hx'

/-- Topological incidence with codimension-two deletion and a retraction.
Cap-freeness of the chamber grounds the graph without assuming a graph
connectivity hypothesis. The finite forests obtained preserve edge labels,
which permits their use in cancellation induction. -/
theorem w2_rooted_forest_of_codim2_retract_pieces
    {K : Type*} [TopologicalSpace K] {M₀ Z L₀ : Set K}
    (hZ_closed : IsClosed Z) (hM₀_L₀ : M₀ ⊆ L₀) (hL₀_disj : Disjoint L₀ Z)
    (hground : ∀ x : K, (connectedComponent x ∩ M₀).Nonempty)
    (hdense : Dense (Zᶜ : Set K))
    (hloc_conn : ∀ z ∈ Z, ∃ W : Set K, IsOpen W ∧ z ∈ W ∧ IsPreconnected (W \ Z))
    (π : (Zᶜ : Set K) → L₀) (hπ_cont : Continuous π)
    (hπ_fix : ∀ x : L₀, π ⟨x.1, Set.disjoint_left.mp hL₀_disj x.2⟩ = x)
    (src dst : E → V) (roots : Set V)
    (VP : V → Set L₀) (EP : E → Set L₀)
    (hVclosed : ∀ v, IsClosed (VP v)) (hEclosed : ∀ e, IsClosed (EP e))
    (hVne : ∀ v, (VP v).Nonempty)
    (hVdisj : Pairwise (Disjoint on VP)) (hEdisj : Pairwise (Disjoint on EP))
    (hinc : ∀ e v x, x ∈ VP v → x ∈ EP e → v = src e ∨ v = dst e)
    (hcover : (⋃ v, VP v) ∪ (⋃ e, EP e) = Set.univ)
    (hGsub : {x : L₀ | x.1 ∈ M₀} ⊆ ⋃ v : roots, VP v.1) :
    ∃ (rank : V → ℕ) (edge : {v : V // v ∉ roots} → E)
      (parent : {v : V // v ∉ roots} → V),
      (∀ v, rank v = 0 ↔ v ∈ roots) ∧
      (∀ v, (src (edge v) = v.1 ∧ dst (edge v) = parent v) ∨
            (dst (edge v) = v.1 ∧ src (edge v) = parent v)) ∧
      (∀ v, rank (parent v) < rank v.1) ∧
      Injective edge := by
  apply w2_exists_rooted_cancellation_forest
  apply w2_reachable_of_clopen_grounded_pieces src dst roots {x : L₀ | x.1 ∈ M₀}
    VP EP hVclosed hEclosed hVne hVdisj hEdisj hinc hcover hGsub
  intro C hC hCG
  exact eq_empty_of_isClopen_retract_disj_ground hZ_closed hM₀_L₀ hL₀_disj hground hdense
    hloc_conn π hπ_cont hπ_fix hC (fun x hxM hxC => Set.disjoint_left.mp hCG hxC hxM)

end TopologicalIncidence

#print axioms w2_reachesGround_endpoints_iff
#print axioms w2_exists_rooted_cancellation_forest
#print axioms w2_forest_has_leaf_in_finite_remaining
#print axioms w2_reachable_of_clopen_grounded_pieces
#print axioms w2_rooted_forest_of_codim2_retract_pieces

end Poincare4DModern.Outer
