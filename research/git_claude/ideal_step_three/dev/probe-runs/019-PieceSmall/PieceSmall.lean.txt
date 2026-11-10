import PieceSmallTarget

/-!
# Deep pieces have small images under maps constant on the classes (proof)

Proof of the frozen `pieceSmallTarget` by the Cantor intersection theorem: if no depth works, the sets
`C n = {(l, x, y) | x, y in one piece of depth n, ε ≤ dist (f (l, x)) (f (l, y))}` are nonempty, compact and
decreasing; a point of the intersection is a pair in one piece at every depth with different values.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.PieceSmall

open Set
open Poincare4D.PieceQuotient (IsPieceSystem SamePiece pieceStage)

section

variable {X : Type} [MetricSpace X] {ι : Type} {S : ℕ → Set ι} {K : ι → Set X}

/-- A piece of a deeper depth lies in a piece of every smaller depth. -/
theorem exists_ancestor (hS : IsPieceSystem S K) {n n' : ℕ} (h : n ≤ n') :
    ∀ b ∈ S n', ∃ a ∈ S n, K b ⊆ K a := by
  induction n', h using Nat.le_induction with
  | base => exact fun b hb => ⟨b, hb, Subset.rfl⟩
  | succ m _ ih =>
    intro b hb
    obtain ⟨c, hc, hbc⟩ := hS.nest m b hb
    obtain ⟨a, ha, hca⟩ := ih c hc
    exact ⟨a, ha, hbc.trans hca⟩

theorem piece_subset_stage_zero (hS : IsPieceSystem S K) {n : ℕ} {b : ι} (hb : b ∈ S n) :
    K b ⊆ pieceStage S K 0 := by
  obtain ⟨a, ha, hba⟩ := exists_ancestor hS (Nat.zero_le n) b hb
  exact fun x hx => mem_biUnion ha (hba hx)

end

/-- **Deep pieces have small images.** -/
theorem pieceSmall_holds : pieceSmallTarget := by
  intro X _ ι S K hS Λ _ _ Y _ f hf hconst ε hε
  by_contra hcon
  push Not at hcon
  let g : Λ × X × X → ℝ := fun p => dist (f (p.1, p.2.1)) (f (p.1, p.2.2))
  let T : ι → Set (Λ × X × X) := fun a => (univ : Set Λ) ×ˢ (K a ×ˢ K a)
  let C' : ι → Set (Λ × X × X) := fun a => T a ∩ g ⁻¹' Ici ε
  let C : ℕ → Set (Λ × X × X) := fun n => ⋃ a ∈ S n, C' a
  have hTcl : ∀ n, ∀ a ∈ S n, IsClosed (T a) := fun n a ha =>
    isClosed_univ.prod ((hS.compact n a ha).isClosed.prod (hS.compact n a ha).isClosed)
  have hTc : ∀ n, ∀ a ∈ S n, IsCompact (T a) := fun n a ha =>
    isCompact_univ.prod ((hS.compact n a ha).prod (hS.compact n a ha))
  have hg : ∀ n, ∀ a ∈ S n, ContinuousOn g (T a) := by
    intro n a ha
    have h0 := piece_subset_stage_zero hS ha
    have h1 : ContinuousOn (fun p : Λ × X × X => f (p.1, p.2.1)) (T a) :=
      hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun p hp => ⟨mem_univ _, h0 hp.2.1⟩
    have h2 : ContinuousOn (fun p : Λ × X × X => f (p.1, p.2.2)) (T a) :=
      hf.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun p hp => ⟨mem_univ _, h0 hp.2.2⟩
    exact continuous_dist.comp_continuousOn (h1.prodMk h2)
  have hC'cl : ∀ n, ∀ a ∈ S n, IsClosed (C' a) := fun n a ha =>
    (hg n a ha).preimage_isClosed_of_isClosed (hTcl n a ha) isClosed_Ici
  have hCcl : ∀ n, IsClosed (C n) := fun n => (hS.finite n).isClosed_biUnion (hC'cl n)
  have hCc : ∀ n, IsCompact (C n) := fun n =>
    (hS.finite n).isCompact_biUnion fun a ha => (hTc n a ha).of_isClosed_subset (hC'cl n a ha) inter_subset_left
  have hanti : ∀ n, C (n + 1) ⊆ C n := by
    intro n p hp
    obtain ⟨b, hb, ⟨-, hx, hy⟩, hd⟩ := mem_iUnion₂.1 hp
    obtain ⟨a, ha, hba⟩ := hS.nest n b hb
    exact mem_biUnion ha ⟨⟨mem_univ _, hba hx, hba hy⟩, hd⟩
  have hne : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨n', hn', b, hb, x, hx, y, hy, l, hl⟩ := hcon n
    obtain ⟨a, ha, hba⟩ := exists_ancestor hS hn' b hb
    exact ⟨(l, x, y), mem_biUnion ha ⟨⟨mem_univ _, hba hx, hba hy⟩, hl⟩⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hanti hne (hCc 0) hCcl
  have hall : ∀ n : ℕ, SamePiece S K n p.2.1 p.2.2 := by
    intro n
    obtain ⟨a, ha, ⟨-, hx, hy⟩, -⟩ := mem_iUnion₂.1 (mem_iInter.1 hp n)
    exact ⟨a, ha, hx, hy⟩
  obtain ⟨a, ha, -, hd⟩ := mem_iUnion₂.1 (mem_iInter.1 hp 0)
  have hd' : ε ≤ dist (f (p.1, p.2.1)) (f (p.1, p.2.2)) := hd
  rw [hconst p.1 _ _ hall, dist_self] at hd'
  linarith

end Poincare4D.PieceSmall
