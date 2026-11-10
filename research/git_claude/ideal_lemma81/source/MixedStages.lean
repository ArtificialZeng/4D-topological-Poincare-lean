import MixedStagesTarget
import IdealWhDisks
import PieceQuotient

/-!
# Mixed stages of a path design (proof)

Proof of the frozen `mixedStagesTarget`.

* Pieces: compact and connected as before; two pieces of one depth differ in the word of the cell (disjoint padded
  cells, `cellN_disjoint_of_ne`) or, over one word, in the tube (anti); a piece of the next depth lies in the piece
  of the truncated word and the ancestor tube (`IsPathDesign.ancestor`, `cellN_take_subset`).
* The intersection: a point of all mixed stages lies, for every `n`, in a tube over a word of length `N k ≥ n` and in
  the cell of a longer word; truncate both. A point of all stages `stage4 P n` has a chain of pieces
  (`exists_chain`); the piece of the word of length `L k` and the tube of the word of length `N k` is a mixed piece.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking.Whitehead (stageT Ambient)
open Poincare4D.PieceQuotient (IsPieceSystem pieceStage)
open DS045CantorGapIntervals (finite_length_eq)

/-! ### Cells of truncated words -/

theorem cellN_append_subset (e : List Bool) (v : List Bool) : cellN (e ++ v) ⊆ cellN e := by
  induction v using List.reverseRecOn with
  | nil => exact (congrArg cellN (List.append_nil e)).subset
  | append_singleton v d ih =>
    rw [← List.append_assoc]
    exact (cellN_concat_subset (e ++ v) d).trans ih

theorem cellN_take_subset (e : List Bool) (n : ℕ) : cellN e ⊆ cellN (e.take n) := by
  have h := cellN_append_subset (e.take n) (e.drop n)
  rw [List.take_append_drop] at h
  exact h

theorem take_eq_append {e : List Bool} {m n : ℕ} (hmn : m ≤ n) : e.take n = e.take m ++ (e.take n).drop m := by
  have h := (List.take_append_drop m (e.take n)).symm
  rw [List.take_take, min_eq_left hmn] at h
  exact h

section

variable {P : List Bool → Set (List Step)}

theorem finite_mixIdx (hP : IsPathDesign P) (N L : ℕ → ℕ) (k : ℕ) : (mixIdx P N L k).Finite := by
  have h : ((⋃ e ∈ {e : List Bool | e.length = L k}, (fun p : List Step => (e, p)) '' P (e.take (N k))) :
      Set (List Bool × List Step)).Finite :=
    (finite_length_eq (L k)).biUnion fun e _ => (hP.finite _).image _
  refine h.subset ?_
  rintro ⟨e, p⟩ ⟨h1, h2⟩
  exact mem_biUnion (show e ∈ {e : List Bool | e.length = L k} from h1) ⟨p, h2, rfl⟩

theorem mixPiece_disjoint (hP : IsPathDesign P) {N L : ℕ → ℕ} {k : ℕ} {a b : List Bool × List Step}
    (ha : a ∈ mixIdx P N L k) (hb : b ∈ mixIdx P N L k) (hab : a ≠ b) : Disjoint (mixPiece a) (mixPiece b) := by
  obtain ⟨e, p⟩ := a
  obtain ⟨e', p'⟩ := b
  have hl : e.length = L k := ha.1
  have hl' : e'.length = L k := hb.1
  have hp : p ∈ P (e.take (N k)) := ha.2
  have hp' : p' ∈ P (e'.take (N k)) := hb.2
  rw [Set.disjoint_left]
  rintro X ⟨hX1, hX2⟩ ⟨hX1', hX2'⟩
  by_cases hee : e = e'
  · subst hee
    have hpp : p ≠ p' := fun h => hab (by rw [h])
    exact Set.disjoint_left.1 (hP.disjoint_tubes hp hp' hpp) hX1 hX1'
  · exact Set.disjoint_left.1 (cellN_disjoint_of_ne (hl.trans hl'.symm) hee) hX2 hX2'

theorem mixPiece_nest (hP : IsPathDesign P) {N L : ℕ → ℕ} (hN : Monotone N) (hL : Monotone L)
    (hNL : ∀ k, N k ≤ L k) (k : ℕ) {b : List Bool × List Step} (hb : b ∈ mixIdx P N L (k + 1)) :
    ∃ a ∈ mixIdx P N L k, mixPiece b ⊆ mixPiece a := by
  obtain ⟨e', p'⟩ := b
  have hlen : e'.length = L (k + 1) := hb.1
  have hp' : p' ∈ P (e'.take (N (k + 1))) := hb.2
  rw [take_eq_append (e := e') (hN (Nat.le_succ k))] at hp'
  obtain ⟨q, hq, r, rfl, -, -⟩ := hP.ancestor (e'.take (N k)) _ p' hp'
  refine ⟨(e'.take (L k), q), ⟨?_, ?_⟩, ?_⟩
  · show (e'.take (L k)).length = L k
    rw [List.length_take, hlen]
    exact min_eq_left (hL (Nat.le_succ k))
  · show q ∈ P ((e'.take (L k)).take (N k))
    rw [List.take_take, min_eq_left (hNL k)]
    exact hq
  · intro X hX
    exact ⟨tube_append_subset q r hX.1, cellN_take_subset e' (L k) hX.2⟩

theorem iInter_mixStage (hP : IsPathDesign P) {N L : ℕ → ℕ} (hNL : ∀ k, N k ≤ L k)
    (hunb : ∀ n : ℕ, ∃ k, n ≤ N k) : ⋂ k, mixStage P N L k = ⋂ n, stage4 P n := by
  apply Subset.antisymm
  · intro X hX
    refine mem_iInter.2 fun n => ?_
    obtain ⟨k, hk⟩ := hunb n
    obtain ⟨⟨e, p⟩, ⟨hlen, hp⟩, hXp⟩ := mem_iUnion₂.1 (mem_iInter.1 hX k)
    have hlen' : e.length = L k := hlen
    have hp2 : p ∈ P (e.take (N k)) := hp
    rw [take_eq_append (e := e) hk] at hp2
    obtain ⟨q, hq, r, rfl, -, -⟩ := hP.ancestor (e.take n) _ p hp2
    have hXp' : X ∈ piece4 e (q ++ r) := hXp
    refine mem_stage4.2 ⟨e.take n, ?_, q, hq, tube_append_subset q r hXp'.1, cellN_take_subset e n hXp'.2⟩
    rw [List.length_take]
    have h1 := hNL k
    exact min_eq_left (by omega)
  · intro X hX
    have hsame : ∀ n : ℕ, SameStagePiece P n X X := fun n => by
      obtain ⟨e, he, p, hp, hXp⟩ := mem_stage4.1 (mem_iInter.1 hX n)
      exact ⟨e, p, he, hp, hXp, hXp⟩
    obtain ⟨E, Q, hEl, hQ, hXp, -, -, -, hpre⟩ := exists_chain hP hsame
    refine mem_iInter.2 fun k => ?_
    have hEq : E (N k) = (E (L k)).take (N k) := by
      have h := List.prefix_iff_eq_take.1 (hpre (N k) (L k) (hNL k))
      rw [hEl] at h
      exact h
    have hidx : (E (L k), Q (N k)) ∈ mixIdx P N L k := by
      refine ⟨hEl (L k), ?_⟩
      show Q (N k) ∈ P ((E (L k)).take (N k))
      rw [← hEq]
      exact hQ (N k)
    exact mem_biUnion hidx ⟨(hXp (N k)).1, (hXp (L k)).2⟩

end

/-- **Mixed stages of a path design.** -/
theorem mixedStages_holds : mixedStagesTarget := by
  intro P hP N L hN hL hNL hunb
  exact ⟨{ finite := finite_mixIdx hP N L
           compact := fun _ a _ => isCompact_piece4 a.1 a.2
           connected := fun _ a _ => isConnected_piece4 a.1 a.2
           disjoint := fun _ _ ha _ hb hab => mixPiece_disjoint hP ha hb hab
           nest := fun k _ hb => mixPiece_nest hP hN hL hNL k hb },
    iInter_mixStage hP hNL hunb⟩

end Poincare4D.IdealDesign
