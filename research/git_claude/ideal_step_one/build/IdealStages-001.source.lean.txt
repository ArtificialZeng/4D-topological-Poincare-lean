import IdealStagesTarget
import IdealPathDesign
import IdealPlacement
import DesignTree
import WhiteheadWhComponents
import WhiteheadUpperDiagonal

/-!
# Ideal design I5a: the four-dimensional stages of a path design (proof)

Proof of the frozen `idealStagesTarget`. The piece of `(e, p)` is the image of the product of the tube of `p` and
the padded cell of `e` under the frame map `((a, z), t) ↦ (a, t, z)`; pieces of one depth are separated either by
their tubes (anti) or by a Cantor gap, which is wider than twice the padding.

Not claimed: shrinking, the decomposition space, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT Ambient isCompact_stageT isConnected_stageT
  connectedComponentIn_iUnion_subset)
open DS045CantorGapIntervals (wordMap wordMap_mono wordMap_append wordMap_le_one wordMap_nonneg leftEndpoint
  rightEndpoint closedGap gap_width finite_length_eq)

/-! ### The padded cells -/

theorem cellPad_pos (n : ℕ) : 0 < cellPad n := by
  unfold cellPad
  positivity

theorem cellPad_anti {m n : ℕ} (h : m ≤ n) : cellPad n ≤ cellPad m := by
  unfold cellPad
  have h1 : (1 / 3 : ℝ) ^ n ≤ (1 / 3 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

theorem wordMap_cons_eq (d : Bool) (w : List Bool) (x : ℝ) :
    wordMap (d :: w) x = ((if d then (2 : ℝ) else 0) + wordMap w x) / 3 := rfl

theorem cellN_bounds (e : List Bool) :
    wordMap e 0 - cellPad e.length ≤ wordMap e 1 + cellPad e.length := by
  have h1 := wordMap_mono e (show (0 : ℝ) ≤ 1 by norm_num)
  have h2 := cellPad_pos e.length
  linarith

theorem cellN_concat_subset (e : List Bool) (d : Bool) : cellN (e ++ [d]) ⊆ cellN e := by
  intro t ht
  have hlen : (e ++ [d]).length = e.length + 1 := by simp
  have hpad : cellPad (e.length + 1) ≤ cellPad e.length := cellPad_anti (Nat.le_succ _)
  have h0 : wordMap e 0 ≤ wordMap (e ++ [d]) 0 := by
    rw [wordMap_append]
    refine wordMap_mono e ?_
    rw [wordMap_cons_eq]
    show (0 : ℝ) ≤ ((if d = true then (2 : ℝ) else 0) + 0) / 3
    split_ifs <;> norm_num
  have h1 : wordMap (e ++ [d]) 1 ≤ wordMap e 1 := by
    rw [wordMap_append]
    refine wordMap_mono e ?_
    rw [wordMap_cons_eq]
    show ((if d = true then (2 : ℝ) else 0) + 1) / 3 ≤ 1
    split_ifs <;> norm_num
  unfold cellN at ht ⊢
  rw [hlen] at ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem cellN_disjoint_split (c t t' : List Bool) (hlen : t.length = t'.length) :
    Disjoint (cellN (c ++ false :: t)) (cellN (c ++ true :: t')) := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have hl1 : (c ++ false :: t).length = c.length + 1 + t.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hl2 : (c ++ true :: t').length = c.length + 1 + t.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hp : cellPad (c.length + 1 + t.length) ≤ cellPad (c.length + 1) := cellPad_anti (by omega)
  have h1 : wordMap (c ++ false :: t) 1 ≤ leftEndpoint c := by
    rw [wordMap_append]
    show wordMap c (wordMap (false :: t) 1) ≤ wordMap c (1 / 3)
    refine wordMap_mono c ?_
    rw [wordMap_cons_eq]
    have h := wordMap_le_one (le_refl (1 : ℝ)) t
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  have h2 : rightEndpoint c ≤ wordMap (c ++ true :: t') 0 := by
    rw [wordMap_append]
    show wordMap c (2 / 3) ≤ wordMap c (wordMap (true :: t') 0)
    refine wordMap_mono c ?_
    rw [wordMap_cons_eq]
    have h := wordMap_nonneg (le_refl (0 : ℝ)) t'
    simp only [↓reduceIte]
    linarith
  have hw := gap_width c
  have hpad : cellPad (c.length + 1) = (1 / 3 : ℝ) ^ (c.length + 1) / 10 := rfl
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (c.length + 1) := by positivity
  unfold cellN at hy hy'
  rw [hl1] at hy
  rw [hl2] at hy'
  linarith [hy.2, hy'.1]

theorem closedGap_subset_cellN (e : List Bool) : closedGap e ⊆ cellN e := by
  intro t ht
  have h0 : wordMap e 0 ≤ leftEndpoint e := wordMap_mono e (by norm_num)
  have h1 : rightEndpoint e ≤ wordMap e 1 := wordMap_mono e (by norm_num)
  have hp := cellPad_pos e.length
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-! ### The frame map -/

/-- The frame map `((a, z), t) ↦ (a, t, z)`. -/
def joinMap (y : (Real.Angle × ℂ) × ℝ) : Ambient := (y.1.1, y.2, y.1.2)

theorem continuous_joinMap : Continuous joinMap := by
  unfold joinMap
  fun_prop

theorem piece4_eq (e : List Bool) (p : List Step) :
    piece4 e p = joinMap '' ((pathMap p '' stageT) ×ˢ cellN e) := by
  ext X
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨((X.1, X.2.2), X.2.1), ⟨h1, h2⟩, rfl⟩
  · rintro ⟨⟨y, t⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

theorem isCompact_tube (p : List Step) : IsCompact (pathMap p '' stageT) :=
  isCompact_stageT.image_of_continuousOn (pathMap_continuousOn p)

theorem isCompact_piece4 (e : List Bool) (p : List Step) : IsCompact (piece4 e p) := by
  rw [piece4_eq]
  exact ((isCompact_tube p).prod isCompact_Icc).image continuous_joinMap

theorem isConnected_piece4 (e : List Bool) (p : List Step) : IsConnected (piece4 e p) := by
  rw [piece4_eq]
  have h1 : IsConnected (pathMap p '' stageT) := isConnected_stageT.image _ (pathMap_continuousOn p)
  have h2 : IsConnected (cellN e) := isConnected_Icc (cellN_bounds e)
  exact (h1.prod h2).image _ continuous_joinMap.continuousOn

theorem tube_append_subset (q r : List Step) : pathMap (q ++ r) '' stageT ⊆ pathMap q '' stageT := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨pathMap r x, pathMap_mapsTo r hx, ?_⟩
  rw [pathMap_append, Function.comp_apply]

/-! ### Pieces of one depth -/

section

variable {P : List Bool → Set (List Step)}

theorem piece4_disjoint (hP : IsPathDesign P) {e e' : List Bool} {p p' : List Step}
    (hlen : e.length = e'.length) (hp : p ∈ P e) (hp' : p' ∈ P e') (hne : e ≠ e' ∨ p ≠ p') :
    Disjoint (piece4 e p) (piece4 e' p') := by
  rw [Set.disjoint_left]
  rintro X ⟨hX1, hX2⟩ ⟨hX1', hX2'⟩
  by_cases hee : e = e'
  · subst hee
    have hpp : p ≠ p' := by
      rcases hne with h | h
      · exact absurd rfl h
      · exact h
    exact Set.disjoint_left.1 (hP.disjoint_tubes hp hp' hpp) hX1 hX1'
  · obtain ⟨c, a, b, t, t', rfl, rfl, hab⟩ := exists_first_diff e e' hlen hee
    have ht : t.length = t'.length := by
      simp only [List.length_append, List.length_cons] at hlen
      omega
    cases a <;> cases b
    · exact hab rfl
    · exact Set.disjoint_left.1 (cellN_disjoint_split c t t' ht) hX2 hX2'
    · exact Set.disjoint_left.1 (cellN_disjoint_split c t' t ht.symm) hX2' hX2
    · exact hab rfl

theorem piece4_concat_subset (hP : IsPathDesign P) (e : List Bool) (d : Bool) {p' : List Step}
    (hp' : p' ∈ P (e ++ [d])) : ∃ p ∈ P e, piece4 (e ++ [d]) p' ⊆ piece4 e p := by
  obtain ⟨q, hq, r, -, rfl⟩ := hP.ext e d p' hp'
  refine ⟨q, hq, ?_⟩
  rintro X ⟨hX1, hX2⟩
  exact ⟨tube_append_subset q r hX1, cellN_concat_subset e d hX2⟩

theorem mem_stage4 {n : ℕ} {X : Ambient} :
    X ∈ stage4 P n ↔ ∃ e : List Bool, e.length = n ∧ ∃ p ∈ P e, X ∈ piece4 e p := by
  simp only [stage4, mem_iUnion, exists_prop]

theorem stage4_succ_subset (hP : IsPathDesign P) (n : ℕ) : stage4 P (n + 1) ⊆ stage4 P n := by
  intro X hX
  obtain ⟨e', he', p', hp', hX'⟩ := mem_stage4.1 hX
  obtain ⟨e, d, rfl⟩ : ∃ (e : List Bool) (d : Bool), e' = e ++ [d] := by
    rcases List.eq_nil_or_concat e' with h | ⟨e, d, h⟩
    · rw [h] at he'
      simp at he'
    · exact ⟨e, d, by rw [h, List.concat_eq_append]⟩
  obtain ⟨p, hp, hsub⟩ := piece4_concat_subset hP e d hp'
  have hlen : e.length = n := by
    simp only [List.length_append, List.length_cons, List.length_nil] at he'
    omega
  exact mem_stage4.2 ⟨e, hlen, p, hp, hsub hX'⟩

/-- The index set of the pieces of depth `n`. -/
def stageIdx (P : List Bool → Set (List Step)) (n : ℕ) : Set (List Bool × List Step) :=
  {i | i.1.length = n ∧ i.2 ∈ P i.1}

theorem finite_stageIdx (hP : IsPathDesign P) (n : ℕ) : (stageIdx P n).Finite := by
  have h : ((⋃ e ∈ {e : List Bool | e.length = n}, (fun p : List Step => (e, p)) '' P e) :
      Set (List Bool × List Step)).Finite :=
    (finite_length_eq n).biUnion fun e _ => (hP.finite e).image _
  refine h.subset ?_
  rintro ⟨e, p⟩ ⟨h1, h2⟩
  exact mem_biUnion (show e ∈ {e : List Bool | e.length = n} from h1) ⟨p, h2, rfl⟩

theorem stage4_eq_biUnion (n : ℕ) : stage4 P n = ⋃ i ∈ stageIdx P n, piece4 i.1 i.2 := by
  ext X
  rw [mem_stage4]
  constructor
  · rintro ⟨e, he, p, hp, hX⟩
    exact mem_biUnion (show (e, p) ∈ stageIdx P n from ⟨he, hp⟩) hX
  · intro hX
    obtain ⟨i, hi, hX'⟩ := mem_iUnion₂.1 hX
    exact ⟨i.1, hi.1, i.2, hi.2, hX'⟩

theorem isCompact_stage4 (hP : IsPathDesign P) (n : ℕ) : IsCompact (stage4 P n) := by
  rw [stage4_eq_biUnion]
  exact (finite_stageIdx hP n).isCompact_biUnion fun i _ => isCompact_piece4 i.1 i.2

theorem component_stage4 (hP : IsPathDesign P) {e : List Bool} {p : List Step} (hp : p ∈ P e) {x : Ambient}
    (hx : x ∈ piece4 e p) : connectedComponentIn (stage4 P e.length) x ⊆ piece4 e p := by
  have hfin : Finite ↥(stageIdx P e.length) := (finite_stageIdx hP e.length).to_subtype
  let C : ↥(stageIdx P e.length) → Set Ambient := fun i => piece4 i.1.1 i.1.2
  have hC : ∀ i, IsClosed (C i) := fun i => (isCompact_piece4 i.1.1 i.1.2).isClosed
  have hd : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    refine piece4_disjoint hP (i.2.1.trans j.2.1.symm) i.2.2 j.2.2 ?_
    by_contra hcon
    have h1 : i.1.1 = j.1.1 := by
      by_contra h
      exact hcon (Or.inl h)
    have h2 : i.1.2 = j.1.2 := by
      by_contra h
      exact hcon (Or.inr h)
    exact hij (Subtype.ext (Prod.ext h1 h2))
  have hU : stage4 P e.length = ⋃ j, C j := by
    rw [stage4_eq_biUnion]
    ext X
    simp only [mem_iUnion, C]
    constructor
    · rintro ⟨i, hi, hX⟩
      exact ⟨⟨i, hi⟩, hX⟩
    · rintro ⟨i, hX⟩
      exact ⟨i.1, i.2, hX⟩
  rw [hU]
  exact connectedComponentIn_iUnion_subset hC hd (i := ⟨(e, p), ⟨rfl, hp⟩⟩) hx

end

/-- **The four-dimensional stages of a path design.** -/
theorem idealStages_holds : idealStagesTarget := by
  intro P hP
  refine ⟨fun e p => ⟨isCompact_piece4 e p, isConnected_piece4 e p⟩,
    fun e e' p p' hlen hp hp' hne => piece4_disjoint hP hlen hp hp' hne,
    fun e d p' hp' => piece4_concat_subset hP e d hp',
    fun n => stage4_succ_subset hP n,
    fun n => isCompact_stage4 hP n,
    fun e p hp x hx => component_stage4 hP hp hx,
    fun e p _ X hX => ⟨hX.1, closedGap_subset_cellN e hX.2⟩,
    fun n => finite_stageIdx hP n⟩

end Poincare4D.IdealDesign
