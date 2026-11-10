import IdealWhDisksTarget
import IdealStageShrink
import IdealDiskLimit

/-!
# Ideal design I5d: the elements of Wh, the disks and the holes (proof)

Proof of the frozen `idealWhDisksTarget`.

* `chain_step`: the pieces of consecutive depths through one point are nested, word and path.
* Heights: the padded cells of the chain have length `(6/5) (1/3)^n`.
* A height in a closed gap of `u`: the word of depth `|u|` of the chain is `u` (`cellN_disjoint_of_ne`), so the
  point lies in the closed hole of `(u, Q)`. Other disks miss that hole; the disk of `(u, Q)` meets it in its
  boundary longitude, at the height of the gap centre, which is in no padded cell of depth `|u| + 1`.
* At most one disk point: if the height is on the words of the chain at every depth, the element lies in a
  `limitSet` (`idealDiskLimit_holds`); otherwise the height lies in a closed gap.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT Ambient heightLift truncEdge)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre)
open DS045CantorGapIntervals (wordMap closedGap leftEndpoint rightEndpoint)
open Poincare4D.DigitPieceHeights (OnSide)

/-! ### Cells and gaps -/

theorem cellN_disjoint_of_ne {e e' : List Bool} (hlen : e.length = e'.length) (hne : e ≠ e') :
    Disjoint (cellN e) (cellN e') := by
  obtain ⟨c, a, b, t, t', rfl, rfl, hab⟩ := exists_first_diff e e' hlen hne
  have ht : t.length = t'.length := by
    simp only [List.length_append, List.length_cons] at hlen
    omega
  cases a <;> cases b
  · exact absurd rfl hab
  · exact cellN_disjoint_split c t t' ht
  · exact (cellN_disjoint_split c t' t ht.symm).symm
  · exact absurd rfl hab

theorem leftEndpoint_eq (u : List Bool) :
    leftEndpoint u = wordMap u 0 + 1 / 3 * (1 / 3 : ℝ) ^ u.length := wordMap_affine u (1 / 3)

theorem rightEndpoint_eq (u : List Bool) :
    rightEndpoint u = wordMap u 0 + 2 / 3 * (1 / 3 : ℝ) ^ u.length := wordMap_affine u (2 / 3)

/-- The padded cells of the two digits and the gap. -/
theorem gap_between (u : List Bool) :
    hiN (u ++ [false]) < gapCentre u ∧ gapCentre u < loN (u ++ [true]) ∧
      hiN (u ++ [false]) ≤ rightEndpoint u ∧ leftEndpoint u ≤ loN (u ++ [true]) := by
  have hδ : (0 : ℝ) < (1 / 3 : ℝ) ^ u.length := by positivity
  have hc : gapCentre u = (leftEndpoint u + rightEndpoint u) / 2 := rfl
  rw [hc, hiN_concat, loN_concat, leftEndpoint_eq, rightEndpoint_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem cell_length (e : List Bool) : hiN e - loN e = 6 / 5 * (1 / 3 : ℝ) ^ e.length := by
  rw [hiN_eq, loN_eq]
  ring

section

variable {P : List Bool → Set (List Step)}

/-! ### The chain of pieces through a point -/

theorem chain_step (hP : IsPathDesign P) {X : Ambient} {e e' : List Bool} {p p' : List Step} (hp : p ∈ P e)
    (hp' : p' ∈ P e') (hlen : e'.length = e.length + 1) (hX : X ∈ piece4 e p) (hX' : X ∈ piece4 e' p') :
    (∃ d : Bool, e' = e ++ [d]) ∧ p <+: p' := by
  obtain ⟨e₀, d, rfl⟩ : ∃ (e₀ : List Bool) (d : Bool), e' = e₀ ++ [d] := by
    rcases List.eq_nil_or_concat e' with h | ⟨e₀, d, h⟩
    · rw [h] at hlen
      simp at hlen
    · exact ⟨e₀, d, by rw [h, List.concat_eq_append]⟩
  obtain ⟨q, hq, r, -, rfl⟩ := hP.ext e₀ d p' hp'
  have hXq : X ∈ piece4 e₀ q := ⟨tube_append_subset q r hX'.1, cellN_concat_subset e₀ d hX'.2⟩
  have hl : e₀.length = e.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  have heq : e₀ = e ∧ q = p := by
    by_contra hcon
    have hne : e₀ ≠ e ∨ q ≠ p := by
      by_contra h2
      exact hcon ⟨by_contra fun h => h2 (Or.inl h), by_contra fun h => h2 (Or.inr h)⟩
    exact Set.disjoint_left.1 (piece4_disjoint hP hl hq hp hne) hXq hX
  obtain ⟨h1, h2⟩ := heq
  subst h1
  subst h2
  exact ⟨⟨d, rfl⟩, List.prefix_append _ _⟩

/-- The chain data of a point of all stages. -/
theorem exists_chain (hP : IsPathDesign P) {X X' : Ambient} (h : ∀ n : ℕ, SameStagePiece P n X X') :
    ∃ (E : ℕ → List Bool) (Q : ℕ → List Step), (∀ n, (E n).length = n) ∧ (∀ n, Q n ∈ P (E n)) ∧
      (∀ n, X ∈ piece4 (E n) (Q n)) ∧ (∀ n, X' ∈ piece4 (E n) (Q n)) ∧
      (∀ n, ∃ d : Bool, E (n + 1) = E n ++ [d]) ∧ (∀ n, Q n <+: Q (n + 1)) ∧
      ∀ m n, m ≤ n → E m <+: E n := by
  choose E Q hEl hQ hXp hX'p using h
  have hstep : ∀ n, (∃ d : Bool, E (n + 1) = E n ++ [d]) ∧ Q n <+: Q (n + 1) := fun n =>
    chain_step hP (hQ n) (hQ (n + 1)) (by rw [hEl, hEl]) (hXp n) (hXp (n + 1))
  refine ⟨E, Q, hEl, hQ, hXp, hX'p, fun n => (hstep n).1, fun n => (hstep n).2, ?_⟩
  intro m n hmn
  induction hmn with
  | refl => exact List.prefix_refl _
  | @step k _ ih =>
    obtain ⟨d, hd⟩ := (hstep k).1
    rw [hd]
    exact ih.trans (List.prefix_append _ _)

theorem same_height (hP : IsPathDesign P) {X X' : Ambient} (h : ∀ n : ℕ, SameStagePiece P n X X') :
    X.2.1 = X'.2.1 := by
  obtain ⟨E, Q, hEl, -, hXp, hX'p, -, -, -⟩ := exists_chain hP h
  by_contra hne
  have hpos : 0 < |X.2.1 - X'.2.1| / 2 := by
    have := abs_pos.2 (sub_ne_zero.2 hne)
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 3 : ℝ) < 1 by norm_num)
  have h1 : loN (E n) ≤ X.2.1 ∧ X.2.1 ≤ hiN (E n) := (hXp n).2
  have h2 : loN (E n) ≤ X'.2.1 ∧ X'.2.1 ≤ hiN (E n) := (hX'p n).2
  have h3 := cell_length (E n)
  rw [hEl] at h3
  have h4 : |X.2.1 - X'.2.1| ≤ hiN (E n) - loN (E n) := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith

/-- The word of the chain at the depth of a gap that contains the height. -/
theorem chain_word {X : Ambient} {e : List Bool} {p : List Step} (hX : X ∈ piece4 e p)
    {u : List Bool} (hlen : e.length = u.length) (hu : X.2.1 ∈ closedGap u) : e = u := by
  by_contra hne
  exact Set.disjoint_left.1 (cellN_disjoint_of_ne hlen hne) hX.2 (closedGap_subset_cellN u hu)

theorem closedHole_saturated (hP : IsPathDesign P) {X X' : Ambient} (h : ∀ n : ℕ, SameStagePiece P n X X')
    {u : List Bool} {q : List Step} (hq : q ∈ P u) (hX : X ∈ closedHole u q) : X' ∈ closedHole u q := by
  obtain ⟨e, p, hl, hp, hXp, hX'p⟩ := h u.length
  have he : e = u := chain_word hXp hl hX.2
  subst he
  have hpq : p = q := by
    by_contra hne
    exact Set.disjoint_left.1 (hP.disjoint_tubes hp hq hne) hXp.1 hX.1
  subst hpq
  refine ⟨hX'p.1, ?_⟩
  rw [← same_height hP h]
  exact hX.2

/-! ### The disks -/

variable {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}

theorem no_disk_at_gap (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {X : Ambient}
    (h : ∀ n : ℕ, SameStagePiece P n X X) {u : List Bool} (hu : X.2.1 ∈ closedGap u) :
    X ∉ ⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p) := by
  obtain ⟨E, Q, hEl, hQ, hXp, -, hstep, -, -⟩ := exists_chain hP h
  have hEu : E u.length = u := chain_word (hXp u.length) (hEl u.length) hu
  have hQu : Q u.length ∈ P u := by
    have := hQ u.length
    rw [hEu] at this
    exact this
  have hhole : X ∈ closedHole u (Q u.length) := by
    have := (hXp u.length).1
    exact ⟨this, hu⟩
  obtain ⟨hother, hown, -⟩ := idealDiskHoles_holds P hP hne ρ ε κ W θ hρ hF
  intro hXd
  obtain ⟨e, hXd'⟩ := mem_iUnion.1 hXd
  obtain ⟨p, hp, hXp'⟩ := mem_iUnion₂.1 hXd'
  by_cases hep : e = u ∧ p = Q u.length
  · obtain ⟨he, hpq⟩ := hep
    subst he
    subst hpq
    have hedge : X ∈ placedEdge (Q e.length) (θ e (Q e.length)) := by
      rw [← hown e (Q e.length) hp]
      exact ⟨hXp', hhole⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hedge
    have hheight : θ e (Q e.length) x = gapCentre e := (hF.2.1 e (Q e.length) hp).2.2.2.2.2.2.2.1 x hx
    obtain ⟨d, hd⟩ := hstep e.length
    have hcell : loN (E (e.length + 1)) ≤ θ e (Q e.length) x ∧ θ e (Q e.length) x ≤ hiN (E (e.length + 1)) :=
      (hXp (e.length + 1)).2
    rw [hd, hEu, hheight] at hcell
    obtain ⟨g1, g2, -, -⟩ := gap_between e
    cases d
    · linarith [hcell.2]
    · linarith [hcell.1]
  · have hne' : e ≠ u ∨ p ≠ Q u.length := by
      by_contra h2
      exact hep ⟨by_contra fun h => h2 (Or.inl h), by_contra fun h => h2 (Or.inr h)⟩
    exact Set.disjoint_left.1 (hother e p hp u (Q u.length) hQu hne') hXp' hhole

theorem one_disk_point (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {X X' : Ambient}
    (h : ∀ n : ℕ, SameStagePiece P n X X')
    (hXd : X ∈ ⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p))
    (hX'd : X' ∈ ⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p)) : X = X' := by
  have ht := same_height hP h
  obtain ⟨E, Q, hEl, hQ, hXp, hX'p, hstep, hQstep, hpre⟩ := exists_chain hP h
  by_cases hA : ∀ n, OnWord [] (E n) X.2.1
  · -- the element lies in a limit set
    have huniq : ∀ e : List Bool, OnWord [] e X.2.1 → e = E e.length := fun e he => by
      rcases onWord_comparable he (hA e.length) with h1 | h1
      · exact h1.eq_of_length (hEl e.length).symm
      · exact (h1.eq_of_length (hEl e.length)).symm
    have hsub := idealDiskLimit_holds P hP hne ρ ε κ W θ hρ hF X.2.1 (fun e => Q e.length)
      (fun n => ⟨E n, hEl n, hA n⟩)
      (fun e he => by
        have h1 := hQ e.length
        rw [← huniq e he] at h1
        exact h1)
      (fun e d _ => by
        show Q e.length <+: Q (e ++ [d]).length
        rw [List.length_append, List.length_singleton]
        exact hQstep e.length)
    exact hsub ⟨⟨rfl, fun e _ => (hXp e.length).1⟩, hXd⟩ ⟨⟨ht.symm, fun e _ => (hX'p e.length).1⟩, hX'd⟩
  · -- the height lies in a closed gap
    exfalso
    have hA' : ∃ n, ¬OnWord [] (E n) X.2.1 := by
      by_contra hcon
      exact hA fun n => by_contra fun hn => hcon ⟨n, hn⟩
    obtain ⟨n, hn⟩ := hA'
    have hex : ∃ (u : List Bool) (d : Bool), u ++ [d] <+: E n ∧ ¬OnSide u d X.2.1 := by
      by_contra hcon
      refine hn fun u d hud => ?_
      by_contra hside
      exact hcon ⟨u, d, hud, hside⟩
    obtain ⟨u, d, hud, hside⟩ := hex
    have hle : u.length + 1 ≤ n := by
      have := hud.length_le
      rw [hEl, List.length_append, List.length_singleton] at this
      exact this
    have hEq : E (u.length + 1) = u ++ [d] := by
      have h1 : E (u.length + 1) <+: u ++ [d] :=
        List.prefix_of_prefix_length_le (hpre _ _ hle) hud (by rw [hEl, List.length_append, List.length_singleton])
      exact h1.eq_of_length (by rw [hEl, List.length_append, List.length_singleton])
    have hcell : loN (u ++ [d]) ≤ X.2.1 ∧ X.2.1 ≤ hiN (u ++ [d]) := by
      have := (hXp (u.length + 1)).2
      rw [hEq] at this
      exact this
    obtain ⟨-, -, g3, g4⟩ := gap_between u
    have hgap : X.2.1 ∈ closedGap u := by
      cases d
      · have h1 : ¬(X.2.1 < leftEndpoint u) := by simpa [OnSide] using hside
        exact ⟨not_lt.1 h1, hcell.2.trans g3⟩
      · have h1 : ¬(rightEndpoint u < X.2.1) := by simpa [OnSide] using hside
        exact ⟨g4.trans hcell.1, not_lt.1 h1⟩
    exact no_disk_at_gap hP hne hρ hF (fun k => ⟨E k, Q k, hEl k, hQ k, hXp k, hXp k⟩) hgap hXd

end

/-- **The elements of Wh, the disks and the holes.** -/
theorem idealWhDisks_holds : idealWhDisksTarget := by
  intro P hP
  refine ⟨fun X X' h => same_height hP h, fun X X' h u q hq hX => closedHole_saturated hP h hq hX, ?_⟩
  intro hne ρ ε κ W θ hρ hF
  exact ⟨fun X h u hu => no_disk_at_gap hP hne hρ hF h hu,
    fun X X' h hXd hX'd => one_disk_point hP hne hρ hF h hXd hX'd⟩

end Poincare4D.IdealDesign
