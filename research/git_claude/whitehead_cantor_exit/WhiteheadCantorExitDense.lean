import WhiteheadCantorExit

/-!
# Exit levels are dense in the Cantor set (input B of the Cantor sub-induction)

Freedman 1982, p. 408: "make `q+1θ` assume distinct constant values `∈ C.S.⁻` on the components … Finding the nearby
new values is possible since the Cantor set is a perfect set." With the quarter points of `WhiteheadCantorExit.lean`
(`72bbe652`):

* `abs_sub_le_of_mem_cell`: DS045's cell `cell w` has diameter `≤ (1/3)^|w|`;
* `exists_exitLevels_near`: for every `x ∈ cantorSet`, `δ > 0` and finite set `F` of already used values there is an
  injective sequence of exit levels (`cantorExitLevels`), all within `δ` of `x` and outside `F`.

Not claimed: the choice of the components, the descendant stages, or the sub-induction itself.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.CantorExit

open Set Metric Topology
open DS045CantorGapIntervals

theorem exists_cell_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) (n : ℕ) :
    ∃ w : List Bool, w.length = n ∧ x ∈ cell w :=
  exists_cell_of_mem_preCantorSet (Set.mem_iInter.1 hx n)

/-- A cell of depth `n` has diameter at most `(1/3)^n`. -/
theorem abs_sub_le_of_mem_cell {w : List Bool} {a b : ℝ} (ha : a ∈ cell w) (hb : b ∈ cell w) :
    |a - b| ≤ (1 / 3) ^ w.length := by
  obtain ⟨y, hy, rfl⟩ := ha
  obtain ⟨z, hz, rfl⟩ := hb
  have h3 : (0 : ℝ) < 3 ^ w.length := by positivity
  have e : wordMap w y - wordMap w z = (y - z) / 3 ^ w.length := by rw [wordMap_eq, wordMap_eq]; ring
  rw [e, abs_div, abs_of_pos h3, one_div_pow]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith [hy.2, hz.1], by linarith [hy.1, hz.2]⟩) h3.le

theorem quarterPoint_mem_cell (w u : List Bool) : wordMap (w ++ u) (1 / 4) ∈ cell w := by
  rw [wordMap_append]
  exact ⟨wordMap u (1 / 4), ⟨wordMap_nonneg (by norm_num) u, wordMap_le_one (by norm_num) u⟩, rfl⟩

/-- **Infinitely many distinct exit levels near every Cantor point**, avoiding any finite set of used values. -/
theorem exists_exitLevels_near {x : ℝ} (hx : x ∈ cantorSet) {δ : ℝ} (hδ : 0 < δ) (F : Finset ℝ) :
    ∃ y : ℕ → ℝ, Function.Injective y ∧ ∀ i, y i ∈ cantorExitLevels ∧ |y i - x| < δ ∧ y i ∉ F := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨w, hw, hxw⟩ := exists_cell_of_mem_cantorSet hx n
  set g : ℕ → ℝ := fun m => wordMap (w ++ List.replicate m false) (1 / 4) with hgdef
  have hg : Function.Injective g := by
    intro m m' h
    simp only [hgdef, wordMap_append, wordMap_replicate_false] at h
    have h' := (wordMap_strictMono w).injective h
    have : (1 / 3 : ℝ) ^ m = (1 / 3) ^ m' := by linarith
    exact pow_right_injective₀ (by norm_num) (by norm_num) this
  -- only finitely many `m` have `g m ∈ F`
  have hfin : (g ⁻¹' (F : Set ℝ)).Finite := Set.Finite.preimage hg.injOn F.finite_toSet
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨fun i => g (B + 1 + i), fun i j h => by simpa using hg h, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact quarterPoint_mem_cantorExitLevels _
  · calc |g (B + 1 + i) - x| ≤ (1 / 3) ^ w.length := abs_sub_le_of_mem_cell (quarterPoint_mem_cell w _) hxw
      _ = (1 / 3) ^ n := by rw [hw]
      _ < δ := hn
  · intro hF
    have := hB (show B + 1 + i ∈ g ⁻¹' (F : Set ℝ) from hF)
    omega

theorem finite_words_length_eq : ∀ m : ℕ, {v : List Bool | v.length = m}.Finite
  | 0 => (Set.finite_singleton ([] : List Bool)).subset fun v hv => by
      simpa [List.length_eq_zero_iff] using hv
  | m + 1 => (((finite_words_length_eq m).image (List.cons false)).union
      ((finite_words_length_eq m).image (List.cons true))).subset fun v hv => by
      cases v with
      | nil => simp at hv
      | cons b v =>
        change (b :: v).length = m + 1 at hv
        rw [List.length_cons, Nat.add_right_cancel_iff] at hv
        cases b
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩

theorem finite_words_length_lt : ∀ m : ℕ, {v : List Bool | v.length < m}.Finite
  | 0 => Set.finite_empty.subset fun v hv => by simp at hv
  | m + 1 => ((finite_words_length_lt m).union (finite_words_length_eq m)).subset fun v hv => by
      have : v.length < m ∨ v.length = m := by
        have h' : v.length < m + 1 := hv; omega
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr h

/-- The closed gaps of depth `< m` form a closed set (a finite union). -/
theorem isClosed_iUnion_closedGap_lt (m : ℕ) :
    IsClosed (⋃ v ∈ {v : List Bool | v.length < m}, closedGap v) :=
  (finite_words_length_lt m).isClosed_biUnion fun _ _ => isClosed_Icc

/-- **Gap-free neighbourhood**: an exit level has a ball meeting no closed gap of depth `< m`. Any level segment from it
of length `< δ` therefore avoids all boxes of depth `< m`. -/
theorem exists_ball_avoiding_gaps {x : ℝ} (hx : x ∈ cantorExitLevels) (m : ℕ) :
    ∃ δ > 0, ∀ y, |y - x| < δ → ∀ v : List Bool, v.length < m → y ∉ closedGap v := by
  have hxnot : x ∉ ⋃ v ∈ {v : List Bool | v.length < m}, closedGap v := by
    intro h
    obtain ⟨v, -, hv⟩ := Set.mem_iUnion₂.1 h
    exact hx.2 (Set.mem_iUnion.2 ⟨v, hv⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_iUnion_closedGap_lt m).isOpen_compl x hxnot
  refine ⟨δ, hδ, fun y hy v hv hyv => hball (Metric.mem_ball.2 (by rwa [Real.dist_eq])) ?_⟩
  exact Set.mem_iUnion₂.2 ⟨v, hv, hyv⟩

end Poincare4D.BingShrinking.Whitehead.CantorExit
