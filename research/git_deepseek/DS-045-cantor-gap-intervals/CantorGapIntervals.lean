import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set
namespace DS045CantorGapIntervals

/-- The ternary substitution of a finite Boolean word, first letter outermost. -/
noncomputable def wordMap : List Bool → ℝ → ℝ
  | [], x => x
  | b :: w, x => ((if b then (2 : ℝ) else 0) + wordMap w x) / 3

noncomputable def leftEndpoint (w : List Bool) : ℝ := wordMap w (1 / 3)
noncomputable def rightEndpoint (w : List Bool) : ℝ := wordMap w (2 / 3)
noncomputable def openGap (w : List Bool) : Set ℝ :=
  Set.Ioo (leftEndpoint w) (rightEndpoint w)
noncomputable def closedGap (w : List Bool) : Set ℝ :=
  Set.Icc (leftEndpoint w) (rightEndpoint w)

/-- The accumulated ternary shift of a word. -/
noncomputable def wordShift : List Bool → ℝ
  | [] => 0
  | b :: w => (if b then (2 : ℝ) else 0) * 3 ^ w.length + wordShift w

theorem wordShift_nil : wordShift [] = 0 := rfl

theorem wordShift_cons (b : Bool) (w : List Bool) :
    wordShift (b :: w) = (if b then (2 : ℝ) else 0) * 3 ^ w.length + wordShift w := rfl

/-- Closed form of the substitution: an affine map with slope `3⁻¹ ^ length`. -/
theorem wordMap_eq (w : List Bool) (x : ℝ) :
    wordMap w x = (wordShift w + x) / 3 ^ w.length := by
  induction w with
  | nil => simp [wordMap, wordShift]
  | cons b w ih =>
    rw [wordMap, ih, wordShift_cons, List.length_cons, pow_succ]
    field_simp
    ring

theorem wordMap_strictMono (w : List Bool) : StrictMono (wordMap w) := by
  intro x y hxy
  rw [wordMap_eq, wordMap_eq]
  have hpos : (0 : ℝ) < 3 ^ w.length := by positivity
  gcongr

theorem wordMap_mono (w : List Bool) : Monotone (wordMap w) :=
  (wordMap_strictMono w).monotone

/-! ### Group 1: strictness and the exact width -/

theorem leftEndpoint_lt_rightEndpoint (w : List Bool) :
    leftEndpoint w < rightEndpoint w := by
  unfold leftEndpoint rightEndpoint
  exact wordMap_strictMono w (by norm_num)

theorem gap_width (w : List Bool) :
    rightEndpoint w - leftEndpoint w = (1 / 3 : ℝ) ^ (w.length + 1) := by
  unfold leftEndpoint rightEndpoint
  rw [wordMap_eq, wordMap_eq]
  have hpos : (0 : ℝ) < 3 ^ w.length := by positivity
  rw [← sub_div]
  have hnum : (wordShift w + 2 / 3) - (wordShift w + 1 / 3) = 1 / 3 := by ring
  rw [hnum]
  rw [one_div_pow, pow_succ]
  field_simp

/-! ### Group 2: the endpoints lie in the Cantor set -/

theorem zero_mem_cantorSet : (0 : ℝ) ∈ cantorSet := by
  rw [cantorSet, Set.mem_iInter]
  intro n
  induction n with
  | zero => rw [preCantorSet_zero]; norm_num
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inl ⟨0, ih, by norm_num⟩

theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  rw [cantorSet, Set.mem_iInter]
  intro n
  induction n with
  | zero => rw [preCantorSet_zero]; norm_num
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

theorem div_three_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    x / 3 ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inl ⟨x, hx, rfl⟩

theorem two_add_div_three_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    (2 + x) / 3 ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inr ⟨x, hx, rfl⟩

theorem one_third_mem_cantorSet : (1 / 3 : ℝ) ∈ cantorSet := by
  have h := div_three_mem_cantorSet one_mem_cantorSet
  simpa using h

theorem two_thirds_mem_cantorSet : (2 / 3 : ℝ) ∈ cantorSet := by
  have h := two_add_div_three_mem_cantorSet zero_mem_cantorSet
  simpa using h

theorem wordMap_mem_cantorSet : ∀ (w : List Bool) {x : ℝ}, x ∈ cantorSet →
    wordMap w x ∈ cantorSet
  | [], x, hx => hx
  | b :: w, x, hx => by
    have h := wordMap_mem_cantorSet w hx
    cases b
    · simpa [wordMap] using div_three_mem_cantorSet h
    · simpa [wordMap] using two_add_div_three_mem_cantorSet h

theorem leftEndpoint_mem_cantorSet (w : List Bool) :
    leftEndpoint w ∈ cantorSet :=
  wordMap_mem_cantorSet w one_third_mem_cantorSet

theorem rightEndpoint_mem_cantorSet (w : List Bool) :
    rightEndpoint w ∈ cantorSet :=
  wordMap_mem_cantorSet w two_thirds_mem_cantorSet

/-! ### Elementary bounds and the word recursion -/

theorem wordMap_append (u v : List Bool) (x : ℝ) :
    wordMap (u ++ v) x = wordMap u (wordMap v x) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [List.cons_append, wordMap, ih]

theorem wordMap_le_one {x : ℝ} (hx : x ≤ 1) (w : List Bool) : wordMap w x ≤ 1 := by
  induction w with
  | nil => simpa [wordMap] using hx
  | cons b w ih =>
    have hb : (if b then (2 : ℝ) else 0) ≤ 2 := by cases b <;> norm_num
    rw [wordMap]
    have : ((if b then (2 : ℝ) else 0) + wordMap w x) / 3 ≤ (2 + 1) / 3 := by
      gcongr
    linarith

theorem wordMap_nonneg {x : ℝ} (hx : 0 ≤ x) (w : List Bool) : 0 ≤ wordMap w x := by
  induction w with
  | nil => simpa [wordMap] using hx
  | cons b w ih =>
    have hb : (0 : ℝ) ≤ (if b then (2 : ℝ) else 0) := by cases b <;> norm_num
    rw [wordMap]
    positivity

theorem wordMap_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (w : List Bool) :
    wordMap w x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨wordMap_nonneg hx.1 w, wordMap_le_one hx.2 w⟩

theorem wordShift_nonneg (w : List Bool) : 0 ≤ wordShift w := by
  induction w with
  | nil => simp [wordShift]
  | cons b w ih =>
    rw [wordShift_cons]
    have hb : (0 : ℝ) ≤ (if b then (2 : ℝ) else 0) := by cases b <;> norm_num
    have hp : (0 : ℝ) ≤ 3 ^ w.length := by positivity
    nlinarith

theorem wordShift_le (w : List Bool) : wordShift w ≤ 3 ^ w.length - 1 := by
  induction w with
  | nil => simp [wordShift]
  | cons b w ih =>
    rw [wordShift_cons, List.length_cons, pow_succ]
    have hb : (if b then (2 : ℝ) else 0) ≤ 2 := by cases b <;> norm_num
    have hp : (0 : ℝ) < 3 ^ w.length := by positivity
    nlinarith

theorem zero_lt_leftEndpoint (w : List Bool) : 0 < leftEndpoint w := by
  unfold leftEndpoint
  rw [wordMap_eq]
  have hp : (0 : ℝ) < 3 ^ w.length := by positivity
  have hs := wordShift_nonneg w
  positivity

theorem rightEndpoint_lt_one (w : List Bool) : rightEndpoint w < 1 := by
  unfold rightEndpoint
  rw [wordMap_eq]
  have hp : (0 : ℝ) < 3 ^ w.length := by positivity
  have hs := wordShift_le w
  rw [div_lt_one hp]
  linarith

theorem leftEndpoint_nil : leftEndpoint [] = 1 / 3 := by simp [leftEndpoint, wordMap]

theorem rightEndpoint_nil : rightEndpoint [] = 2 / 3 := by simp [rightEndpoint, wordMap]

theorem leftEndpoint_false (w : List Bool) : leftEndpoint (false :: w) = leftEndpoint w / 3 := by
  simp [leftEndpoint, wordMap]

theorem rightEndpoint_false (w : List Bool) : rightEndpoint (false :: w) = rightEndpoint w / 3 := by
  simp [rightEndpoint, wordMap]

theorem leftEndpoint_true (w : List Bool) :
    leftEndpoint (true :: w) = (2 + leftEndpoint w) / 3 := by
  simp [leftEndpoint, wordMap]

theorem rightEndpoint_true (w : List Bool) :
    rightEndpoint (true :: w) = (2 + rightEndpoint w) / 3 := by
  simp [rightEndpoint, wordMap]

/-! ### Group 3: all closed gaps are pairwise disjoint -/

/-- Two distinct words have strictly separated closed gaps. -/
theorem endpoints_separated : ∀ (w v : List Bool), w ≠ v →
    rightEndpoint w < leftEndpoint v ∨ rightEndpoint v < leftEndpoint w
  | [], [], h => absurd rfl h
  | [], b :: v, _ => by
    cases b
    · right
      rw [rightEndpoint_false, leftEndpoint_nil]
      have hR := rightEndpoint_lt_one v
      linarith
    · left
      rw [rightEndpoint_nil, leftEndpoint_true]
      have hL := zero_lt_leftEndpoint v
      linarith
  | b :: w, [], _ => by
    cases b
    · left
      rw [rightEndpoint_false, leftEndpoint_nil]
      have hR := rightEndpoint_lt_one w
      linarith
    · right
      rw [rightEndpoint_nil, leftEndpoint_true]
      have hL := zero_lt_leftEndpoint w
      linarith
  | false :: w, false :: v, h => by
    have hwv : w ≠ v := fun he => h (by rw [he])
    have ih := endpoints_separated w v hwv
    cases ih with
    | inl hlt =>
      left
      rw [rightEndpoint_false, leftEndpoint_false]
      linarith
    | inr hlt =>
      right
      rw [rightEndpoint_false, leftEndpoint_false]
      linarith
  | true :: w, true :: v, h => by
    have hwv : w ≠ v := fun he => h (by rw [he])
    have ih := endpoints_separated w v hwv
    cases ih with
    | inl hlt =>
      left
      rw [rightEndpoint_true, leftEndpoint_true]
      linarith
    | inr hlt =>
      right
      rw [rightEndpoint_true, leftEndpoint_true]
      linarith
  | false :: w, true :: v, _ => by
    left
    rw [rightEndpoint_false, leftEndpoint_true]
    have hR := rightEndpoint_lt_one w
    have hL := zero_lt_leftEndpoint v
    linarith
  | true :: w, false :: v, _ => by
    right
    rw [rightEndpoint_false, leftEndpoint_true]
    have hL := zero_lt_leftEndpoint w
    have hR := rightEndpoint_lt_one v
    linarith

theorem closedGap_pairwise_disjoint :
    Pairwise fun w v : List Bool => Disjoint (closedGap w) (closedGap v) := by
  rw [Pairwise]
  intro w v hne
  rw [Set.disjoint_left]
  intro x hx hxv
  have hx' : leftEndpoint w ≤ x ∧ x ≤ rightEndpoint w := hx
  have hxv' : leftEndpoint v ≤ x ∧ x ≤ rightEndpoint v := hxv
  rcases endpoints_separated w v hne with hlt | hlt
  · linarith [hx'.2, hxv'.1]
  · linarith [hxv'.2, hx'.1]

end DS045CantorGapIntervals
#print axioms DS045CantorGapIntervals.leftEndpoint_lt_rightEndpoint
#print axioms DS045CantorGapIntervals.gap_width
#print axioms DS045CantorGapIntervals.leftEndpoint_mem_cantorSet
#print axioms DS045CantorGapIntervals.rightEndpoint_mem_cantorSet
#print axioms DS045CantorGapIntervals.closedGap_pairwise_disjoint
