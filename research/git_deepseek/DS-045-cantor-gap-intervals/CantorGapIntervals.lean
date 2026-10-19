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


/-! ### Interval images and the level-one pre-Cantor set -/

theorem image_div_three_Icc :
    (fun x : ℝ => x / 3) '' Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 3) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro hy
    refine ⟨3 * y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    ring

theorem image_two_add_div_three_Icc :
    (fun x : ℝ => (2 + x) / 3) '' Set.Icc (0 : ℝ) 1 = Set.Icc (2 / 3) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro hy
    refine ⟨3 * y - 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    ring

theorem preCantorSet_one :
    preCantorSet 1 = Set.Icc (0 : ℝ) (1 / 3) ∪ Set.Icc (2 / 3) 1 := by
  have h := preCantorSet_succ 0
  simpa [image_div_three_Icc, image_two_add_div_three_Icc] using h

/-! ### Cells: the ambient intervals indexed by words -/

noncomputable def cell (w : List Bool) : Set ℝ := wordMap w '' Set.Icc (0 : ℝ) 1

theorem cell_nil : cell [] = Set.Icc (0 : ℝ) 1 := by
  unfold cell
  rw [show wordMap ([] : List Bool) = id from rfl]
  exact Set.image_id _

theorem cell_append (u v : List Bool) : cell (u ++ v) = wordMap u '' cell v := by
  unfold cell
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨wordMap v y, ⟨y, hy, rfl⟩, (wordMap_append u v y).symm⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, wordMap_append u v y⟩

theorem cell_single_false : cell [false] = Set.Icc (0 : ℝ) (1 / 3) := by
  unfold cell
  have h : wordMap [false] = fun x : ℝ => x / 3 := by
    funext x
    simp [wordMap]
  rw [h, image_div_three_Icc]

theorem cell_single_true : cell [true] = Set.Icc (2 / 3 : ℝ) 1 := by
  unfold cell
  have h : wordMap [true] = fun x : ℝ => (2 + x) / 3 := by
    funext x
    simp [wordMap]
  rw [h, image_two_add_div_three_Icc]

theorem cell_cons (b : Bool) (w : List Bool) :
    cell (b :: w) = (fun y : ℝ => ((if b then (2 : ℝ) else 0) + y) / 3) '' cell w := by
  unfold cell
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨wordMap w y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem cell_subset_preCantorSet (w : List Bool) : cell w ⊆ preCantorSet w.length := by
  induction w with
  | nil =>
    rw [cell_nil]
    simp
  | cons b w ih =>
    rw [cell_cons, List.length_cons, preCantorSet_succ]
    cases b
    · rintro x ⟨y, hy, rfl⟩
      left
      exact ⟨y, ih hy, by norm_num⟩
    · rintro x ⟨y, hy, rfl⟩
      right
      exact ⟨y, ih hy, by norm_num⟩

theorem exists_cell_of_mem_preCantorSet {n : ℕ} {x : ℝ} (h : x ∈ preCantorSet n) :
    ∃ w : List Bool, w.length = n ∧ x ∈ cell w := by
  induction n generalizing x with
  | zero =>
    exact ⟨[], rfl, by rw [cell_nil]; simpa using h⟩
  | succ n ih =>
    rw [preCantorSet_succ] at h
    rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨w, hw, hxw⟩ := ih hy
      refine ⟨false :: w, by simp [hw], ?_⟩
      rw [cell_cons]
      exact ⟨y, hxw, by simp⟩
    · obtain ⟨w, hw, hxw⟩ := ih hy
      refine ⟨true :: w, by simp [hw], ?_⟩
      rw [cell_cons]
      exact ⟨y, hxw, by simp⟩

/-! ### Members of the open gaps are outside the Cantor set -/

theorem openGap_subset_wordMap_image (w : List Bool) :
    openGap w ⊆ wordMap w '' Set.Ioo (1 / 3) (2 / 3) := by
  intro x hx
  have hxL : wordMap w (1 / 3) < x := hx.1
  have hxR : x < wordMap w (2 / 3) := hx.2
  refine ⟨x * 3 ^ w.length - wordShift w, ⟨?_, ?_⟩, ?_⟩
  · have ht : wordMap w (x * 3 ^ w.length - wordShift w) = x := by
      rw [wordMap_eq]
      have hp : (0 : ℝ) < 3 ^ w.length := by positivity
      field_simp
      ring
    by_contra h
    push_neg at h
    have := wordMap_mono w h
    rw [ht] at this
    linarith
  · have ht : wordMap w (x * 3 ^ w.length - wordShift w) = x := by
      rw [wordMap_eq]
      have hp : (0 : ℝ) < 3 ^ w.length := by positivity
      field_simp
      ring
    by_contra h
    push_neg at h
    have := wordMap_mono w h
    rw [ht] at this
    linarith
  · rw [wordMap_eq]
    have hp : (0 : ℝ) < 3 ^ w.length := by positivity
    field_simp
    ring

theorem openGap_subset_Icc (w : List Bool) : openGap w ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  exact ⟨by linarith [(zero_lt_leftEndpoint w), hx.1],
    by linarith [(rightEndpoint_lt_one w), hx.2]⟩

theorem notMem_preCantorSet_of_mem_wordMap_gap :
    ∀ (w : List Bool) {x : ℝ}, x ∈ wordMap w '' Set.Ioo (1 / 3) (2 / 3) →
      x ∉ preCantorSet (w.length + 1)
  | [], x, hx => by
    obtain ⟨t, ht, htx⟩ := hx
    have hx' : x = t := by rw [← htx]; rfl
    rw [hx']
    show t ∉ preCantorSet 1
    rw [preCantorSet_one]
    rintro (h | h)
    · exact absurd h.2 (not_le.mpr ht.1)
    · exact absurd h.1 (not_le.mpr ht.2)
  | b :: w, x, hx => by
    obtain ⟨t, ht, htx⟩ := hx
    have hy : wordMap w t ∈ Set.Icc (0 : ℝ) 1 :=
      wordMap_mem_Icc ⟨le_trans (by norm_num) (le_of_lt ht.1),
        le_trans (le_of_lt ht.2) (by norm_num)⟩ w
    have ih : wordMap w t ∉ preCantorSet (w.length + 1) :=
      notMem_preCantorSet_of_mem_wordMap_gap w ⟨t, ht, rfl⟩
    have hxform : x = ((if b then (2 : ℝ) else 0) + wordMap w t) / 3 := by
      rw [← htx]
      rfl
    rw [hxform, List.length_cons, preCantorSet_succ]
    rintro (⟨z, hz, hze⟩ | ⟨z, hz, hze⟩)
    · have hz' : z = (if b then (2 : ℝ) else 0) + wordMap w t := by nlinarith [hze]
      cases b
      · have hz2 : z = wordMap w t := by
          simp only [Bool.false_eq_true, if_false, zero_add] at hz'
          linarith
        exact ih (by rw [← hz2]; exact hz)
      · have hz1 := preCantorSet_subset_unitInterval hz
        simp only [if_true] at hz'
        linarith [hz1.2, hy.1, hz']
    · have hz' : z = (if b then (2 : ℝ) else 0) + wordMap w t - 2 := by nlinarith [hze]
      cases b
      · have hz1 := preCantorSet_subset_unitInterval hz
        simp only [Bool.false_eq_true, if_false, zero_add] at hz'
        linarith [hz1.1, hy.2, hz']
      · have hz2 : z = wordMap w t := by
          simp only [if_true] at hz'
          linarith
        exact ih (by rw [← hz2]; exact hz)

theorem notMem_cantorSet_of_mem_openGap {w : List Bool} {x : ℝ} (hx : x ∈ openGap w) :
    x ∉ cantorSet := by
  obtain ⟨t, ht, htx⟩ := openGap_subset_wordMap_image w hx
  have hpre : x ∉ preCantorSet (w.length + 1) := by
    rw [← htx]
    exact notMem_preCantorSet_of_mem_wordMap_gap w ⟨t, ht, rfl⟩
  intro hc
  rw [cantorSet] at hc
  exact hpre (Set.mem_iInter.mp hc _)

theorem exists_openGap_of_mem_compl {x : ℝ} (hx1 : x ∈ Set.Icc (0 : ℝ) 1)
    (hx2 : x ∉ cantorSet) :
    ∃ w : List Bool, x ∈ openGap w := by
  classical
  have hex : ∃ n, x ∉ preCantorSet n := by
    by_contra h
    push_neg at h
    exact hx2 (by rw [cantorSet]; exact Set.mem_iInter.mpr h)
  let n := Nat.find hex
  have hn : x ∉ preCantorSet n := Nat.find_spec hex
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hn
      exact absurd (by simpa using hx1) hn
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hm] at hn
  have hmem : x ∈ preCantorSet m := by
    by_contra hc
    exact Nat.find_min hex (by omega) hc
  obtain ⟨w, hw, hxc⟩ := exists_cell_of_mem_preCantorSet hmem
  obtain ⟨t, ht, htx⟩ := hxc
  -- the two children of `w` are level `m+1 = n` cells
  have hchildF : x ∉ cell (w ++ [false]) := by
    intro h
    exact hn (by
      have := cell_subset_preCantorSet (w ++ [false]) h
      rwa [List.length_append, hw, List.length_singleton] at this)
  have hchildT : x ∉ cell (w ++ [true]) := by
    intro h
    exact hn (by
      have := cell_subset_preCantorSet (w ++ [true]) h
      rwa [List.length_append, hw, List.length_singleton] at this)
  have htgt : 1 / 3 < t := by
    by_contra h
    push_neg at h
    apply hchildF
    rw [cell_append, cell_single_false]
    exact ⟨t, ⟨ht.1, h⟩, htx⟩
  have htlt : t < 2 / 3 := by
    by_contra h
    push_neg at h
    apply hchildT
    rw [cell_append, cell_single_true]
    exact ⟨t, ⟨h, ht.2⟩, htx⟩
  refine ⟨w, ?_, ?_⟩
  · rw [← htx]
    exact wordMap_strictMono w htgt
  · rw [← htx]
    exact wordMap_strictMono w htlt

theorem iUnion_openGap :
    (⋃ w : List Bool, openGap w) = Set.Icc (0 : ℝ) 1 \ cantorSet := by
  ext x
  constructor
  · intro hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨w, hw⟩ := hx
    exact ⟨openGap_subset_Icc w hw, notMem_cantorSet_of_mem_openGap hw⟩
  · rintro ⟨hx1, hx2⟩
    obtain ⟨w, hw⟩ := exists_openGap_of_mem_compl hx1 hx2
    exact Set.mem_iUnion.mpr ⟨w, hw⟩

/-! ### Group 5: finitely many large closed gaps -/

theorem diam_Icc_real {a b : ℝ} (hab : a ≤ b) : Metric.diam (Set.Icc a b) = b - a := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by linarith)
    intro x hx y hy
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · have hbdd : Bornology.IsBounded (Set.Icc a b) := by
      rw [Metric.isBounded_iff]
      exact ⟨b - a, fun x hx y hy => by
        rw [Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]⟩
    have h := Metric.dist_le_diam_of_mem hbdd (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ b - a)] at h
    exact h

theorem closedGap_diam (w : List Bool) :
    Metric.diam (closedGap w) = (1 / 3 : ℝ) ^ (w.length + 1) := by
  unfold closedGap
  rw [diam_Icc_real (le_of_lt (leftEndpoint_lt_rightEndpoint w)), gap_width]

theorem finite_length_eq (n : ℕ) : {w : List Bool | w.length = n}.Finite := by
  induction n with
  | zero =>
    have h : {w : List Bool | w.length = 0} = {[]} := by
      ext w
      simp
    rw [h]
    exact Set.finite_singleton _
  | succ n ih =>
    have h : {w : List Bool | w.length = n + 1} =
        (fun v => false :: v) '' {w : List Bool | w.length = n} ∪
          (fun v => true :: v) '' {w : List Bool | w.length = n} := by
      ext w
      constructor
      · intro hw
        cases w with
        | nil => simp at hw
        | cons b v =>
          have hv : v.length = n := by simpa using hw
          cases b
          · exact Or.inl ⟨v, hv, rfl⟩
          · exact Or.inr ⟨v, hv, rfl⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;>
          (simp only [Set.mem_setOf_eq] at hv; simp [hv])
    rw [h]
    exact (ih.image _).union (ih.image _)

theorem finite_length_le (N : ℕ) : {w : List Bool | w.length ≤ N}.Finite := by
  have h : {w : List Bool | w.length ≤ N} =
      ⋃ n ∈ Finset.range (N + 1), {w : List Bool | w.length = n} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro hw
      exact ⟨w.length, by omega, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      omega
  rw [h]
  exact Set.Finite.biUnion (Finset.finite_toSet _) (fun n _ => finite_length_eq n)

theorem finite_large_closedGap (ε : ℝ) (hε : 0 < ε) :
    {w : List Bool | ε ≤ Metric.diam (closedGap w)}.Finite := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
  refine (finite_length_le N).subset ?_
  intro w hw
  simp only [Set.mem_setOf_eq] at hw ⊢
  rw [closedGap_diam] at hw
  by_contra h
  push_neg at h
  have hNat : (3 : ℕ) ^ N ≤ (3 : ℕ) ^ (w.length + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hR : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ (w.length + 1) := by
    exact_mod_cast hNat
  have hle : (1 / 3 : ℝ) ^ (w.length + 1) ≤ (1 / 3) ^ N := by
    rw [one_div_pow, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hR
  linarith

end DS045CantorGapIntervals
#print axioms DS045CantorGapIntervals.leftEndpoint_lt_rightEndpoint
#print axioms DS045CantorGapIntervals.gap_width
#print axioms DS045CantorGapIntervals.leftEndpoint_mem_cantorSet
#print axioms DS045CantorGapIntervals.rightEndpoint_mem_cantorSet
#print axioms DS045CantorGapIntervals.closedGap_pairwise_disjoint
#print axioms DS045CantorGapIntervals.iUnion_openGap
#print axioms DS045CantorGapIntervals.finite_large_closedGap
