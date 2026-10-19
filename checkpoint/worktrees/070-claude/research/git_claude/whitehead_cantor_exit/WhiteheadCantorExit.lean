import CantorGapIntervals
import WhiteheadSpanningDiskBoxHeight

/-!
# Actual Cantor exits for the original clasp disk (CL-WHITEHEAD-CANTOR-EXIT)

Freedman 1982, p. 408, (b), (c) and "To miss … it is only necessary to make sure that `θ` lifts to C.S.⁻ level":
the hatched disks must be lifted to radial levels in the endpoint-deleted Cantor set. With DS045's literal
middle-third gaps (`CantorGapIntervals.lean`, `bca4b268`) this file proves:

* `quarterPoint_mem_cantorExitLevels`: every point `wordMap u (1/4)` lies in
  `cantorExitLevels = (cantorSet ∩ Ioo 0 1) \ ⋃ closedGap`. It is not in an open gap because it lies in
  `cantorSet`; it is not a gap endpoint by parity: the numerator of `(4 S_u + 1)/(4·3^a)` is odd, every endpoint is
  `(3 S_w + c)/3^(b+1)`;
* `exists_symmetric_cantor_exits` (root's `SymmetricExitGoal`): for every gap `v` and `ε > 0`, both
  `leftEndpoint v - η` and `rightEndpoint v + η` are exit levels for some `0 < η < ε`, `η <` the gap width;
  explicitly `η = (1/3)^n / 4 / 3^(|v|+1)` with exits `wordMap (v ++ false :: replicate n true ++ [true]) (1/4)` and
  `wordMap (v ++ true :: replicate n false) (1/4)`;
* `spanBox_gapCentre` (root's `OriginalBoxGoal`): the box at the gap's centre and half-width is the original tube
  times the closed gap;
* `exists_cantor_box_avoiding_disk` (root's `InstantiatedDiskGoal`): for `W = gapHalfWidth v + η`, the existing box
  height (`WhiteheadSpanningDiskBoxHeight.lean`, `9fb2875a`) at base level `gapCentre v` puts both hatched disks at
  actual exit levels, and the lifted truncated disk meets the tube over ALL closed Cantor gaps exactly in its
  boundary (`closedGapTube`).

`closedGapTube R` has not been identified with the actual descendant/ramified boxes; the sub-induction, the uniform
limit, multi-disk disjointness, local flatness of limits, the §8 pair, DET and the original theorem are not claimed.
The printed p.408 value `±½((1/3)^(k+1) + r')` is NOT substituted (handoff 07, note 2b): the exit memberships are
proved directly for the chosen `W`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.CantorExit

open Set Metric Topology
open DS045CantorGapIntervals
open Poincare4D.BingShrinking.Whitehead

/-! ### Root's definitions (verbatim from `TypeSmoke.lean`, namespace renamed) -/

def cantorExitLevels : Set ℝ := (cantorSet ∩ Ioo 0 1) \ (⋃ v : List Bool, closedGap v)
def gapCentre (v : List Bool) : ℝ := (leftEndpoint v + rightEndpoint v) / 2
def gapHalfWidth (v : List Bool) : ℝ := (rightEndpoint v - leftEndpoint v) / 2
def closedGapTube (R : ℝ) : Set Ambient :=
  {x | (x.1, x.2.2) ∈ spanClosedTube R ∧ x.2.1 ∈ ⋃ v : List Bool, closedGap v}

def SymmetricExitGoal : Prop := ∀ (v : List Bool) (ε : ℝ), 0 < ε →
  ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < rightEndpoint v - leftEndpoint v ∧
    leftEndpoint v - η ∈ cantorExitLevels ∧
    rightEndpoint v + η ∈ cantorExitLevels

def OriginalBoxGoal : Prop := ∀ (R : ℝ) (v : List Bool),
  spanBox R (gapCentre v) (gapHalfWidth v) =
    {x | (x.1, x.2.2) ∈ spanClosedTube R ∧ x.2.1 ∈ closedGap v}

def InstantiatedDiskGoal : Prop := ∀ (v : List Bool) (R ε : ℝ),
  0 < R → R ≤ 2 → 0 < ε → ∃ W : ℝ,
    gapHalfWidth v < W ∧ W < gapHalfWidth v + ε ∧
    gapCentre v - W ∈ cantorExitLevels ∧ gapCentre v + W ∈ cantorExitLevels ∧
    Continuous (boxHeight W) ∧
    (∀ p ∈ truncEdge R, boxHeight W p = 0) ∧
    (∀ p ∈ spanHatchLow R, boxHeight W p = -W) ∧
    (∀ p ∈ spanHatchHigh R, boxHeight W p = W) ∧
    (∀ p, |boxHeight W p| ≤ W) ∧
    IsClosedEmbedding (fun p : truncDisk R => boxLift W (gapCentre v) p) ∧
    Nonempty (closedBall (0 : ℂ) 1 ≃ₜ boxLift W (gapCentre v) '' truncDisk R) ∧
    boxLift W (gapCentre v) '' truncDisk R ∩ closedGapTube R =
      boxLift W (gapCentre v) '' truncEdge R ∧
    Disjoint (boxLift W (gapCentre v) '' truncDisk R)
      (spanOpenBox R (gapCentre v) (gapHalfWidth v))

/-! ### Integrality of the ternary shift -/

theorem exists_wordShift_eq_nat (w : List Bool) : ∃ n : ℕ, wordShift w = n := by
  induction w with
  | nil => exact ⟨0, by simp [wordShift]⟩
  | cons b w ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨(if b then 2 else 0) * 3 ^ w.length + n, ?_⟩
    rw [wordShift_cons, hn]
    cases b <;> simp

/-! ### Quarter points are never gap endpoints (parity) -/

/-- `wordMap u (1/4) ≠ wordMap w (c/3)` for every natural `c`: after clearing denominators the left side has an odd
numerator and the right side an even one. -/
theorem quarterPoint_ne (u w : List Bool) (c : ℕ) :
    wordMap u (1 / 4) ≠ wordMap w ((c : ℝ) / 3) := by
  intro h
  obtain ⟨m, hm⟩ := exists_wordShift_eq_nat u
  obtain ⟨n, hn⟩ := exists_wordShift_eq_nat w
  rw [wordMap_eq, wordMap_eq, hm, hn, div_eq_div_iff (by positivity) (by positivity)] at h
  have hreal : ((4 * m + 1) * 3 ^ (w.length + 1) : ℝ) = 4 * (3 ^ u.length * (3 * n + c)) := by
    rw [pow_succ]
    linear_combination 12 * h
  have hnat : (4 * m + 1) * 3 ^ (w.length + 1) = 4 * (3 ^ u.length * (3 * n + c)) := by exact_mod_cast hreal
  have hodd : Odd ((4 * m + 1) * 3 ^ (w.length + 1)) :=
    Odd.mul ⟨2 * m, by ring⟩ (Odd.pow (by decide))
  rw [hnat] at hodd
  exact (Nat.not_even_iff_odd.2 hodd) ⟨2 * (3 ^ u.length * (3 * n + c)), by ring⟩

theorem quarterPoint_ne_leftEndpoint (u w : List Bool) : wordMap u (1 / 4) ≠ leftEndpoint w := by
  have := quarterPoint_ne u w 1
  rwa [Nat.cast_one] at this

theorem quarterPoint_ne_rightEndpoint (u w : List Bool) : wordMap u (1 / 4) ≠ rightEndpoint w := by
  have := quarterPoint_ne u w 2
  rwa [Nat.cast_ofNat] at this

/-! ### Quarter points are exit levels -/

theorem wordMap_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (w : List Bool) : wordMap w x ∈ Ioo (0 : ℝ) 1 := by
  rw [wordMap_eq]
  have hS0 := wordShift_nonneg w
  have hS1 := wordShift_le w
  have hp : (0 : ℝ) < 3 ^ w.length := by positivity
  constructor
  · exact div_pos (by linarith [hx.1]) hp
  · rw [div_lt_one hp]; linarith [hx.2]

/-- **Every quarter point `wordMap u (1/4)` is an actual exit level.** -/
theorem quarterPoint_mem_cantorExitLevels (u : List Bool) : wordMap u (1 / 4) ∈ cantorExitLevels := by
  have hC : wordMap u (1 / 4) ∈ cantorSet := wordMap_mem_cantorSet u quarter_mem_cantorSet
  refine ⟨⟨hC, wordMap_mem_Ioo ⟨by norm_num, by norm_num⟩ u⟩, ?_⟩
  rw [mem_iUnion, not_exists]
  intro w hw
  rcases eq_or_lt_of_le hw.1 with h | h
  · exact quarterPoint_ne_leftEndpoint u w h.symm
  rcases eq_or_lt_of_le hw.2 with h' | h'
  · exact quarterPoint_ne_rightEndpoint u w h'
  exact notMem_cantorSet_of_mem_openGap ⟨h, h'⟩ hC

/-! ### The symmetric exits of a gap -/

theorem wordMap_add (w : List Bool) (x δ : ℝ) : wordMap w (x + δ) = wordMap w x + δ / 3 ^ w.length := by
  rw [wordMap_eq, wordMap_eq, ← add_div]; ring

theorem wordMap_replicate_false (n : ℕ) (x : ℝ) : wordMap (List.replicate n false) x = x * (1 / 3) ^ n := by
  induction n with
  | zero => simp [wordMap]
  | succ n ih => rw [List.replicate_succ, wordMap, ih]; simp; ring

theorem wordMap_replicate_true_threeQuarters (n : ℕ) :
    wordMap (List.replicate n true) (3 / 4) = 1 - (1 / 3) ^ n / 4 := by
  induction n with
  | zero => simp [wordMap]; norm_num
  | succ n ih => rw [List.replicate_succ, wordMap, ih]; simp; ring

/-- The right exit `rightEndpoint v + η`, `η = (1/3)^n / 4 / 3^(|v|+1)`, is a quarter point. -/
theorem rightExit_eq (v : List Bool) (n : ℕ) :
    rightEndpoint v + (1 / 3 : ℝ) ^ n / 4 / 3 ^ (v.length + 1) =
      wordMap (v ++ true :: List.replicate n false) (1 / 4) := by
  rw [wordMap_append, wordMap, wordMap_replicate_false, rightEndpoint,
    show ((if true = true then (2 : ℝ) else 0) + 1 / 4 * (1 / 3) ^ n) / 3 = 2 / 3 + (1 / 3) ^ n / 4 / 3 by
      simp; ring,
    wordMap_add, pow_succ]
  ring

/-- The left exit `leftEndpoint v - η` is a quarter point. -/
theorem leftExit_eq (v : List Bool) (n : ℕ) :
    leftEndpoint v - (1 / 3 : ℝ) ^ n / 4 / 3 ^ (v.length + 1) =
      wordMap (v ++ false :: (List.replicate n true ++ [true])) (1 / 4) := by
  have h34 : wordMap [true] (1 / 4) = 3 / 4 := by simp [wordMap]; norm_num
  rw [wordMap_append, wordMap, wordMap_append, h34, wordMap_replicate_true_threeQuarters, leftEndpoint,
    show ((if false = true then (2 : ℝ) else 0) + (1 - (1 / 3) ^ n / 4)) / 3 = 1 / 3 + -((1 / 3) ^ n / 4 / 3) by
      simp; ring,
    wordMap_add, pow_succ]
  ring

/-- **Root's `SymmetricExitGoal`.** -/
theorem exists_symmetric_cantor_exits (v : List Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < rightEndpoint v - leftEndpoint v ∧
      leftEndpoint v - η ∈ cantorExitLevels ∧
      rightEndpoint v + η ∈ cantorExitLevels := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
  have hp : (0 : ℝ) < (1 / 3) ^ n := by positivity
  have hq : (1 : ℝ) ≤ 3 ^ (v.length + 1) := one_le_pow₀ (by norm_num)
  have hq0 : (0 : ℝ) < 3 ^ (v.length + 1) := by positivity
  have hp1 : (1 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨(1 / 3 : ℝ) ^ n / 4 / 3 ^ (v.length + 1), by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hq0]; nlinarith
  · have h1 : (1 / 3 : ℝ) ^ (v.length + 1) * 3 ^ (v.length + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [gap_width, div_lt_iff₀ hq0, h1]
    linarith
  · rw [leftExit_eq]; exact quarterPoint_mem_cantorExitLevels _
  · rw [rightExit_eq]; exact quarterPoint_mem_cantorExitLevels _

theorem symmetricExitGoal_holds : SymmetricExitGoal := exists_symmetric_cantor_exits

/-! ### The box of a gap -/

theorem gapCentre_sub (v : List Bool) : gapCentre v - gapHalfWidth v = leftEndpoint v := by
  unfold gapCentre gapHalfWidth; ring
theorem gapCentre_add (v : List Bool) : gapCentre v + gapHalfWidth v = rightEndpoint v := by
  unfold gapCentre gapHalfWidth; ring

/-- **Root's `OriginalBoxGoal`.** -/
theorem spanBox_gapCentre (R : ℝ) (v : List Bool) :
    spanBox R (gapCentre v) (gapHalfWidth v) =
      {x | (x.1, x.2.2) ∈ spanClosedTube R ∧ x.2.1 ∈ closedGap v} := by
  unfold spanBox closedGap
  rw [gapCentre_sub, gapCentre_add]

theorem originalBoxGoal_holds : OriginalBoxGoal := spanBox_gapCentre

theorem gapHalfWidth_pos (v : List Bool) : 0 < gapHalfWidth v := by
  unfold gapHalfWidth; linarith [leftEndpoint_lt_rightEndpoint v]

theorem gapCentre_mem_closedGap (v : List Bool) : gapCentre v ∈ closedGap v := by
  have := leftEndpoint_lt_rightEndpoint v
  unfold gapCentre
  constructor <;> linarith

theorem not_mem_iUnion_closedGap {y : ℝ} (hy : y ∈ cantorExitLevels) : y ∉ ⋃ v : List Bool, closedGap v := hy.2

/-! ### The instantiated disk -/

/-- **The lifted disk meets the tube over all closed Cantor gaps exactly in its boundary**, once both exit levels
`L ∓ W` are exit levels and `L` lies in a closed gap. -/
theorem boxLift_image_inter_closedGapTube {R W L : ℝ} (hR : 0 < R) (hR2 : R ≤ 2)
    (hlow : L - W ∈ cantorExitLevels) (hhigh : L + W ∈ cantorExitLevels)
    (hL : L ∈ ⋃ v : List Bool, closedGap v) :
    boxLift W L '' truncDisk R ∩ closedGapTube R = boxLift W L '' truncEdge R := by
  have htube := boxLift_image_inter_tube hR hR2 W L
  ext x
  constructor
  · rintro ⟨hxd, hxt, hxg⟩
    have hx : x ∈ boxLift W L '' truncDisk R ∩ {x | (x.1, x.2.2) ∈ spanClosedTube R} := ⟨hxd, hxt⟩
    rw [htube] at hx
    rcases hx with (h | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact h
    · exfalso
      have hlev : (boxLift W L p).2.1 = L - W := by
        rw [boxLift_level, boxHeight_of_hatchLow W hR2 hp, ← sub_eq_add_neg]
      rw [hlev] at hxg
      exact hlow.2 hxg
    · exfalso
      have hlev : (boxLift W L p).2.1 = L + W := by
        rw [boxLift_level, boxHeight_of_hatchHigh W hR2 hp]
      rw [hlev] at hxg
      exact hhigh.2 hxg
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, truncEdge_subset_truncDisk hR.le hR2 hp, rfl⟩,
      spanMap_mem_spanClosedTube_of_collarSet hR2 (truncEdge_subset_collarSet hR hR2 hp), ?_⟩
    rw [boxLift_level, boxHeight_of_truncEdge W hR.le hR2 hp, add_zero]
    exact hL

/-- **Root's `InstantiatedDiskGoal`.** -/
theorem exists_cantor_box_avoiding_disk : InstantiatedDiskGoal := by
  intro v R ε hR hR2 hε
  obtain ⟨η, hη, hηε, -, hl, hr⟩ := exists_symmetric_cantor_exits v ε hε
  have hw0 : 0 ≤ gapHalfWidth v := (gapHalfWidth_pos v).le
  have hwW : gapHalfWidth v < gapHalfWidth v + η := by linarith
  have hlow : gapCentre v - (gapHalfWidth v + η) = leftEndpoint v - η := by
    rw [← gapCentre_sub]; ring
  have hhigh : gapCentre v + (gapHalfWidth v + η) = rightEndpoint v + η := by
    rw [← gapCentre_add]; ring
  obtain ⟨hc, hedge, hlo, hhi, habs, -, -, -, hemb, hhom, -, -, -, -, -, hopen⟩ :=
    box_avoiding_height_contract hR hR2 hw0 hwW (gapCentre v)
  refine ⟨gapHalfWidth v + η, hwW, by linarith, hlow ▸ hl, hhigh ▸ hr, hc, hedge, hlo, hhi, habs, hemb, hhom, ?_,
    hopen⟩
  exact boxLift_image_inter_closedGapTube hR hR2 (hlow ▸ hl) (hhigh ▸ hr)
    (mem_iUnion.2 ⟨v, gapCentre_mem_closedGap v⟩)

end Poincare4D.BingShrinking.Whitehead.CantorExit
