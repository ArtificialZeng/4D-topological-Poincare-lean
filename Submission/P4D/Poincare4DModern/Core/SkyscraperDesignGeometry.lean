import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Submission.P4D.Poincare4DModern.Decomposition.BingShrinking
import Submission.P4D.Poincare4DModern.Core.CantorDesignCombinatorics
import Submission.P4D.Poincare4DModern.Core.DesignQuotient
import Submission.P4D.Poincare4DModern.Core.EndpointCompactification
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Skyscraper Design Geometry, Perturbed Radii, and Point-Set Core (BKKPR Ch. 28, §§28.1–28.6.3)

This module formalizes the geometric and point-set core of Chapter 28 (*Skyscrapers Are Standard:
The Details*, pp. 408–444) of Behrens–Kalmár–Kim–Powell–Ray (2021), *The Disc Embedding Theorem*:

1. **Part 1 — Reversed Handle Cantor Coordinates, Lemmas 28.1 & 28.2 (§28.1, §28.4.1)**:
   - Reversed affine handle radii `handleRadius w t = 1 - (cantorLeft w + cantorWidth w * t) / 3`,
     Cantor intervals `handleCantorInterval w`, gap intervals `handleGapInterval w`, and infinite
     Cantor radii `handleInfRadius ω = 1 - cantorVal ω / 3`.
   - **BKKPR Lemma 28.1** (`cantor_finWord_separation`, `handleGapInterval_strict_separation`,
     `finWord_cantor_separation`): strict separation between distinct finite binary words.
   - **BKKPR Lemma 28.2** (`exists_separating_infWord_cantor`,
     `exists_separating_infWord_of_finWord_lt`): explicit infinite binary word with infinitely
     many `true`s separating any two distinct finite binary words.

2. **Part 2 — Standard 2-Handle `H = D² × D²` Collar Coordinates & Lemma 28.4 (§28.2)**:
   - Explicit `Disc2`, `Sphere1`, `StdHandle := Disc2 × Disc2`, attaching boundary
     `attachingBoundaryH`, vertical boundary `verticalBoundaryH`, and semicollar embeddings
     `collarMinus` and `collarPlus`.
   - **BKKPR Lemma 28.4** (`collar_overlap_unique`): exact coordinate identification on the
     overlap `Im(C₋) ∩ Im(C₊)`.

3. **Part 3 — Perturbed Radii Construction (Lemma 28.17, Scholium 28.18, Lemma 28.19; §28.5)**:
   - `exists_perturbed_radii`: globally injective family of perturbed radii inside
     `handleGapInterval w` avoiding all `handleInfRadius ω`, with gap diameters
     `(1 / 3) ^ (w.length + 2) → 0`.
   - `exists_cantor_perturbation_pairs`: exact recursive construction of non-endpoint Cantor-set
     perturbation pairs `(d̂_w, d_w)` satisfying BKKPR Lemma 28.17, Scholium 28.18, and Lemma 28.19.
   - **BKKPR Lemma 28.19** (`perturbed_radius_confinement`,
     `handleGapInterval_side_of_handleInfRadius`, `handleGapInterval_confinement_between_infWords`,
     `handleGapInterval_disjoint_handleCantorInterval_of_not_prefix`): exact length and Cantor-slice
     confinement of perturbation intervals.

4. **Part 4 — Metric Invariance of Nullity (Lemma 28.22) & Local Avoidance Criterion (Prop. 28.23)**:
   - **BKKPR Lemma 28.22** (`isNullCollection_image_of_homeomorph`,
     `isNullCollection_iff_of_topology_eq`): nullity is preserved by homeomorphisms and is
     independent of the choice of compatible metric on a compact space.
   - **BKKPR Proposition 28.23** (`isNowhereDense_elementsImage_of_local_avoidance`,
     `isNowhereDense_singularImage_of_local_avoidance`): local avoidance of decomposition elements
     implies the singular image in the decomposition quotient is nowhere dense.

5. **Part 5 — Abstract Common Quotient Theorem (BKKPR Lemma 28.20; §28.6.1)**:
   - `closure_component_inter_nonempty`: connectedness criterion guaranteeing every gap/hole meets
     the closed design.
   - `holes_gaps_common_quotient`, `design_restricted_quotient_homeos`, and
     `skyscraper_standard_of_holes_gaps`: canonical homeomorphism `G.QuotSpace ≃ₜ H_dec.QuotSpace`
     through the abstract design quotient `D / 𝒟`, bridging directly to
     `DesignQuotient.skyscraper_standard_of_design_and_shrinks`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Poincare4DModern.Decomposition

/-!
## Part 1: BKKPR §28.1 Reversed Handle Cantor Coordinates, Lemmas 28.1 & 28.2
-/

/-- Reversed affine Cantor radius parametrization `r_w(t) = 1 - (1/3) a_w(t) ∈ [2/3, 1]`
for `t ∈ [0, 1]` (BKKPR §28.4.1, p. 425). -/
def handleRadius (w : FinWord) (t : ℝ) : ℝ :=
  1 - (cantorLeft w + cantorWidth w * t) / 3

/-- Closed Cantor subinterval `[r_w(1), r_w(0)] ⊆ [2/3, 1]` associated to a finite binary word `w`. -/
def handleCantorInterval (w : FinWord) : Set ℝ :=
  Set.Icc (handleRadius w 1) (handleRadius w 0)

/-- Open removed middle-third gap `(r_{w·1}(0), r_{w·0}(1)) ⊆ handleCantorInterval w`
(BKKPR §28.4.1–28.5). -/
def handleGapInterval (w : FinWord) : Set ℝ :=
  Set.Ioo (handleRadius (w ++ [true]) 0) (handleRadius (w ++ [false]) 1)

/-- Infinite Cantor-set radius `1 - (1/3) c_ω ∈ [2/3, 1]` for an infinite binary word `ω`
(BKKPR §28.4.2, p. 427). -/
def handleInfRadius (ω : InfWord) : ℝ :=
  1 - cantorVal ω / 3

lemma handleRadius_zero (w : FinWord) :
    handleRadius w 0 = 1 - cantorLeft w / 3 := by
  unfold handleRadius
  ring

lemma handleRadius_one (w : FinWord) :
    handleRadius w 1 = 1 - (cantorLeft w + cantorWidth w) / 3 := by
  unfold handleRadius
  ring

lemma handleRadius_strictAnti (w : FinWord) : StrictAnti (handleRadius w) := by
  intro t₁ t₂ hlt
  unfold handleRadius
  have hw : 0 < cantorWidth w := cantorWidth_pos w
  nlinarith

lemma handleRadius_antitone (w : FinWord) : Antitone (handleRadius w) :=
  (handleRadius_strictAnti w).antitone

lemma handleRadius_append_false_zero (w : FinWord) :
    handleRadius (w ++ [false]) 0 = handleRadius w 0 := by
  simp [handleRadius, cantorLeft_append, cantorLeft]

lemma handleRadius_append_true_one (w : FinWord) :
    handleRadius (w ++ [true]) 1 = handleRadius w 1 := by
  rw [handleRadius, handleRadius, cantorLeft_append, cantorWidth_append]
  simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, ↓reduceIte, mul_zero,
    add_zero, mul_one]
  ring

lemma handleRadius_append_false_one (w : FinWord) :
    handleRadius (w ++ [false]) 1 = 1 - (cantorLeft w + cantorWidth w / 3) / 3 := by
  rw [handleRadius, cantorLeft_append, cantorWidth_append]
  simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, Bool.false_eq_true,
    ↓reduceIte, mul_zero, add_zero, mul_one]
  ring

lemma handleRadius_append_true_zero (w : FinWord) :
    handleRadius (w ++ [true]) 0 = 1 - (cantorLeft w + 2 * cantorWidth w / 3) / 3 := by
  simp only [handleRadius, cantorLeft_append, cantorLeft, ↓reduceIte, mul_zero, add_zero]
  ring

lemma handleRadius_gap_lt (w : FinWord) :
    handleRadius (w ++ [true]) 0 < handleRadius (w ++ [false]) 1 := by
  rw [handleRadius_append_true_zero, handleRadius_append_false_one]
  have hw : 0 < cantorWidth w := cantorWidth_pos w
  linarith

lemma handleRadius_gap_width (w : FinWord) :
    handleRadius (w ++ [false]) 1 - handleRadius (w ++ [true]) 0 =
      (1 / 3 : ℝ) ^ (w.length + 2) := by
  rw [handleRadius_append_false_one, handleRadius_append_true_zero, cantorWidth]
  rw [pow_add]
  norm_num
  ring

lemma mem_handleCantorInterval_iff (w : FinWord) (r : ℝ) :
    r ∈ handleCantorInterval w ↔ 3 * (1 - r) ∈ cantorInterval w := by
  simp only [handleCantorInterval, cantorInterval, Set.mem_Icc, handleRadius_one, handleRadius_zero]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma mem_handleGapInterval_iff (w : FinWord) (r : ℝ) :
    r ∈ handleGapInterval w ↔ 3 * (1 - r) ∈ openMiddleThird w := by
  simp only [handleGapInterval, openMiddleThird, Set.mem_Ioo, handleRadius_append_true_zero,
    handleRadius_append_false_one]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem handleCantorInterval_subset (u v : FinWord) :
    handleCantorInterval (u ++ v) ⊆ handleCantorInterval u := by
  intro r hr
  rw [mem_handleCantorInterval_iff] at hr ⊢
  exact cantorInterval_append_subset u v hr

theorem handleCantorInterval_subset_Icc (w : FinWord) :
    handleCantorInterval w ⊆ Set.Icc (2 / 3 : ℝ) 1 := by
  intro r hr
  rw [mem_handleCantorInterval_iff] at hr
  have h := cantorInterval_subset_Icc w hr
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem handleCantorInterval_disjoint_of_length_eq {u v : FinWord}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    Disjoint (handleCantorInterval u) (handleCantorInterval v) := by
  rw [Set.disjoint_left]
  intro r hru hrv
  rw [mem_handleCantorInterval_iff] at hru hrv
  exact Set.disjoint_left.mp (cantorInterval_disjoint_of_length_eq hlen hne) hru hrv

lemma handleGapInterval_subset_handleCantorInterval (w : FinWord) :
    handleGapInterval w ⊆ handleCantorInterval w := by
  intro r hr
  rw [mem_handleCantorInterval_iff]
  rw [mem_handleGapInterval_iff] at hr
  exact openMiddleThird_subset_cantorInterval w hr

theorem handleInfRadius_mem_handleCantorInterval (ω : InfWord) (k : ℕ) :
    handleInfRadius ω ∈ handleCantorInterval (infPrefix ω k) := by
  rw [mem_handleCantorInterval_iff]
  have h : 3 * (1 - handleInfRadius ω) = cantorVal ω := by
    unfold handleInfRadius; ring
  rw [h]
  exact cantorVal_mem_cantorInterval ω k

lemma handleInfRadius_mem_Icc (ω : InfWord) :
    handleInfRadius ω ∈ Set.Icc (2 / 3 : ℝ) 1 :=
  handleCantorInterval_subset_Icc [] (handleInfRadius_mem_handleCantorInterval ω 0)

theorem handleInfRadius_injective : Function.Injective handleInfRadius := by
  intro ω₁ ω₂ h
  apply cantorVal_injective
  unfold handleInfRadius at h
  linarith

theorem handleGapInterval_pairwiseDisjoint :
    Pairwise (fun u v : FinWord => Disjoint (handleGapInterval u) (handleGapInterval v)) := by
  intro u v hne
  rw [Set.disjoint_left]
  intro r hru hrv
  rw [mem_handleGapInterval_iff] at hru hrv
  exact Set.disjoint_left.mp (openMiddleThird_pairwiseDisjoint hne) hru hrv

theorem handleInfRadius_not_mem_handleGapInterval (ω : InfWord) (w : FinWord) :
    handleInfRadius ω ∉ handleGapInterval w := by
  intro hmem
  rw [mem_handleGapInterval_iff] at hmem
  have h : 3 * (1 - handleInfRadius ω) = cantorVal ω := by
    unfold handleInfRadius; ring
  rw [h] at hmem
  exact cantorVal_not_mem_openMiddleThird ω w hmem

/-- `cantorVal` on a finite word followed by all `false`s equals `cantorLeft w`. -/
lemma cantorVal_prependWord_false (w : FinWord) :
    cantorVal (prependWord w (fun _ => false)) = cantorLeft w := by
  let ω := prependWord w (fun _ => false)
  have hsum := summable_cantorTerm ω
  have hsplit : cantorVal ω =
      (∑ n ∈ Finset.range w.length, cantorTerm ω n) + ∑' n : ℕ, cantorTerm ω (n + w.length) := by
    unfold cantorVal
    exact (hsum.sum_add_tsum_nat_add w.length).symm
  have htail : (∑' n : ℕ, cantorTerm ω (n + w.length)) = 0 := by
    have hzero : ∀ n : ℕ, cantorTerm ω (n + w.length) = 0 := by
      intro n
      have hbit : ω (n + w.length) = false := by
        simp [ω, prependWord, Nat.not_lt.mpr (Nat.le_add_left w.length n)]
      simp [cantorTerm, hbit]
    simp [hzero]
  rw [hsplit, htail, add_zero, sum_cantorTerm_eq_cantorLeft, infPrefix_prependWord]

/-- `cantorVal` on a finite word followed by all `true`s equals `cantorLeft w + cantorWidth w`. -/
lemma cantorVal_prependWord_true (w : FinWord) :
    cantorVal (prependWord w (fun _ => true)) = cantorLeft w + cantorWidth w := by
  let ω := prependWord w (fun _ => true)
  have hsum := summable_cantorTerm ω
  have hsplit : cantorVal ω =
      (∑ n ∈ Finset.range w.length, cantorTerm ω n) + ∑' n : ℕ, cantorTerm ω (n + w.length) := by
    unfold cantorVal
    exact (hsum.sum_add_tsum_nat_add w.length).symm
  have htail : (∑' n : ℕ, cantorTerm ω (n + w.length)) = cantorWidth w := by
    have hterm : (fun n : ℕ => cantorTerm ω (n + w.length)) =
        fun n : ℕ => (2 * (1 / 3 : ℝ) ^ (w.length + 1)) * (1 / 3 : ℝ) ^ n := by
      ext n
      have hbit : ω (n + w.length) = true := by
        simp [ω, prependWord, Nat.not_lt.mpr (Nat.le_add_left w.length n)]
      simp only [cantorTerm, hbit, ↓reduceIte]
      rw [show n + w.length + 1 = (w.length + 1) + n by omega, pow_add, one_div, inv_pow, inv_pow]
      ring
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    unfold cantorWidth
    rw [pow_succ]
    ring
  rw [hsplit, htail, sum_cantorTerm_eq_cantorLeft, infPrefix_prependWord]

/-- Left endpoints of `C_{u·1}` and right endpoints of `C_{v·0}` never coincide. -/
lemma cantorLeft_true_ne_cantorRight_false (u v : FinWord) :
    cantorLeft (u ++ [true]) ≠ cantorLeft (v ++ [false]) + cantorWidth (v ++ [false]) := by
  intro heq
  rw [← cantorVal_prependWord_false (u ++ [true]),
    ← cantorVal_prependWord_true (v ++ [false])] at heq
  have hword := cantorVal_injective heq
  let n := max (u ++ [true]).length (v ++ [false]).length
  have h1 := congrFun hword n
  have hu : ¬ n < (u ++ [true]).length := Nat.not_lt.mpr (le_max_left _ _)
  have hv : ¬ n < (v ++ [false]).length := Nat.not_lt.mpr (le_max_right _ _)
  simp only [prependWord, hu, hv, ↓reduceDIte] at h1
  exact Bool.noConfusion h1

/-- **BKKPR Lemma 28.1 (Cantor coordinates, p. 409)**:
For any two distinct finite binary words `I ≠ J`, either
`c_{I·1} < c_{J·0111...}` or `c_{J·1} < c_{I·0111...}`. -/
theorem cantor_finWord_separation {I J : FinWord} (hIJ : I ≠ J) :
    cantorLeft (I ++ [true]) < cantorLeft (J ++ [false]) + cantorWidth (J ++ [false]) ∨
    cantorLeft (J ++ [true]) < cantorLeft (I ++ [false]) + cantorWidth (I ++ [false]) := by
  have hdisj := openMiddleThird_pairwiseDisjoint hIJ
  have hRI : cantorLeft (I ++ [false]) + cantorWidth (I ++ [false]) =
      cantorLeft I + cantorWidth I / 3 := by
    rw [cantorLeft_append, cantorWidth_append]
    simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, Bool.false_eq_true,
      ↓reduceIte, mul_zero, add_zero]
    ring
  have hLI : cantorLeft (I ++ [true]) = cantorLeft I + 2 * cantorWidth I / 3 := by
    simp only [cantorLeft_append, cantorLeft, ↓reduceIte, mul_zero, add_zero]
    ring
  have hRJ : cantorLeft (J ++ [false]) + cantorWidth (J ++ [false]) =
      cantorLeft J + cantorWidth J / 3 := by
    rw [cantorLeft_append, cantorWidth_append]
    simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, Bool.false_eq_true,
      ↓reduceIte, mul_zero, add_zero]
    ring
  have hLJ : cantorLeft (J ++ [true]) = cantorLeft J + 2 * cantorWidth J / 3 := by
    simp only [cantorLeft_append, cantorLeft, ↓reduceIte, mul_zero, add_zero]
    ring
  have hle : cantorLeft (I ++ [true]) ≤ cantorLeft (J ++ [false]) + cantorWidth (J ++ [false]) ∨
      cantorLeft (J ++ [true]) ≤ cantorLeft (I ++ [false]) + cantorWidth (I ++ [false]) := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2⟩
    have hwI : 0 < cantorWidth I := cantorWidth_pos I
    have hwJ : 0 < cantorWidth J := cantorWidth_pos J
    let a := max (cantorLeft (I ++ [false]) + cantorWidth (I ++ [false]))
      (cantorLeft (J ++ [false]) + cantorWidth (J ++ [false]))
    let b := min (cantorLeft (I ++ [true])) (cantorLeft (J ++ [true]))
    have hab : a < b := by
      simp only [a, b, max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith [hRI, hLI], h1⟩, ⟨h2, by linarith [hRJ, hLJ]⟩⟩
    let m := (a + b) / 2
    have hmI : m ∈ openMiddleThird I := by
      rw [openMiddleThird, Set.mem_Ioo, ← hRI, ← hLI]
      have haI : cantorLeft (I ++ [false]) + cantorWidth (I ++ [false]) ≤ a := le_max_left _ _
      have hbI : b ≤ cantorLeft (I ++ [true]) := min_le_left _ _
      exact ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    have hmJ : m ∈ openMiddleThird J := by
      rw [openMiddleThird, Set.mem_Ioo, ← hRJ, ← hLJ]
      have haJ : cantorLeft (J ++ [false]) + cantorWidth (J ++ [false]) ≤ a := le_max_right _ _
      have hbJ : b ≤ cantorLeft (J ++ [true]) := min_le_right _ _
      exact ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    exact Set.disjoint_left.mp hdisj hmI hmJ
  rcases hle with h1 | h2
  · left
    exact lt_of_le_of_ne h1 (cantorLeft_true_ne_cantorRight_false I J)
  · right
    exact lt_of_le_of_ne h2 (cantorLeft_true_ne_cantorRight_false J I)

/-- Strong handle-radius form of **BKKPR Lemma 28.1**: for `I ≠ J`, the closed gap intervals
`[r_{I·1}(0), r_{I·0}(1)]` and `[r_{J·1}(0), r_{J·0}(1)]` are strictly ordered. -/
theorem handleGapInterval_strict_separation {I J : FinWord} (hIJ : I ≠ J) :
    handleRadius (I ++ [false]) 1 < handleRadius (J ++ [true]) 0 ∨
    handleRadius (J ++ [false]) 1 < handleRadius (I ++ [true]) 0 := by
  have hsep := cantor_finWord_separation hIJ
  have h1 : ∀ w : FinWord, handleRadius (w ++ [false]) 1 =
      1 - (cantorLeft (w ++ [false]) + cantorWidth (w ++ [false])) / 3 :=
    fun w => handleRadius_one (w ++ [false])
  have h2 : ∀ w : FinWord, handleRadius (w ++ [true]) 0 =
      1 - cantorLeft (w ++ [true]) / 3 :=
    fun w => handleRadius_zero (w ++ [true])
  rcases hsep with h | h
  · right
    rw [h1 J, h2 I]
    linarith
  · left
    rw [h1 I, h2 J]
    linarith

/-- **BKKPR Lemma 28.1** in reversed handle coordinates: for `I ≠ J`, either
`handleRadius (I ++ [true]) 0 < handleRadius (J ++ [false]) 1` or
`handleRadius (J ++ [true]) 0 < handleRadius (I ++ [false]) 1`. -/
theorem finWord_cantor_separation {I J : FinWord} (hIJ : I ≠ J) :
    handleRadius (I ++ [true]) 0 < handleRadius (J ++ [false]) 1 ∨
    handleRadius (J ++ [true]) 0 < handleRadius (I ++ [false]) 1 := by
  rcases handleGapInterval_strict_separation hIJ with h | h
  · left
    exact lt_trans (handleRadius_gap_lt I) (lt_trans h (handleRadius_gap_lt J))
  · right
    exact lt_trans (handleRadius_gap_lt J) (lt_trans h (handleRadius_gap_lt I))

/-- Alternating infinite binary word `true, false, true, false, ...`, having both infinitely many
`true`s and infinitely many `false`s. -/
def altInfWord : InfWord := fun n => decide (n % 2 = 0)

lemma prependWord_altInfWord_infinitely_many_true (w : FinWord) :
    ∀ N : ℕ, ∃ n ≥ N, prependWord w altInfWord n = true := by
  intro N
  let k := max N w.length
  by_cases hpar : (k - w.length) % 2 = 0
  · refine ⟨k, le_max_left _ _, ?_⟩
    have hnot : ¬ k < w.length := Nat.not_lt.mpr (le_max_right _ _)
    simp [prependWord, hnot, altInfWord, hpar]
  · refine ⟨k + 1, le_trans (le_max_left _ _) (Nat.le_succ k), ?_⟩
    have hge : w.length ≤ k := le_max_right _ _
    have hnot : ¬ k + 1 < w.length := by omega
    have hpar' : (k + 1 - w.length) % 2 = 0 := by omega
    simp [prependWord, hnot, altInfWord, hpar']

lemma prependWord_altInfWord_infinitely_many_false (w : FinWord) :
    ∀ N : ℕ, ∃ n ≥ N, prependWord w altInfWord n = false := by
  intro N
  let k := max N w.length
  by_cases hpar : (k - w.length) % 2 = 1
  · refine ⟨k, le_max_left _ _, ?_⟩
    have hnot : ¬ k < w.length := Nat.not_lt.mpr (le_max_right _ _)
    have hne : (k - w.length) % 2 ≠ 0 := by omega
    simp [prependWord, hnot, altInfWord, hne]
  · refine ⟨k + 1, le_trans (le_max_left _ _) (Nat.le_succ k), ?_⟩
    have hge : w.length ≤ k := le_max_right _ _
    have hnot : ¬ k + 1 < w.length := by omega
    have hne : (k + 1 - w.length) % 2 ≠ 0 := by omega
    simp [prependWord, hnot, altInfWord, hne]

private lemma cantorLeft_append_replicate_true_add_width (m : ℕ) :
    ∀ v : FinWord,
      cantorLeft (v ++ List.replicate m true) + cantorWidth (v ++ List.replicate m true) =
        cantorLeft v + cantorWidth v := by
  induction m with
  | zero =>
    intro v
    simp
  | succ m ih =>
    intro v
    have heq : v ++ List.replicate (m + 1) true = (v ++ [true]) ++ List.replicate m true := by
      simp [List.replicate_succ]
    rw [heq, ih (v ++ [true]), cantorLeft_append, cantorWidth_append]
    simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, ↓reduceIte, mul_zero,
      add_zero]
    ring

private lemma cantorLeft_append_replicate_false (m : ℕ) :
    ∀ v : FinWord, cantorLeft (v ++ List.replicate m false) = cantorLeft v := by
  induction m with
  | zero =>
    intro v
    simp
  | succ m ih =>
    intro v
    have heq : v ++ List.replicate (m + 1) false = (v ++ [false]) ++ List.replicate m false := by
      simp [List.replicate_succ]
    rw [heq, ih (v ++ [false])]
    simp [cantorLeft_append, cantorLeft]

/-- For any finite word `w` and `ε > 0`, there is a non-essentially-finite infinite word `ω`
extending `w` whose Cantor coordinate lies in `(c_{w·111...} - ε, c_{w·111...})`. -/
lemma exists_infWord_near_right (w : FinWord) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω : InfWord,
      (∀ N : ℕ, ∃ n ≥ N, ω n = true) ∧
      (∀ N : ℕ, ∃ n ≥ N, ω n = false) ∧
      infPrefix ω w.length = w ∧
      cantorLeft w ≤ cantorVal ω ∧
      cantorLeft w + cantorWidth w - ε < cantorVal ω ∧
      cantorVal ω < cantorLeft w + cantorWidth w := by
  have htend : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := (Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε)))
  have hpow : (1 / 3 : ℝ) ^ (w.length + m) < ε := hm (w.length + m) (Nat.le_add_left m w.length)
  let u : FinWord := w ++ List.replicate m true
  let u' : FinWord := u ++ [false]
  let ω : InfWord := prependWord u' altInfWord
  have hmem : cantorVal ω ∈ cantorInterval u' := by
    have h := cantorVal_mem_cantorInterval ω u'.length
    rwa [infPrefix_prependWord] at h
  have hu_len : u.length = w.length + m := by simp [u]
  have hu_right : cantorLeft u + cantorWidth u = cantorLeft w + cantorWidth w :=
    cantorLeft_append_replicate_true_add_width m w
  have hu'_left : cantorLeft u' = cantorLeft u := by
    simp [u', cantorLeft_append, cantorLeft]
  have hu'_width : cantorWidth u' = cantorWidth u / 3 := by
    dsimp only [u']
    rw [cantorWidth_append]
    simp only [cantorWidth, List.length_singleton, pow_one]
    ring
  have hu_width : cantorWidth u = (1 / 3 : ℝ) ^ (w.length + m) := by
    simp [cantorWidth, hu_len]
  have hpref : infPrefix ω w.length = w := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hiw : i < w.length := by simpa using hi1
      have hiu' : i < u'.length := by simp [u', u]; omega
      simp only [infPrefix, List.getElem_ofFn, ω, prependWord, hiu', ↓reduceDIte]
      simp [u', u, hiw]
  have hmem_w : cantorVal ω ∈ cantorInterval w := by
    have h := cantorVal_mem_cantorInterval ω w.length
    rwa [hpref] at h
  have hw_pos : 0 < cantorWidth u := cantorWidth_pos u
  refine ⟨ω, prependWord_altInfWord_infinitely_many_true u',
    prependWord_altInfWord_infinitely_many_false u', hpref, hmem_w.1, ?_, ?_⟩
  · linarith [hmem.1, hu'_left, hu_right, hu_width, hpow]
  · linarith [hmem.2, hu'_left, hu'_width, hu_right, hw_pos]

/-- For any finite word `w` and `ε > 0`, there is a non-essentially-finite infinite word `ω`
extending `w` whose Cantor coordinate lies in `(c_w, c_w + ε)`. -/
lemma exists_infWord_near_left (w : FinWord) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω : InfWord,
      (∀ N : ℕ, ∃ n ≥ N, ω n = true) ∧
      (∀ N : ℕ, ∃ n ≥ N, ω n = false) ∧
      infPrefix ω w.length = w ∧
      cantorLeft w < cantorVal ω ∧
      cantorVal ω < cantorLeft w + ε ∧
      cantorVal ω ≤ cantorLeft w + cantorWidth w := by
  have htend : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := (Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε)))
  have hpow : (1 / 3 : ℝ) ^ (w.length + m) < ε := hm (w.length + m) (Nat.le_add_left m w.length)
  let u : FinWord := w ++ List.replicate m false
  let u' : FinWord := u ++ [true]
  let ω : InfWord := prependWord u' altInfWord
  have hmem : cantorVal ω ∈ cantorInterval u' := by
    have h := cantorVal_mem_cantorInterval ω u'.length
    rwa [infPrefix_prependWord] at h
  have hu_len : u.length = w.length + m := by simp [u]
  have hu_left : cantorLeft u = cantorLeft w :=
    cantorLeft_append_replicate_false m w
  have hu'_left : cantorLeft u' = cantorLeft u + 2 * cantorWidth u / 3 := by
    simp only [u', cantorLeft_append, cantorLeft, ↓reduceIte, mul_zero, add_zero]
    ring
  have hu'_width : cantorWidth u' = cantorWidth u / 3 := by
    dsimp only [u']
    rw [cantorWidth_append]
    simp only [cantorWidth, List.length_singleton, pow_one]
    ring
  have hu_width : cantorWidth u = (1 / 3 : ℝ) ^ (w.length + m) := by
    simp [cantorWidth, hu_len]
  have hpref : infPrefix ω w.length = w := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hiw : i < w.length := by simpa using hi1
      have hiu' : i < u'.length := by simp [u', u]; omega
      simp only [infPrefix, List.getElem_ofFn, ω, prependWord, hiu', ↓reduceDIte]
      simp [u', u, hiw]
  have hmem_w : cantorVal ω ∈ cantorInterval w := by
    have h := cantorVal_mem_cantorInterval ω w.length
    rwa [hpref] at h
  have hw_pos : 0 < cantorWidth u := cantorWidth_pos u
  refine ⟨ω, prependWord_altInfWord_infinitely_many_true u',
    prependWord_altInfWord_infinitely_many_false u', hpref, ?_, ?_, hmem_w.2⟩
  · linarith [hmem.1, hu'_left, hu_left, hw_pos]
  · linarith [hmem.2, hu'_left, hu'_width, hu_left, hu_width, hpow]

/-- **BKKPR Lemma 28.2 (Cantor coordinates, p. 409)**:
Whenever `c_{I·1} < c_{J·0111...}`, there exists a non-essentially-finite infinite word `ω`
with `c_{I·1} < cantorVal ω < c_{J·0111...}` avoiding all open middle-third intervals. -/
theorem exists_separating_infWord_cantor {I J : FinWord}
    (hlt : cantorLeft (I ++ [true]) < cantorLeft (J ++ [false]) + cantorWidth (J ++ [false])) :
    ∃ ω : InfWord,
      (∀ N : ℕ, ∃ n ≥ N, ω n = true) ∧
      (∀ N : ℕ, ∃ n ≥ N, ω n = false) ∧
      cantorLeft (I ++ [true]) < cantorVal ω ∧
      cantorVal ω < cantorLeft (J ++ [false]) + cantorWidth (J ++ [false]) ∧
      ∀ u : FinWord, cantorVal ω ∉ openMiddleThird u := by
  let ε := (cantorLeft (J ++ [false]) + cantorWidth (J ++ [false])) - cantorLeft (I ++ [true])
  have hε : 0 < ε := sub_pos.mpr hlt
  obtain ⟨ω, htrue, hfalse, _, _, hlo, hhi⟩ := exists_infWord_near_right (J ++ [false]) hε
  refine ⟨ω, htrue, hfalse, ?_, hhi, cantorVal_not_mem_openMiddleThird ω⟩
  dsimp only [ε] at hlo
  linarith

/-- **BKKPR Lemma 28.2 (handle coordinates)**:
Whenever `I ≠ J` and `handleRadius (I ++ [true]) 0 < handleRadius (J ++ [false]) 1`, there exists
an explicit infinite binary word `ω` with infinitely many `true`s whose `handleInfRadius ω` lies
strictly between the gap intervals of `I` and `J` (and avoids every `handleGapInterval u`). -/
theorem exists_separating_infWord_of_finWord_lt {I J : FinWord} (hIJ : I ≠ J)
    (hlt : handleRadius (I ++ [true]) 0 < handleRadius (J ++ [false]) 1) :
    ∃ ω : InfWord,
      (∀ N : ℕ, ∃ n ≥ N, ω n = true) ∧
      handleRadius (I ++ [false]) 1 < handleInfRadius ω ∧
      handleInfRadius ω < handleRadius (J ++ [true]) 0 ∧
      handleRadius (I ++ [true]) 0 < handleInfRadius ω ∧
      handleInfRadius ω < handleRadius (J ++ [false]) 1 ∧
      ∀ u : FinWord, handleInfRadius ω ∉ handleGapInterval u := by
  have hstrict : handleRadius (I ++ [false]) 1 < handleRadius (J ++ [true]) 0 := by
    rcases handleGapInterval_strict_separation hIJ with h | h
    · exact h
    · linarith
  have hcantor : cantorLeft (J ++ [true]) < cantorLeft (I ++ [false]) + cantorWidth (I ++ [false]) := by
    rw [handleRadius_one (I ++ [false]), handleRadius_zero (J ++ [true])] at hstrict
    linarith
  obtain ⟨ω, htrue, _, hlo, hhi, _⟩ := exists_separating_infWord_cantor hcantor
  have h1 : handleRadius (I ++ [false]) 1 < handleInfRadius ω := by
    rw [handleRadius_one (I ++ [false]), handleInfRadius]
    linarith
  have h2 : handleInfRadius ω < handleRadius (J ++ [true]) 0 := by
    rw [handleRadius_zero (J ++ [true]), handleInfRadius]
    linarith
  exact ⟨ω, htrue, h1, h2, lt_trans (handleRadius_gap_lt I) h1,
    lt_trans h2 (handleRadius_gap_lt J), handleInfRadius_not_mem_handleGapInterval ω⟩

/-!
## Part 2: BKKPR §28.2 Standard 2-Handle `H = D² × D²` Collar Coordinates & Lemma 28.4
-/

/-- The closed unit 2-disc `D² ⊆ ℝ²`. -/
abbrev Disc2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The unit circle `S¹ ⊆ ℝ²`. -/
abbrev Sphere1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The standard 4-dimensional 2-handle `H = D² × D²` (BKKPR §28.2). -/
abbrev StdHandle := Disc2 × Disc2

/-- The attaching region `∂₋ H = S¹ × D² ⊆ D² × D²` (BKKPR §28.2, p. 410). -/
def attachingBoundaryH : Set StdHandle := {p | ‖p.1.1‖ = 1}

/-- The vertical boundary `∂₊ H = D² × S¹ ⊆ D² × D²` (BKKPR §28.2, p. 410). -/
def verticalBoundaryH : Set StdHandle := {p | ‖p.2.1‖ = 1}

lemma isCompact_disc2 : IsCompact Disc2 :=
  ProperSpace.isCompact_closedBall 0 1

lemma isClosed_attachingBoundaryH : IsClosed attachingBoundaryH := by
  change IsClosed ((fun p : StdHandle => ‖p.1.1‖) ⁻¹' {(1 : ℝ)})
  exact isClosed_singleton.preimage
    ((continuous_subtype_val.comp continuous_fst).norm)

lemma isClosed_verticalBoundaryH : IsClosed verticalBoundaryH := by
  change IsClosed ((fun p : StdHandle => ‖p.2.1‖) ⁻¹' {(1 : ℝ)})
  exact isClosed_singleton.preimage
    ((continuous_subtype_val.comp continuous_snd).norm)

private lemma one_sub_div_three_bounds (t : unitInterval) :
    (2 / 3 : ℝ) ≤ 1 - (t : ℝ) / 3 ∧ 1 - (t : ℝ) / 3 ≤ 1 := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  exact ⟨by linarith, by linarith⟩

/-- Explicit collar `C₋ : ∂₋ H × [0, 1] → H` scaling the first disc factor by `1 - t / 3`
(BKKPR §28.2, p. 410). -/
def collarMinus (p : attachingBoundaryH) (t : unitInterval) : StdHandle :=
  (⟨(1 - (t : ℝ) / 3) • p.1.1.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hb := one_sub_div_three_bounds t
    have hp : ‖p.1.1.1‖ = 1 := p.2
    rw [abs_of_nonneg (by linarith [hb.1]), hp, mul_one]
    exact hb.2⟩, p.1.2)

/-- Explicit collar `C₊ : ∂₊ H × [0, 1] → H` scaling the second disc factor by `1 - t / 3`
(BKKPR §28.2, p. 410). -/
def collarPlus (p : verticalBoundaryH) (t : unitInterval) : StdHandle :=
  (p.1.1, ⟨(1 - (t : ℝ) / 3) • p.1.2.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hb := one_sub_div_three_bounds t
    have hp : ‖p.1.2.1‖ = 1 := p.2
    rw [abs_of_nonneg (by linarith [hb.1]), hp, mul_one]
    exact hb.2⟩)

theorem collarMinus_zero (p : attachingBoundaryH) : collarMinus p 0 = p.1 := by
  apply Prod.ext
  · apply Subtype.ext
    change (1 - ((0 : unitInterval) : ℝ) / 3) • p.1.1.1 = p.1.1.1
    norm_num
  · rfl

theorem collarPlus_zero (p : verticalBoundaryH) : collarPlus p 0 = p.1 := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1 - ((0 : unitInterval) : ℝ) / 3) • p.1.2.1 = p.1.2.1
    norm_num

theorem collarMinus_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinus) := by
  have : CompactSpace Disc2 := isCompact_iff_compactSpace.mp isCompact_disc2
  have : CompactSpace attachingBoundaryH :=
    isCompact_iff_compactSpace.mp isClosed_attachingBoundaryH.isCompact
  have hcont : Continuous (Function.uncurry collarMinus) := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have hsc : Continuous (fun x : attachingBoundaryH × unitInterval =>
          (1 : ℝ) - (x.2 : ℝ) / 3) :=
        continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 3)
      have hv : Continuous (fun x : attachingBoundaryH × unitInterval => x.1.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
      exact hsc.smul hv
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hinj : Function.Injective (Function.uncurry collarMinus) := by
    rintro ⟨p₁, t₁⟩ ⟨p₂, t₂⟩ heq
    have h1 : (1 - (t₁ : ℝ) / 3) • p₁.1.1.1 = (1 - (t₂ : ℝ) / 3) • p₂.1.1.1 :=
      congrArg (fun q : StdHandle => q.1.1) heq
    have h2 : p₁.1.2 = p₂.1.2 := by
      have h2' := congrArg (fun q : StdHandle => q.2) heq
      exact h2'
    have hb₁ := one_sub_div_three_bounds t₁
    have hb₂ := one_sub_div_three_bounds t₂
    have hpos₁ : 0 ≤ 1 - (t₁ : ℝ) / 3 := by linarith [hb₁.1]
    have hpos₂ : 0 ≤ 1 - (t₂ : ℝ) / 3 := by linarith [hb₂.1]
    have hp₁ : ‖p₁.1.1.1‖ = 1 := p₁.2
    have hp₂ : ‖p₂.1.1.1‖ = 1 := p₂.2
    have hnorm := congrArg norm h1
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hpos₁, abs_of_nonneg hpos₂, hp₁, hp₂, mul_one, mul_one] at hnorm
    have ht : t₁ = t₂ := by
      apply Subtype.ext
      linarith
    subst ht
    have hne0 : (1 - (t₁ : ℝ) / 3) ≠ 0 := by linarith [hb₁.1]
    have hv : p₁.1.1.1 = p₂.1.1.1 := smul_right_injective _ hne0 h1
    have hp : p₁ = p₂ := by
      apply Subtype.ext
      exact Prod.ext (Subtype.ext hv) h2
    exact Prod.ext hp rfl
  exact (hcont.isClosedEmbedding hinj).isEmbedding

theorem collarPlus_isEmbedding : Topology.IsEmbedding (Function.uncurry collarPlus) := by
  have : CompactSpace Disc2 := isCompact_iff_compactSpace.mp isCompact_disc2
  have : CompactSpace verticalBoundaryH :=
    isCompact_iff_compactSpace.mp isClosed_verticalBoundaryH.isCompact
  have hcont : Continuous (Function.uncurry collarPlus) := by
    apply Continuous.prodMk
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    · apply Continuous.subtype_mk
      have hsc : Continuous (fun x : verticalBoundaryH × unitInterval =>
          (1 : ℝ) - (x.2 : ℝ) / 3) :=
        continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 3)
      have hv : Continuous (fun x : verticalBoundaryH × unitInterval => x.1.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
      exact hsc.smul hv
  have hinj : Function.Injective (Function.uncurry collarPlus) := by
    rintro ⟨p₁, t₁⟩ ⟨p₂, t₂⟩ heq
    have h1 : p₁.1.1 = p₂.1.1 := by
      have h1' := congrArg (fun q : StdHandle => q.1) heq
      exact h1'
    have h2 : (1 - (t₁ : ℝ) / 3) • p₁.1.2.1 = (1 - (t₂ : ℝ) / 3) • p₂.1.2.1 :=
      congrArg (fun q : StdHandle => q.2.1) heq
    have hb₁ := one_sub_div_three_bounds t₁
    have hb₂ := one_sub_div_three_bounds t₂
    have hpos₁ : 0 ≤ 1 - (t₁ : ℝ) / 3 := by linarith [hb₁.1]
    have hpos₂ : 0 ≤ 1 - (t₂ : ℝ) / 3 := by linarith [hb₂.1]
    have hp₁ : ‖p₁.1.2.1‖ = 1 := p₁.2
    have hp₂ : ‖p₂.1.2.1‖ = 1 := p₂.2
    have hnorm := congrArg norm h2
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hpos₁, abs_of_nonneg hpos₂, hp₁, hp₂, mul_one, mul_one] at hnorm
    have ht : t₁ = t₂ := by
      apply Subtype.ext
      linarith
    subst ht
    have hne0 : (1 - (t₁ : ℝ) / 3) ≠ 0 := by linarith [hb₁.1]
    have hv : p₁.1.2.1 = p₂.1.2.1 := smul_right_injective _ hne0 h2
    have hp : p₁ = p₂ := by
      apply Subtype.ext
      exact Prod.ext h1 (Subtype.ext hv)
    exact Prod.ext hp rfl
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- **BKKPR Lemma 28.4 (p. 411–412)**:
If `collarMinus pMinus tMinus = collarPlus pPlus tPlus`, then the coordinates of `pPlus` and
`pMinus` are uniquely determined by the collar parameters `tMinus, tPlus`. -/
theorem collar_overlap_unique
    {pMinus : attachingBoundaryH} {pPlus : verticalBoundaryH} {tMinus tPlus : unitInterval}
    (h : collarMinus pMinus tMinus = collarPlus pPlus tPlus) :
    ‖pPlus.1.1.1‖ = 1 - (tMinus : ℝ) / 3 ∧
    ‖pMinus.1.2.1‖ = 1 - (tPlus : ℝ) / 3 ∧
    pPlus.1.1.1 = (1 - (tMinus : ℝ) / 3) • pMinus.1.1.1 ∧
    pMinus.1.2.1 = (1 - (tPlus : ℝ) / 3) • pPlus.1.2.1 := by
  have h1 : pPlus.1.1.1 = (1 - (tMinus : ℝ) / 3) • pMinus.1.1.1 :=
    (congrArg (fun q : StdHandle => q.1.1) h).symm
  have h2 : pMinus.1.2.1 = (1 - (tPlus : ℝ) / 3) • pPlus.1.2.1 :=
    congrArg (fun q : StdHandle => q.2.1) h
  have hbM := one_sub_div_three_bounds tMinus
  have hbP := one_sub_div_three_bounds tPlus
  have hposM : 0 ≤ 1 - (tMinus : ℝ) / 3 := by linarith [hbM.1]
  have hposP : 0 ≤ 1 - (tPlus : ℝ) / 3 := by linarith [hbP.1]
  have hpM : ‖pMinus.1.1.1‖ = 1 := pMinus.2
  have hpP : ‖pPlus.1.2.1‖ = 1 := pPlus.2
  have hn1 : ‖pPlus.1.1.1‖ = 1 - (tMinus : ℝ) / 3 := by
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hposM, hpM, mul_one]
  have hn2 : ‖pMinus.1.2.1‖ = 1 - (tPlus : ℝ) / 3 := by
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hposP, hpP, mul_one]
  exact ⟨hn1, hn2, h1, h2⟩

/-!
## Part 3: BKKPR §28.5 Perturbed Radii Construction (Lemma 28.17, Scholium 28.18, Lemma 28.19)
-/

lemma diam_handleGapClosedInterval (w : FinWord) :
    Metric.diam (Set.Icc (handleRadius (w ++ [true]) 0) (handleRadius (w ++ [false]) 1)) =
      (1 / 3 : ℝ) ^ (w.length + 2) := by
  rw [Real.diam_Icc (handleRadius_gap_lt w).le, handleRadius_gap_width]

lemma tendsto_handleGap_diam :
    Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ (n + 2)) Filter.atTop (𝓝 0) := by
  have h : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact h.comp (Filter.tendsto_add_atTop_nat 2)

/-- **Perturbed Radii Inside Gap Intervals (BKKPR §28.5)**:
For any family of finite counts `m : FinWord → ℕ`, there is a globally injective assignment
`d w j ∈ handleGapInterval w` (strictly increasing in `j` for each `w`), avoiding every
`handleInfRadius ω`, with closed gap interval diameters `(1 / 3) ^ (w.length + 2) → 0`. -/
theorem exists_perturbed_radii (m : FinWord → ℕ) :
    ∃ d : (w : FinWord) → Fin (m w) → ℝ,
      (∀ (w : FinWord) (j : Fin (m w)), d w j ∈ handleGapInterval w) ∧
      Function.Injective (fun p : Σ w : FinWord, Fin (m w) => d p.1 p.2) ∧
      (∀ w : FinWord, StrictMono (d w)) ∧
      (∀ (w : FinWord) (j : Fin (m w)) (ω : InfWord), d w j ≠ handleInfRadius ω) ∧
      (∀ w : FinWord,
        Metric.diam (Set.Icc (handleRadius (w ++ [true]) 0) (handleRadius (w ++ [false]) 1)) =
          (1 / 3 : ℝ) ^ (w.length + 2)) ∧
      Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ (n + 2)) Filter.atTop (𝓝 0) := by
  let d : (w : FinWord) → Fin (m w) → ℝ := fun w j =>
    handleRadius (w ++ [true]) 0 +
      ((j.1 : ℝ) + 1) / ((m w : ℝ) + 1) *
        (handleRadius (w ++ [false]) 1 - handleRadius (w ++ [true]) 0)
  have hmem : ∀ (w : FinWord) (j : Fin (m w)), d w j ∈ handleGapInterval w := by
    intro w j
    have hw : 0 < handleRadius (w ++ [false]) 1 - handleRadius (w ++ [true]) 0 :=
      sub_pos.mpr (handleRadius_gap_lt w)
    have hden : (0 : ℝ) < (m w : ℝ) + 1 := by positivity
    have hnum_pos : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
    have hnum_lt : (j.1 : ℝ) + 1 < (m w : ℝ) + 1 := by
      have hj : (j.1 : ℝ) < (m w : ℝ) := Nat.cast_lt.mpr j.2
      linarith
    have hfrac_pos : 0 < ((j.1 : ℝ) + 1) / ((m w : ℝ) + 1) := div_pos hnum_pos hden
    have hfrac_lt : ((j.1 : ℝ) + 1) / ((m w : ℝ) + 1) < 1 := (div_lt_one hden).mpr hnum_lt
    refine ⟨?_, ?_⟩
    · dsimp only [d]; nlinarith
    · dsimp only [d]; nlinarith
  have hstrict : ∀ w : FinWord, StrictMono (d w) := by
    intro w j₁ j₂ hlt
    have hw : 0 < handleRadius (w ++ [false]) 1 - handleRadius (w ++ [true]) 0 :=
      sub_pos.mpr (handleRadius_gap_lt w)
    have hden : (0 : ℝ) < (m w : ℝ) + 1 := by positivity
    have hj : (j₁.1 : ℝ) < (j₂.1 : ℝ) := Nat.cast_lt.mpr hlt
    have hfrac : ((j₁.1 : ℝ) + 1) / ((m w : ℝ) + 1) < ((j₂.1 : ℝ) + 1) / ((m w : ℝ) + 1) :=
      div_lt_div_of_pos_right (by linarith) hden
    dsimp only [d]
    nlinarith
  have hinj : Function.Injective (fun p : Σ w : FinWord, Fin (m w) => d p.1 p.2) := by
    rintro ⟨w₁, j₁⟩ ⟨w₂, j₂⟩ heq
    change d w₁ j₁ = d w₂ j₂ at heq
    by_cases hw : w₁ = w₂
    · subst hw
      have hj : j₁ = j₂ := (hstrict w₁).injective heq
      subst hj
      rfl
    · exfalso
      exact Set.disjoint_left.mp (handleGapInterval_pairwiseDisjoint hw)
        (hmem w₁ j₁) (heq ▸ hmem w₂ j₂)
  have havoid : ∀ (w : FinWord) (j : Fin (m w)) (ω : InfWord), d w j ≠ handleInfRadius ω := by
    intro w j ω heq
    exact handleInfRadius_not_mem_handleGapInterval ω w (heq ▸ hmem w j)
  exact ⟨d, hmem, hinj, hstrict, havoid, diam_handleGapClosedInterval, tendsto_handleGap_diam⟩

/-- Every gap interval `handleGapInterval u` is connected (`IsPreconnected`). -/
lemma isPreconnected_handleGapInterval (u : FinWord) :
    IsPreconnected (handleGapInterval u) :=
  isPreconnected_Ioo

/-- Because `handleGapInterval u` is connected and avoids `handleInfRadius ω`, it lies strictly on
one side of `handleInfRadius ω`. -/
theorem handleGapInterval_side_of_handleInfRadius (u : FinWord) (ω : InfWord) :
    (∀ r ∈ handleGapInterval u, r < handleInfRadius ω) ∨
    (∀ r ∈ handleGapInterval u, handleInfRadius ω < r) := by
  have hnot := handleInfRadius_not_mem_handleGapInterval ω u
  rw [handleGapInterval, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  rcases hnot with hle | hge
  · right
    intro r hr
    exact lt_of_le_of_lt hle hr.1
  · left
    intro r hr
    exact lt_of_lt_of_le hr.2 hge

/-- No gap interval `handleGapInterval u` can cross any Cantor-slice boundary `handleInfRadius ω`:
if it meets `(handleInfRadius ω₁, handleInfRadius ω₂)`, it lies wholly inside it. -/
theorem handleGapInterval_confinement_between_infWords
    (u : FinWord) (ω₁ ω₂ : InfWord)
    (hmeet : (handleGapInterval u ∩ Set.Ioo (handleInfRadius ω₁) (handleInfRadius ω₂)).Nonempty) :
    handleGapInterval u ⊆ Set.Ioo (handleInfRadius ω₁) (handleInfRadius ω₂) := by
  rcases hmeet with ⟨r₀, hr₀u, hr₀1, hr₀2⟩
  intro r hr
  constructor
  · rcases handleGapInterval_side_of_handleInfRadius u ω₁ with hlt | hgt
    · exact absurd (hlt r₀ hr₀u) (not_lt.mpr hr₀1.le)
    · exact hgt r hr
  · rcases handleGapInterval_side_of_handleInfRadius u ω₂ with hlt | hgt
    · exact hlt r hr
    · exact absurd (hgt r₀ hr₀u) (not_lt.mpr hr₀2.le)

/-- If `w` is a prefix of `u`, then `handleGapInterval u ⊆ handleCantorInterval w`. -/
theorem handleGapInterval_subset_handleCantorInterval_of_prefix
    {w u : FinWord} (hpref : w <+: u) :
    handleGapInterval u ⊆ handleCantorInterval w := by
  rcases hpref with ⟨t, rfl⟩
  exact (handleGapInterval_subset_handleCantorInterval (w ++ t)).trans
    (handleCantorInterval_subset w t)

/-- If `u` does not extend `w` (`¬ w <+: u`), then `handleGapInterval u` is completely disjoint
from `handleCantorInterval w`. -/
theorem handleGapInterval_disjoint_handleCantorInterval_of_not_prefix
    {w u : FinWord} (hnot : ¬ w <+: u) :
    Disjoint (handleGapInterval u) (handleCantorInterval w) := by
  rw [Set.disjoint_left]
  intro r hru hrw
  rw [mem_handleGapInterval_iff] at hru
  rw [mem_handleCantorInterval_iff] at hrw
  by_cases hup : u <+: w
  · rcases hup with ⟨t, rfl⟩
    cases t with
    | nil =>
      rw [List.append_nil] at hnot
      exact hnot (List.prefix_refl u)
    | cons b rest =>
      have hsub : cantorInterval (u ++ b :: rest) ⊆ cantorInterval (u ++ [b]) := by
        have heq : u ++ b :: rest = (u ++ [b]) ++ rest := by simp
        rw [heq]
        exact cantorInterval_append_subset (u ++ [b]) rest
      exact Set.disjoint_left.mp (openMiddleThird_disjoint_child u b) hru (hsub hrw)
  · set k := min u.length w.length
    have htake_ne : u.take k ≠ w.take k := by
      intro htake
      by_cases hle : u.length ≤ w.length
      · have hk : k = u.length := min_eq_left hle
        have hu : u.take k = u := by rw [hk]; exact List.take_length
        rw [← hu, htake] at hup
        exact hup (List.take_prefix k w)
      · have hk : k = w.length := min_eq_right (not_le.mp hle).le
        have hw : w.take k = w := by rw [hk]; exact List.take_length
        rw [← hw, ← htake] at hnot
        exact hnot (List.take_prefix k u)
    have hlu : (u.take k).length = k := List.length_take_of_le (min_le_left _ _)
    have hlw : (w.take k).length = k := List.length_take_of_le (min_le_right _ _)
    have hdisj := cantorInterval_disjoint_of_length_eq (hlu.trans hlw.symm) htake_ne
    have hsu : openMiddleThird u ⊆ cantorInterval (u.take k) := by
      refine (openMiddleThird_subset_cantorInterval u).trans ?_
      have h1 := cantorInterval_append_subset (u.take k) (u.drop k)
      rwa [List.take_append_drop] at h1
    have hsw : cantorInterval w ⊆ cantorInterval (w.take k) := by
      have h1 := cantorInterval_append_subset (w.take k) (w.drop k)
      rwa [List.take_append_drop] at h1
    exact Set.disjoint_left.mp hdisj (hsu hru) (hsw hrw)

/-- If `w.length < u.length`, the open Cantor interval `(r_u(1), r_u(0))` is completely disjoint
from the closed gap interval `[r_{w·1}(0), r_{w·0}(1)]`. -/
theorem handleCantorInterval_interior_disjoint_gapClosed_of_length_lt
    {w u : FinWord} (hlen : w.length < u.length) :
    Disjoint (Set.Ioo (handleRadius u 1) (handleRadius u 0))
      (Set.Icc (handleRadius (w ++ [true]) 0) (handleRadius (w ++ [false]) 1)) := by
  rw [Set.disjoint_left]
  intro r hru hrw
  by_cases hpref : w <+: u
  · rcases hpref with ⟨t, rfl⟩
    cases t with
    | nil => simp at hlen
    | cons b rest =>
      have hsub : handleCantorInterval (w ++ b :: rest) ⊆ handleCantorInterval (w ++ [b]) := by
        have heq : w ++ b :: rest = (w ++ [b]) ++ rest := by simp
        rw [heq]
        exact handleCantorInterval_subset (w ++ [b]) rest
      have h1_mem : handleRadius (w ++ b :: rest) 1 ∈ handleCantorInterval (w ++ [b]) :=
        hsub ⟨le_rfl, (handleRadius_strictAnti _ (by norm_num : (0 : ℝ) < 1)).le⟩
      have h0_mem : handleRadius (w ++ b :: rest) 0 ∈ handleCantorInterval (w ++ [b]) :=
        hsub ⟨(handleRadius_strictAnti _ (by norm_num : (0 : ℝ) < 1)).le, le_rfl⟩
      cases b
      · -- `handleRadius (w ++ [false]) 1 ≤ handleRadius u 1 < r`, contradicting `r ≤ handleRadius (w ++ [false]) 1`
        linarith [h1_mem.1, hru.1, hrw.2]
      · -- `r < handleRadius u 0 ≤ handleRadius (w ++ [true]) 0`, contradicting `handleRadius (w ++ [true]) 0 ≤ r`
        linarith [h0_mem.2, hru.2, hrw.1]
  · have htake_ne : u.take w.length ≠ w := by
      intro htake
      rw [← htake] at hpref
      exact hpref (List.take_prefix w.length u)
    have hlu : (u.take w.length).length = w.length := List.length_take_of_le hlen.le
    have hdisj := handleCantorInterval_disjoint_of_length_eq hlu htake_ne
    have hru' : r ∈ handleCantorInterval (u.take w.length) := by
      have hsub := handleCantorInterval_subset (u.take w.length) (u.drop w.length)
      rw [List.take_append_drop] at hsub
      exact hsub ⟨hru.1.le, hru.2.le⟩
    have hrw' : r ∈ handleCantorInterval w := by
      have h1 : handleRadius w 1 < handleRadius (w ++ [true]) 0 := by
        rw [handleRadius_one, handleRadius_append_true_zero]
        linarith [cantorWidth_pos w]
      have h2 : handleRadius (w ++ [false]) 1 < handleRadius w 0 := by
        rw [handleRadius_zero, handleRadius_append_false_one]
        linarith [cantorWidth_pos w]
      exact ⟨by linarith [hrw.1], by linarith [hrw.2]⟩
    exact Set.disjoint_left.mp hdisj hru' hrw'

/-- **BKKPR Lemma 28.19 (p. 434 — Perturbed Radius Confinement)**:
If a perturbation interval `I_u ⊆ (handleRadius u 1, handleRadius u 0)` (in particular any
`I_u ⊆ handleGapInterval u` or `[d̂_u, d_u]` satisfying Scholium 28.18) intersects the closed gap
interval `[handleRadius (w ++ [true]) 0, handleRadius (w ++ [false]) 1]`, then `u.length ≤ w.length`. -/
theorem perturbed_radius_confinement
    {w u : FinWord} {I_u : Set ℝ}
    (hIu : I_u ⊆ Set.Ioo (handleRadius u 1) (handleRadius u 0))
    (hmeet : (I_u ∩ Set.Icc (handleRadius (w ++ [true]) 0) (handleRadius (w ++ [false]) 1)).Nonempty) :
    u.length ≤ w.length := by
  by_contra hlt
  push Not at hlt
  rcases hmeet with ⟨r, hrI, hrw⟩
  exact Set.disjoint_left.mp
    (handleCantorInterval_interior_disjoint_gapClosed_of_length_lt hlt) (hIu hrI) hrw

/-! ### Exact BKKPR Lemma 28.17 & Scholium 28.18 Recursive Cantor Perturbation Pairs -/

private def posCodeFinWord : FinWord → ℕ
  | [] => 1
  | b :: w => 2 * posCodeFinWord w + if b then 1 else 0

private lemma posCodeFinWord_bounds (w : FinWord) :
    2 ^ w.length ≤ posCodeFinWord w ∧ posCodeFinWord w < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [posCodeFinWord]
  | cons b w ih =>
    simp only [posCodeFinWord, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma posCodeFinWord_pos (w : FinWord) : 1 ≤ posCodeFinWord w :=
  le_trans (Nat.one_le_two_pow) (posCodeFinWord_bounds w).1

private def decodePosFinWord (m : ℕ) : FinWord :=
  if h : m ≤ 1 then []
  else (decide (m % 2 = 1)) :: decodePosFinWord (m / 2)
termination_by m
decreasing_by omega

private lemma decodePos_posCode (w : FinWord) : decodePosFinWord (posCodeFinWord w) = w := by
  induction w with
  | nil =>
    rw [posCodeFinWord, decodePosFinWord]
    simp
  | cons b w ih =>
    have hpos := posCodeFinWord_pos w
    have hgt : ¬ posCodeFinWord (b :: w) ≤ 1 := by
      simp only [posCodeFinWord]
      cases b <;> simp <;> omega
    rw [decodePosFinWord]
    simp only [hgt, ↓reduceDIte]
    cases b
    · have hmod : posCodeFinWord (false :: w) % 2 = 0 := by simp [posCodeFinWord]
      have hdiv : posCodeFinWord (false :: w) / 2 = posCodeFinWord w := by
        simp [posCodeFinWord]
      simp [hmod, hdiv, ih]
    · have hmod : posCodeFinWord (true :: w) % 2 = 1 := by simp [posCodeFinWord]
      have hdiv : posCodeFinWord (true :: w) / 2 = posCodeFinWord w := by
        simp [posCodeFinWord]; omega
      simp [hmod, hdiv, ih]

private lemma posCode_decodePos (m : ℕ) (hm : 1 ≤ m) :
    posCodeFinWord (decodePosFinWord m) = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [decodePosFinWord]
    split_ifs with hle
    · have hm1 : m = 1 := by omega
      subst hm1
      rfl
    · have hdiv_pos : 1 ≤ m / 2 := by omega
      have hdiv_lt : m / 2 < m := by omega
      simp only [posCodeFinWord, ih (m / 2) hdiv_lt hdiv_pos]
      by_cases hpar : m % 2 = 1
      · simp [hpar]; omega
      · simp [hpar]; omega

private def encodeFinWord (w : FinWord) : ℕ := posCodeFinWord w - 1

private def decodeFinWord (n : ℕ) : FinWord := decodePosFinWord (n + 1)

private lemma decode_encode_finWord (w : FinWord) : decodeFinWord (encodeFinWord w) = w := by
  unfold decodeFinWord encodeFinWord
  rw [Nat.sub_add_cancel (posCodeFinWord_pos w)]
  exact decodePos_posCode w

private lemma encode_decode_finWord (n : ℕ) : encodeFinWord (decodeFinWord n) = n := by
  unfold encodeFinWord decodeFinWord
  rw [posCode_decodePos (n + 1) (Nat.succ_pos n)]
  omega

private lemma encodeFinWord_lt_of_length_lt {u v : FinWord} (h : u.length < v.length) :
    encodeFinWord u < encodeFinWord v := by
  unfold encodeFinWord
  have hu := posCodeFinWord_bounds u
  have hv := posCodeFinWord_bounds v
  have hpow : 2 ^ (u.length + 1) ≤ 2 ^ v.length :=
    Nat.pow_le_pow_right (by norm_num) h
  have h1 : 1 ≤ posCodeFinWord u := posCodeFinWord_pos u
  omega

private lemma handleInfRadius_ne_endpoints_of_non_ess_fin {ω : InfWord}
    (htrue : ∀ N : ℕ, ∃ n ≥ N, ω n = true)
    (hfalse : ∀ N : ℕ, ∃ n ≥ N, ω n = false) (v : FinWord) :
    handleInfRadius ω ≠ handleRadius v 0 ∧ handleInfRadius ω ≠ handleRadius v 1 := by
  constructor
  · intro heq
    have hc : cantorVal ω = cantorVal (prependWord v (fun _ => false)) := by
      rw [cantorVal_prependWord_false]
      rw [handleInfRadius, handleRadius_zero] at heq
      linarith
    have hω := cantorVal_injective hc
    obtain ⟨n, hn, hnt⟩ := htrue v.length
    have h1 := congrFun hω n
    have hnot : ¬ n < v.length := Nat.not_lt.mpr hn
    simp [prependWord, hnot, hnt] at h1
  · intro heq
    have hc : cantorVal ω = cantorVal (prependWord v (fun _ => true)) := by
      rw [cantorVal_prependWord_true]
      rw [handleInfRadius, handleRadius_one] at heq
      linarith
    have hω := cantorVal_injective hc
    obtain ⟨n, hn, hnf⟩ := hfalse v.length
    have h1 := congrFun hω n
    have hnot : ¬ n < v.length := Nat.not_lt.mpr hn
    simp [prependWord, hnot, hnf] at h1

private lemma exists_cantor_radius_above_avoiding (w : FinWord) (S : Finset ℝ) :
    ∃ ω : InfWord,
      (∀ N : ℕ, ∃ n ≥ N, ω n = true) ∧
      (∀ N : ℕ, ∃ n ≥ N, ω n = false) ∧
      handleRadius (w ++ [false]) 1 < handleInfRadius ω ∧
      handleInfRadius ω < handleRadius (w ++ [false]) 0 ∧
      ∀ y ∈ S, handleRadius (w ++ [false]) 1 < y → handleInfRadius ω < y := by
  let a := handleRadius (w ++ [false]) 1
  let b := handleRadius (w ++ [false]) 0
  have hab : a < b := handleRadius_strictAnti (w ++ [false]) (by norm_num : (0 : ℝ) < 1)
  let U : Finset ℝ := insert b (S.filter (fun y => a < y))
  have hU_ne : U.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  let M : ℝ := U.min' hU_ne
  have haM : a < M := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact hab
    · exact (Finset.mem_filter.mp hyS).2
  let ε : ℝ := 3 * (M - a)
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨ω, htrue, hfalse, _, hlo, hnear, hhi⟩ := exists_infWord_near_right (w ++ [false]) hε
  refine ⟨ω, htrue, hfalse, ?_, ?_, ?_⟩
  · rw [handleInfRadius, handleRadius_one]
    linarith
  · have hMb : M ≤ b := Finset.min'_le U b (Finset.mem_insert_self _ _)
    have hltM : handleInfRadius ω < M := by
      rw [handleInfRadius]
      dsimp only [ε, a] at hnear
      rw [handleRadius_one] at hnear
      linarith
    exact lt_of_lt_of_le hltM hMb
  · intro y hyS hay
    have hMy : M ≤ y := Finset.min'_le U y
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS, hay⟩))
    have hltM : handleInfRadius ω < M := by
      rw [handleInfRadius]
      dsimp only [ε, a] at hnear
      rw [handleRadius_one] at hnear
      linarith
    exact lt_of_lt_of_le hltM hMy

private lemma exists_cantor_radius_below_avoiding (w : FinWord) (S : Finset ℝ) :
    ∃ ω : InfWord,
      (∀ N : ℕ, ∃ n ≥ N, ω n = true) ∧
      (∀ N : ℕ, ∃ n ≥ N, ω n = false) ∧
      handleRadius (w ++ [true]) 1 < handleInfRadius ω ∧
      handleInfRadius ω < handleRadius (w ++ [true]) 0 ∧
      ∀ y ∈ S, y < handleRadius (w ++ [true]) 0 → y < handleInfRadius ω := by
  let a := handleRadius (w ++ [true]) 1
  let b := handleRadius (w ++ [true]) 0
  have hab : a < b := handleRadius_strictAnti (w ++ [true]) (by norm_num : (0 : ℝ) < 1)
  let L : Finset ℝ := insert a (S.filter (fun y => y < b))
  have hL_ne : L.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
  let M : ℝ := L.max' hL_ne
  have hMb : M < b := by
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact hab
    · exact (Finset.mem_filter.mp hyS).2
  let ε : ℝ := 3 * (b - M)
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨ω, htrue, hfalse, _, hlo, hnear, hhi⟩ := exists_infWord_near_left (w ++ [true]) hε
  refine ⟨ω, htrue, hfalse, ?_, ?_, ?_⟩
  · have haM : a ≤ M := Finset.le_max' L a (Finset.mem_insert_self _ _)
    have hgtM : M < handleInfRadius ω := by
      rw [handleInfRadius]
      dsimp only [ε, b] at hnear
      rw [handleRadius_zero] at hnear
      linarith
    exact lt_of_le_of_lt haM hgtM
  · rw [handleInfRadius, handleRadius_zero]
    linarith
  · intro y hyS hyb
    have hyM : y ≤ M := Finset.le_max' L y
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS, hyb⟩))
    have hgtM : M < handleInfRadius ω := by
      rw [handleInfRadius]
      dsimp only [ε, b] at hnear
      rw [handleRadius_zero] at hnear
      linarith
    exact lt_of_le_of_lt hyM hgtM

private structure PerturbStepData where
  seen : Finset ℝ
  ωHat : InfWord
  ωTop : InfWord

private def buildPerturbStep : ℕ → PerturbStepData
  | 0 =>
    let w := decodeFinWord 0
    let ωH := (exists_cantor_radius_below_avoiding w ∅).choose
    let ωT := (exists_cantor_radius_above_avoiding w ∅).choose
    ⟨∅, ωH, ωT⟩
  | n + 1 =>
    let prev := buildPerturbStep n
    let S := insert (handleInfRadius prev.ωHat) (insert (handleInfRadius prev.ωTop) prev.seen)
    let w := decodeFinWord (n + 1)
    let ωH := (exists_cantor_radius_below_avoiding w S).choose
    let ωT := (exists_cantor_radius_above_avoiding w S).choose
    ⟨S, ωH, ωT⟩

private lemma buildPerturbStep_seen_mono {m n : ℕ} (h : m ≤ n) :
    (buildPerturbStep m).seen ⊆ (buildPerturbStep n).seen := by
  induction h with
  | refl => exact Subset.rfl
  | @step n _ ih =>
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih hx))

private lemma buildPerturbStep_mem_seen_of_lt {m n : ℕ} (h : m < n) :
    handleInfRadius (buildPerturbStep m).ωHat ∈ (buildPerturbStep n).seen ∧
    handleInfRadius (buildPerturbStep m).ωTop ∈ (buildPerturbStep n).seen := by
  have h1 : m + 1 ≤ n := h
  have hsub := buildPerturbStep_seen_mono h1
  exact ⟨hsub (Finset.mem_insert_self _ _),
    hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩

/-- **BKKPR Lemma 28.17, Scholium 28.18, and Lemma 28.19 (pp. 431–434)**:
There exist non-endpoint Cantor-set perturbation radii `dHat, dTop : FinWord → ℝ` (realized by
non-essentially-finite infinite binary words `ωHat, ωTop`) such that:
1. `dHat w ∈ (r_{w·1}(1), r_{w·1}(0))` and `dTop w ∈ (r_{w·0}(1), r_{w·0}(0))`;
2. **Scholium 28.18**: `[dHat w, dTop w] ⊆ (r_w(1), r_w(0))`;
3. All perturbation radii `{dHat w, dTop w}` are pairwise distinct;
4. **Lemma 28.17 Nesting**: if `dHat u` or `dTop u` lies in `(dHat w, dTop w)`, then
   `w.length < u.length` and `[dHat u, dTop u] ⊆ (dHat w, dTop w)`;
5. **Lemma 28.19 Confinement**: if `[dHat u, dTop u]` meets `[r_{w·1}(0), r_{w·0}(1)]`,
   then `u.length ≤ w.length`. -/
theorem exists_cantor_perturbation_pairs :
    ∃ (ωHat ωTop : FinWord → InfWord),
      let dHat : FinWord → ℝ := fun w => handleInfRadius (ωHat w)
      let dTop : FinWord → ℝ := fun w => handleInfRadius (ωTop w)
      (∀ w, (∀ N, ∃ n ≥ N, ωHat w n = true) ∧ (∀ N, ∃ n ≥ N, ωHat w n = false)) ∧
      (∀ w, (∀ N, ∃ n ≥ N, ωTop w n = true) ∧ (∀ N, ∃ n ≥ N, ωTop w n = false)) ∧
      (∀ w, handleRadius (w ++ [true]) 1 < dHat w ∧ dHat w < handleRadius (w ++ [true]) 0) ∧
      (∀ w, handleRadius (w ++ [false]) 1 < dTop w ∧ dTop w < handleRadius (w ++ [false]) 0) ∧
      (∀ w, Set.Icc (dHat w) (dTop w) ⊆ Set.Ioo (handleRadius w 1) (handleRadius w 0)) ∧
      (Function.Injective dHat ∧ Function.Injective dTop ∧ ∀ u w, dHat u ≠ dTop w) ∧
      (∀ u w, (dHat u ∈ Set.Ioo (dHat w) (dTop w) ∨ dTop u ∈ Set.Ioo (dHat w) (dTop w)) →
        w.length < u.length ∧ Set.Icc (dHat u) (dTop u) ⊆ Set.Ioo (dHat w) (dTop w)) ∧
      (∀ u w,
        (Set.Icc (dHat u) (dTop u) ∩
          Set.Icc (handleRadius (w ++ [true]) 0) (handleRadius (w ++ [false]) 1)).Nonempty →
        u.length ≤ w.length) := by
  let ωHat : FinWord → InfWord := fun w => (buildPerturbStep (encodeFinWord w)).ωHat
  let ωTop : FinWord → InfWord := fun w => (buildPerturbStep (encodeFinWord w)).ωTop
  let dHat : FinWord → ℝ := fun w => handleInfRadius (ωHat w)
  let dTop : FinWord → ℝ := fun w => handleInfRadius (ωTop w)
  have hstepHat : ∀ n : ℕ,
      let w := decodeFinWord n
      (∀ N, ∃ k ≥ N, (buildPerturbStep n).ωHat k = true) ∧
      (∀ N, ∃ k ≥ N, (buildPerturbStep n).ωHat k = false) ∧
      handleRadius (w ++ [true]) 1 < handleInfRadius (buildPerturbStep n).ωHat ∧
      handleInfRadius (buildPerturbStep n).ωHat < handleRadius (w ++ [true]) 0 ∧
      ∀ y ∈ (buildPerturbStep n).seen, y < handleRadius (w ++ [true]) 0 →
        y < handleInfRadius (buildPerturbStep n).ωHat := by
    intro n
    cases n with
    | zero =>
      exact (exists_cantor_radius_below_avoiding (decodeFinWord 0) ∅).choose_spec
    | succ n =>
      exact (exists_cantor_radius_below_avoiding (decodeFinWord (n + 1)) _).choose_spec
  have hstepTop : ∀ n : ℕ,
      let w := decodeFinWord n
      (∀ N, ∃ k ≥ N, (buildPerturbStep n).ωTop k = true) ∧
      (∀ N, ∃ k ≥ N, (buildPerturbStep n).ωTop k = false) ∧
      handleRadius (w ++ [false]) 1 < handleInfRadius (buildPerturbStep n).ωTop ∧
      handleInfRadius (buildPerturbStep n).ωTop < handleRadius (w ++ [false]) 0 ∧
      ∀ y ∈ (buildPerturbStep n).seen, handleRadius (w ++ [false]) 1 < y →
        handleInfRadius (buildPerturbStep n).ωTop < y := by
    intro n
    cases n with
    | zero =>
      exact (exists_cantor_radius_above_avoiding (decodeFinWord 0) ∅).choose_spec
    | succ n =>
      exact (exists_cantor_radius_above_avoiding (decodeFinWord (n + 1)) _).choose_spec
  have hHat_spec : ∀ w : FinWord,
      (∀ N, ∃ k ≥ N, ωHat w k = true) ∧
      (∀ N, ∃ k ≥ N, ωHat w k = false) ∧
      handleRadius (w ++ [true]) 1 < dHat w ∧
      dHat w < handleRadius (w ++ [true]) 0 ∧
      ∀ y ∈ (buildPerturbStep (encodeFinWord w)).seen, y < handleRadius (w ++ [true]) 0 →
        y < dHat w := by
    intro w
    simpa [ωHat, dHat, decode_encode_finWord] using hstepHat (encodeFinWord w)
  have hTop_spec : ∀ w : FinWord,
      (∀ N, ∃ k ≥ N, ωTop w k = true) ∧
      (∀ N, ∃ k ≥ N, ωTop w k = false) ∧
      handleRadius (w ++ [false]) 1 < dTop w ∧
      dTop w < handleRadius (w ++ [false]) 0 ∧
      ∀ y ∈ (buildPerturbStep (encodeFinWord w)).seen, handleRadius (w ++ [false]) 1 < y →
        dTop w < y := by
    intro w
    simpa [ωTop, dTop, decode_encode_finWord] using hstepTop (encodeFinWord w)
  -- Non-endpoint Cantor points lie strictly outside `[r_{v·1}(0), r_{v·0}(1)]`.
  have houtside_gap : ∀ (ω : InfWord),
      (∀ N, ∃ k ≥ N, ω k = true) → (∀ N, ∃ k ≥ N, ω k = false) →
      ∀ v : FinWord,
        handleInfRadius ω < handleRadius (v ++ [true]) 0 ∨
        handleRadius (v ++ [false]) 1 < handleInfRadius ω := by
    intro ω htr hfa v
    have hnot := handleInfRadius_not_mem_handleGapInterval ω v
    rw [handleGapInterval, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hle | hge
    · left
      exact lt_of_le_of_ne hle (handleInfRadius_ne_endpoints_of_non_ess_fin htr hfa (v ++ [true])).1
    · right
      exact lt_of_le_of_ne hge (handleInfRadius_ne_endpoints_of_non_ess_fin htr hfa (v ++ [false])).2.symm
  -- No earlier radius lies in `[dHat w, dTop w]`.
  have hearlier_out : ∀ u w : FinWord, encodeFinWord u < encodeFinWord w →
      dHat u ∉ Set.Icc (dHat w) (dTop w) ∧ dTop u ∉ Set.Icc (dHat w) (dTop w) := by
    intro u w hlt
    have hseen := buildPerturbStep_mem_seen_of_lt hlt
    constructor
    · intro hmem
      rcases houtside_gap (ωHat u) (hHat_spec u).1 (hHat_spec u).2.1 w with h1 | h2
      · linarith [(hHat_spec w).2.2.2.2 (dHat u) hseen.1 h1, hmem.1]
      · linarith [(hTop_spec w).2.2.2.2 (dHat u) hseen.1 h2, hmem.2]
    · intro hmem
      rcases houtside_gap (ωTop u) (hTop_spec u).1 (hTop_spec u).2.1 w with h1 | h2
      · linarith [(hHat_spec w).2.2.2.2 (dTop u) hseen.2 h1, hmem.1]
      · linarith [(hTop_spec w).2.2.2.2 (dTop u) hseen.2 h2, hmem.2]
  have hdHat_lt_dTop : ∀ w : FinWord, dHat w < dTop w := fun w =>
    lt_trans (hHat_spec w).2.2.2.1 (lt_trans (handleRadius_gap_lt w) (hTop_spec w).2.2.1)
  have hscholium : ∀ w : FinWord,
      Set.Icc (dHat w) (dTop w) ⊆ Set.Ioo (handleRadius w 1) (handleRadius w 0) := by
    intro w r hr
    constructor
    · rw [← handleRadius_append_true_one]
      exact lt_of_lt_of_le (hHat_spec w).2.2.1 hr.1
    · rw [← handleRadius_append_false_zero]
      exact lt_of_le_of_lt hr.2 (hTop_spec w).2.2.2.1
  have hinj_all : Function.Injective dHat ∧ Function.Injective dTop ∧ ∀ u w, dHat u ≠ dTop w := by
    refine ⟨?_, ?_, ?_⟩
    · intro u w heq
      by_contra hne
      have hne_code : encodeFinWord u ≠ encodeFinWord w := fun h => by
        have := congrArg decodeFinWord h
        rw [decode_encode_finWord, decode_encode_finWord] at this
        exact hne this
      rcases lt_or_gt_of_ne hne_code with hlt | hgt
      · exact (hearlier_out u w hlt).1 ⟨heq.symm.le, heq.symm ▸ (hdHat_lt_dTop w).le⟩
      · exact (hearlier_out w u hgt).1 ⟨heq.le, heq ▸ (hdHat_lt_dTop u).le⟩
    · intro u w heq
      by_contra hne
      have hne_code : encodeFinWord u ≠ encodeFinWord w := fun h => by
        have := congrArg decodeFinWord h
        rw [decode_encode_finWord, decode_encode_finWord] at this
        exact hne this
      rcases lt_or_gt_of_ne hne_code with hlt | hgt
      · exact (hearlier_out u w hlt).2 ⟨heq ▸ (hdHat_lt_dTop w).le, heq.le⟩
      · exact (hearlier_out w u hgt).2 ⟨heq.symm ▸ (hdHat_lt_dTop u).le, heq.symm.le⟩
    · intro u w heq
      by_cases huw : u = w
      · subst huw
        linarith [hdHat_lt_dTop u]
      · have hne_code : encodeFinWord u ≠ encodeFinWord w := fun h => by
          have := congrArg decodeFinWord h
          rw [decode_encode_finWord, decode_encode_finWord] at this
          exact huw this
        rcases lt_or_gt_of_ne hne_code with hlt | hgt
        · exact (hearlier_out u w hlt).1 ⟨heq ▸ (hdHat_lt_dTop w).le, heq.le⟩
        · exact (hearlier_out w u hgt).2 ⟨heq.le, heq ▸ (hdHat_lt_dTop u).le⟩
  have hnest : ∀ u w,
      (dHat u ∈ Set.Ioo (dHat w) (dTop w) ∨ dTop u ∈ Set.Ioo (dHat w) (dTop w)) →
      w.length < u.length ∧ Set.Icc (dHat u) (dTop u) ⊆ Set.Ioo (dHat w) (dTop w) := by
    intro u w hmem
    have huw : u ≠ w := by
      rintro rfl
      rcases hmem with h | h <;> linarith [h.1, h.2]
    have hcode_lt : encodeFinWord w < encodeFinWord u := by
      by_contra hnot
      have hle : encodeFinWord u ≤ encodeFinWord w := not_lt.mp hnot
      have hne_code : encodeFinWord u ≠ encodeFinWord w := fun h => by
        have := congrArg decodeFinWord h
        rw [decode_encode_finWord, decode_encode_finWord] at this
        exact huw this
      have hlt := lt_of_le_of_ne hle hne_code
      rcases hmem with h | h
      · exact (hearlier_out u w hlt).1 ⟨h.1.le, h.2.le⟩
      · exact (hearlier_out u w hlt).2 ⟨h.1.le, h.2.le⟩
    have hlen_lt : w.length < u.length := by
      by_contra hnot
      have hle : u.length ≤ w.length := not_lt.mp hnot
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact not_lt.mpr hcode_lt.le (encodeFinWord_lt_of_length_lt hlt)
      · have hdisj := handleCantorInterval_disjoint_of_length_eq heq huw
        rcases hmem with h | h
        · have hu' : dHat u ∈ handleCantorInterval u := by
            have hs := hscholium u ⟨le_rfl, (hdHat_lt_dTop u).le⟩
            exact ⟨hs.1.le, hs.2.le⟩
          have hw' : dHat u ∈ handleCantorInterval w := by
            have hs := hscholium w ⟨h.1.le, h.2.le⟩
            exact ⟨hs.1.le, hs.2.le⟩
          exact Set.disjoint_left.mp hdisj hu' hw'
        · have hu' : dTop u ∈ handleCantorInterval u := by
            have hs := hscholium u ⟨(hdHat_lt_dTop u).le, le_rfl⟩
            exact ⟨hs.1.le, hs.2.le⟩
          have hw' : dTop u ∈ handleCantorInterval w := by
            have hs := hscholium w ⟨h.1.le, h.2.le⟩
            exact ⟨hs.1.le, hs.2.le⟩
          exact Set.disjoint_left.mp hdisj hu' hw'
    have hseen := buildPerturbStep_mem_seen_of_lt hcode_lt
    have hsub : Set.Icc (dHat u) (dTop u) ⊆ Set.Ioo (dHat w) (dTop w) := by
      have h1 := houtside_gap (ωHat w) (hHat_spec w).1 (hHat_spec w).2.1 u
      have h2 := houtside_gap (ωTop w) (hTop_spec w).1 (hTop_spec w).2.1 u
      have hlt_u : dHat w < dHat u ∧ dTop u < dTop w := by
        rcases h1 with h1a | h1b
        · rcases h2 with h2a | h2b
          · have hgt := (hHat_spec u).2.2.2.2 (dTop w) hseen.2 h2a
            exfalso
            rcases hmem with h | h <;> linarith [h.1, h.2, hdHat_lt_dTop u]
          · exact ⟨(hHat_spec u).2.2.2.2 (dHat w) hseen.1 h1a,
              (hTop_spec u).2.2.2.2 (dTop w) hseen.2 h2b⟩
        · have hlt := (hTop_spec u).2.2.2.2 (dHat w) hseen.1 h1b
          exfalso
          rcases hmem with h | h <;> linarith [h.1, h.2, hdHat_lt_dTop u]
      intro r hr
      exact ⟨lt_of_lt_of_le hlt_u.1 hr.1, lt_of_le_of_lt hr.2 hlt_u.2⟩
    exact ⟨hlen_lt, hsub⟩
  refine ⟨ωHat, ωTop,
    fun w => ⟨(hHat_spec w).1, (hHat_spec w).2.1⟩,
    fun w => ⟨(hTop_spec w).1, (hTop_spec w).2.1⟩,
    fun w => ⟨(hHat_spec w).2.2.1, (hHat_spec w).2.2.2.1⟩,
    fun w => ⟨(hTop_spec w).2.2.1, (hTop_spec w).2.2.2.1⟩,
    hscholium, hinj_all, hnest,
    fun u w hmeet => perturbed_radius_confinement (hscholium u) hmeet⟩

/-!
## Part 4: BKKPR §28.6.3 Metric Invariance of Nullity (Lemma 28.22) &
Local Avoidance Nowhere-Dense Criterion (Proposition 28.23)
-/

/-- **BKKPR Lemma 28.22 (homeomorphism form, p. 438)**:
A homeomorphism `f : X ≃ₜ Y` between compact metric spaces preserves null collections. -/
theorem isNullCollection_image_of_homeomorph
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (f : X ≃ₜ Y) (𝒞 : Set (Set X)) :
    IsNullCollection 𝒞 ↔ IsNullCollection ((fun S => f '' S) '' 𝒞) := by
  constructor
  · intro hC
    exact hC.image_of_uniformContinuous
      (CompactSpace.uniformContinuous_of_continuous f.continuous)
      (fun _ _ => isBounded_of_compactSpace)
  · intro hImg
    have hback := hImg.image_of_uniformContinuous
      (CompactSpace.uniformContinuous_of_continuous f.symm.continuous)
      (fun _ _ => isBounded_of_compactSpace)
    have heq : ((fun T => f.symm '' T) '' ((fun S => f '' S) '' 𝒞)) = 𝒞 := by
      ext S
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨S', hS', rfl⟩, rfl⟩
        simpa [Set.image_image, Homeomorph.symm_apply_apply] using hS'
      · intro hS
        refine ⟨f '' S, ⟨S, hS, rfl⟩, ?_⟩
        simp [Set.image_image, Homeomorph.symm_apply_apply]
    rwa [heq] at hback

/-- **BKKPR Lemma 28.22 (change of metric form, p. 438)**:
If `m₁, m₂` are two metrics on a compact space `X` inducing the same topology, then a collection
`𝒞` of subsets of `X` is null with respect to `m₁` iff it is null with respect to `m₂`. -/
theorem isNullCollection_iff_of_topology_eq
    {X : Type*} (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace)
    (𝒞 : Set (Set X)) :
    @IsNullCollection X m₁.toPseudoMetricSpace 𝒞 ↔
    @IsNullCollection X m₂.toPseudoMetricSpace 𝒞 := by
  have helper : ∀ (ma mb : MetricSpace X)
      (h : ma.toUniformSpace.toTopologicalSpace = mb.toUniformSpace.toTopologicalSpace)
      (hc : @CompactSpace X ma.toUniformSpace.toTopologicalSpace),
      @IsNullCollection X ma.toPseudoMetricSpace 𝒞 →
      @IsNullCollection X mb.toPseudoMetricSpace 𝒞 := by
    intro ma mb h hc hC
    have hcont : @Continuous X X ma.toUniformSpace.toTopologicalSpace
        mb.toUniformSpace.toTopologicalSpace id := by
      rw [h]
      exact @continuous_id X mb.toUniformSpace.toTopologicalSpace
    have huc : @UniformContinuous X X ma.toUniformSpace mb.toUniformSpace id :=
      @CompactSpace.uniformContinuous_of_continuous X X ma.toUniformSpace mb.toUniformSpace
        hc id hcont
    have hbd : ∀ S ∈ 𝒞, @Bornology.IsBounded X ma.toPseudoMetricSpace.toBornology S :=
      fun S _ => @isBounded_of_compactSpace X S ma.toPseudoMetricSpace hc
    have himg := @IsNullCollection.image_of_uniformContinuous X X
      ma.toPseudoMetricSpace mb.toPseudoMetricSpace id huc 𝒞 hC hbd
    have hid : ((fun S : Set X => id '' S) '' 𝒞) = 𝒞 := by
      ext S
      simp
    rwa [hid] at himg
  have hcomp₂ : @CompactSpace X m₂.toUniformSpace.toTopologicalSpace := htop ▸ hcomp
  exact ⟨helper m₁ m₂ htop hcomp, helper m₂ m₁ htop.symm hcomp₂⟩

/-- **BKKPR Proposition 28.23 (full elements-image form, pp. 438–439)**:
If `D` is a decomposition of any topological space `X` such that every open neighborhood `U` of
every decomposition element `Δ ∈ D.elements` contains a nonempty open subset `V ⊆ U` disjoint
from every `Δ' ∈ D.elements`, then `D.proj '' (⋃ Δ ∈ D.elements, Δ)` is nowhere dense in
`D.QuotSpace`. -/
theorem isNowhereDense_elementsImage_of_local_avoidance
    {X : Type*} [TopologicalSpace X]
    (D : Decomposition X)
    (havoid : ∀ Δ ∈ D.elements, ∀ U : Set X, IsOpen U → Δ ⊆ U →
      ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ Δ' ∈ D.elements, Disjoint V Δ') :
    IsNowhereDense (D.proj '' (⋃ Δ ∈ D.elements, Δ)) := by
  let A : Set D.QuotSpace := D.proj '' (⋃ Δ ∈ D.elements, Δ)
  change interior (closure A) = ∅
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let W : Set D.QuotSpace := interior (closure A)
  have hW_open : IsOpen W := isOpen_interior
  have hW_sub : W ⊆ closure A := interior_subset
  have hx_cl : x ∈ closure A := hW_sub hx
  -- Since `x ∈ W ∩ closure A` and `W` is open, `W` meets `A`.
  obtain ⟨q, hqW, hqA⟩ := mem_closure_iff.mp hx_cl W hW_open hx
  rcases hqA with ⟨z, hzU, rfl⟩
  rcases Set.mem_iUnion₂.mp hzU with ⟨Δ, hΔ, hzΔ⟩
  -- `D.proj ⁻¹' W` is an open neighborhood of `Δ`.
  let U : Set X := D.proj ⁻¹' W
  have hU_open : IsOpen U := hW_open.preimage D.proj_continuous
  have hΔU : Δ ⊆ U := by
    intro w hwΔ
    have hproj_eq : D.proj w = D.proj z := D.proj_eq_iff.mpr (Or.inr ⟨Δ, hΔ, hwΔ, hzΔ⟩)
    show D.proj w ∈ W
    rwa [hproj_eq]
  -- By local avoidance, find nonempty open `V ⊆ U` avoiding all elements of `D.elements`.
  obtain ⟨V, hV_open, ⟨y, hyV⟩, hVU, hV_disj⟩ := havoid Δ hΔ U hU_open hΔU
  -- `V` is `D`-saturated, so `D.proj '' V` is open in `D.QuotSpace`.
  have hV_sat : D.proj ⁻¹' (D.proj '' V) = V := by
    ext w
    constructor
    · rintro ⟨v, hvV, hrel⟩
      rcases D.proj_eq_iff.mp hrel with rfl | ⟨Δ', hΔ', hvΔ', _⟩
      · exact hvV
      · exact False.elim (Set.disjoint_left.mp (hV_disj Δ' hΔ') hvV hvΔ')
    · intro hwV
      exact ⟨w, hwV, rfl⟩
  have hprojV_open : IsOpen (D.proj '' V) := by
    rw [D.isOpen_iff_preimage, hV_sat]
    exact hV_open
  -- `D.proj '' V` is disjoint from `A`.
  have hprojV_disj : Disjoint (D.proj '' V) A := by
    rw [Set.disjoint_left]
    rintro p ⟨v, hvV, rfl⟩ ⟨w, hwU, hrel⟩
    rcases Set.mem_iUnion₂.mp hwU with ⟨Δ', hΔ', hwΔ'⟩
    rcases D.proj_eq_iff.mp hrel with rfl | ⟨Δ'', hΔ'', _, hvΔ''⟩
    · exact Set.disjoint_left.mp (hV_disj Δ' hΔ') hvV hwΔ'
    · exact Set.disjoint_left.mp (hV_disj Δ'' hΔ'') hvV hvΔ''
  -- Therefore `D.proj y ∈ D.proj '' V ⊆ W ⊆ closure A` cannot be a limit point of `A`.
  have hy_not_cl : D.proj y ∉ closure A := by
    intro hy_cl
    obtain ⟨p, hpV, hpA⟩ := mem_closure_iff.mp hy_cl (D.proj '' V) hprojV_open ⟨y, hyV, rfl⟩
    exact Set.disjoint_left.mp hprojV_disj hpV hpA
  have hyW : D.proj y ∈ W := hVU hyV
  exact hy_not_cl (hW_sub hyW)

/-- **BKKPR Proposition 28.23 (singular image form, pp. 438–439)**:
Under the local avoidance hypothesis on `D : Decomposition X`, the singular image
`{y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial}` is nowhere dense in `D.QuotSpace`. -/
theorem isNowhereDense_singularImage_of_local_avoidance
    {X : Type*} [TopologicalSpace X]
    (D : Decomposition X)
    (havoid : ∀ Δ ∈ D.elements, ∀ U : Set X, IsOpen U → Δ ⊆ U →
      ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ Δ' ∈ D.elements, Disjoint V Δ') :
    IsNowhereDense {y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial} := by
  have hsub : {y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial} ⊆
      D.proj '' (⋃ Δ ∈ D.elements, Δ) := by
    intro q hq
    rcases D.preimage_proj_singleton_eq_or_singleton q with ⟨Δ, hΔ, hfib⟩ | ⟨z, hfib⟩
    · have hne : Δ.Nonempty := by
        rw [← hfib]
        exact hq.nonempty
      rcases hne with ⟨z, hzΔ⟩
      have hzq : D.proj z = q := by
        have : z ∈ D.proj ⁻¹' {q} := hfib ▸ hzΔ
        exact this
      exact ⟨z, Set.mem_iUnion₂.mpr ⟨Δ, hΔ, hzΔ⟩, hzq⟩
    · exfalso
      change (D.proj ⁻¹' {q}).Nontrivial at hq
      rw [hfib] at hq
      exact Set.not_nontrivial_singleton hq
  have hnd := isNowhereDense_elementsImage_of_local_avoidance D havoid
  change interior (closure {y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial}) = ∅
  exact Set.eq_empty_of_subset_empty ((interior_mono (closure_mono hsub)).trans hnd.subset)

/-!
## Part 5: BKKPR Lemma 28.20 Abstract Common Quotient Theorem (`holes_gaps_common_quotient`)
-/

/-- **BKKPR Lemma 28.20 connectedness criterion (p. 435)**:
In a connected space `S`, if `Design_S` is nonempty and `U` is a nonempty open subset disjoint
from `Design_S` with `closure U ⊆ U ∪ Design_S` (e.g., any connected component of `S \ Design_S`
in a locally connected space), then `closure U` must meet `Design_S`. -/
theorem closure_component_inter_nonempty
    {S : Type*} [TopologicalSpace S] [ConnectedSpace S]
    {Design_S U : Set S}
    (hD_ne : Design_S.Nonempty) (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hdisj : Disjoint U Design_S) (hcl_sub : closure U ⊆ U ∪ Design_S) :
    (closure U ∩ Design_S).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    rcases hcl_sub hx with hxU | hxD
    · exact hxU
    · exfalso
      have : x ∈ closure U ∩ Design_S := ⟨hx, hxD⟩
      rw [hempty] at this
      exact this
  have hclopen : IsClopen U := ⟨hU_closed, hU_open⟩
  rcases isClopen_iff.mp hclopen with hU_emp | hU_univ
  · rcases hU_ne with ⟨x, hx⟩
    rw [hU_emp] at hx
    exact hx
  · rcases hD_ne with ⟨d, hd⟩
    exact Set.disjoint_left.mp hdisj (by rw [hU_univ]; trivial) hd

/-- The decomposition of a closed design subset `Design_S ⊆ S` induced by intersecting each element
of `G : Decomposition S` with `Design_S` (the abstract design decomposition `𝒟` of BKKPR §28.5). -/
def designRestrictedDecomposition {S : Type*} (G : Decomposition S) (Design_S : Set S) :
    Decomposition Design_S where
  elements := (fun Δ : Set S => ((↑) : Design_S → S) ⁻¹' Δ) '' G.elements
  pairwiseDisjoint := by
    rintro _ ⟨Δ₁, hΔ₁, rfl⟩ _ ⟨Δ₂, hΔ₂, rfl⟩ hne
    have hΔ_ne : Δ₁ ≠ Δ₂ := fun h => hne (congrArg _ h)
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro d hd₁ hd₂
    exact Set.disjoint_left.mp (G.pairwiseDisjoint hΔ₁ hΔ₂ hΔ_ne) hd₁ hd₂

/-- **BKKPR Lemma 28.20 (Abstract Common Quotient Theorem, pp. 435–436)**:
Given compact Hausdorff spaces `S` and `H`, closed design subsets `Design_S ⊆ S` and
`Design_H ⊆ H`, a design homeomorphism `Ψ : Design_S ≃ₜ Design_H`, and USC decompositions `G` of
`S` and `H_dec` of `H` whose elements correspond via a bijection `Φ_el : G.elements ≃ H_dec.elements`
compatible with `Ψ` on the design and covering the complements of the designs (with each element
meeting the design), `Ψ` and `Φ_el` induce a canonical homeomorphism
`commonQuotientHomeo : G.QuotSpace ≃ₜ H_dec.QuotSpace` satisfying
`commonQuotientHomeo (G.proj x) = H_dec.proj (Ψ x)` for all `x ∈ Design_S`. -/
noncomputable def holes_gaps_common_quotient
    {S H : Type*} [TopologicalSpace S] [TopologicalSpace H]
    [CompactSpace S] [CompactSpace H] [T2Space S] [T2Space H]
    {Design_S : Set S} {Design_H : Set H}
    (hDS_closed : IsClosed Design_S) (hDH_closed : IsClosed Design_H)
    (Ψ : Design_S ≃ₜ Design_H)
    (G : Decomposition S) (hG : G.IsUSC)
    (H_dec : Decomposition H) (hH : H_dec.IsUSC)
    (Φ_el : G.elements ≃ H_dec.elements)
    (hΦ_compat : ∀ (x : Design_S) (Δ : G.elements), x.1 ∈ Δ.1 ↔ (Ψ x).1 ∈ (Φ_el Δ).1)
    (hG_cover : ∀ x : S, x ∉ Design_S → ∃ Δ ∈ G.elements, x ∈ Δ)
    (hH_cover : ∀ y : H, y ∉ Design_H → ∃ Δ ∈ H_dec.elements, y ∈ Δ)
    (hG_meet : ∀ Δ ∈ G.elements, (Δ ∩ Design_S).Nonempty) :
    { commonQuotientHomeo : G.QuotSpace ≃ₜ H_dec.QuotSpace //
      (∀ x : Design_S, commonQuotientHomeo (G.proj x.1) = H_dec.proj (Ψ x).1) ∧
      (∀ (Δ : G.elements), ∀ x ∈ Δ.1, ∀ y ∈ (Φ_el Δ).1,
        commonQuotientHomeo (G.proj x) = H_dec.proj y) } := by
  haveI : T2Space G.QuotSpace := G.t2Space_quotSpace hG
  haveI : T2Space H_dec.QuotSpace := H_dec.t2Space_quotSpace hH
  have hH_meet : ∀ Δ' ∈ H_dec.elements, (Δ' ∩ Design_H).Nonempty := by
    intro Δ' hΔ'
    let Δ := Φ_el.symm ⟨Δ', hΔ'⟩
    obtain ⟨x, hxΔ, hxD⟩ := hG_meet Δ.1 Δ.2
    have hmem : (Ψ ⟨x, hxD⟩).1 ∈ (Φ_el Δ).1 := (hΦ_compat ⟨x, hxD⟩ Δ).mp hxΔ
    have hEq : (Φ_el Δ).1 = Δ' := congrArg Subtype.val (Φ_el.apply_symm_apply ⟨Δ', hΔ'⟩)
    exact ⟨(Ψ ⟨x, hxD⟩).1, hEq ▸ hmem, (Ψ ⟨x, hxD⟩).2⟩
  have hcover_S : ∀ x : S, ∃ d : Design_S, G.setoid.r x d.1 := by
    intro x
    by_cases hx : x ∈ Design_S
    · exact ⟨⟨x, hx⟩, Or.inl rfl⟩
    · obtain ⟨Δ, hΔ, hxΔ⟩ := hG_cover x hx
      obtain ⟨d, hdΔ, hdD⟩ := hG_meet Δ hΔ
      exact ⟨⟨d, hdD⟩, Or.inr ⟨Δ, hΔ, hxΔ, hdΔ⟩⟩
  have hcover_H : ∀ y : H, ∃ d : Design_H, H_dec.setoid.r y d.1 := by
    intro y
    by_cases hy : y ∈ Design_H
    · exact ⟨⟨y, hy⟩, Or.inl rfl⟩
    · obtain ⟨Δ', hΔ', hyΔ'⟩ := hH_cover y hy
      obtain ⟨d, hdΔ', hdD⟩ := hH_meet Δ' hΔ'
      exact ⟨⟨d, hdD⟩, Or.inr ⟨Δ', hΔ', hyΔ', hdΔ'⟩⟩
  have hcompat : ∀ d₁ d₂ : Design_S,
      G.setoid.r d₁.1 d₂.1 ↔ H_dec.setoid.r (Ψ d₁).1 (Ψ d₂).1 := by
    intro d₁ d₂
    change G.rel d₁.1 d₂.1 ↔ H_dec.rel (Ψ d₁).1 (Ψ d₂).1
    unfold Decomposition.rel
    constructor
    · rintro (heq | ⟨Δ, hΔ, h1, h2⟩)
      · left
        have hd : d₁ = d₂ := Subtype.ext heq
        rw [hd]
      · right
        exact ⟨(Φ_el ⟨Δ, hΔ⟩).1, (Φ_el ⟨Δ, hΔ⟩).2,
          (hΦ_compat d₁ ⟨Δ, hΔ⟩).mp h1, (hΦ_compat d₂ ⟨Δ, hΔ⟩).mp h2⟩
    · rintro (heq | ⟨Δ', hΔ', h1, h2⟩)
      · left
        have hd : Ψ d₁ = Ψ d₂ := Subtype.ext heq
        exact congrArg Subtype.val (Ψ.injective hd)
      · right
        let Δ := Φ_el.symm ⟨Δ', hΔ'⟩
        have hEq : (Φ_el Δ).1 = Δ' := congrArg Subtype.val (Φ_el.apply_symm_apply ⟨Δ', hΔ'⟩)
        exact ⟨Δ.1, Δ.2, (hΦ_compat d₁ Δ).mpr (hEq.symm ▸ h1),
          (hΦ_compat d₂ Δ).mpr (hEq.symm ▸ h2)⟩
  let res := design_quotient_homeomorph G.setoid H_dec.setoid hDS_closed hDH_closed Ψ
    hcover_S hcover_H hcompat
  refine ⟨res.1, res.2, ?_⟩
  intro Δ x hx y hy
  obtain ⟨d, hdΔ, hdD⟩ := hG_meet Δ.1 Δ.2
  have hGx : G.proj x = G.proj d := G.proj_eq_iff.mpr (Or.inr ⟨Δ.1, Δ.2, hx, hdΔ⟩)
  have hΨd : (Ψ ⟨d, hdD⟩).1 ∈ (Φ_el Δ).1 := (hΦ_compat ⟨d, hdD⟩ Δ).mp hdΔ
  have hHy : H_dec.proj (Ψ ⟨d, hdD⟩).1 = H_dec.proj y :=
    H_dec.proj_eq_iff.mpr (Or.inr ⟨(Φ_el Δ).1, (Φ_el Δ).2, hΨd, hy⟩)
  rw [hGx]
  exact (res.2 ⟨d, hdD⟩).trans hHy

/-- **BKKPR Lemma 28.20 Diagram (28.8) (p. 436)**:
Both `G.QuotSpace` and `H_dec.QuotSpace` are canonically homeomorphic to the abstract design
quotient `(designRestrictedDecomposition G Design_S).QuotSpace`. -/
noncomputable def design_restricted_quotient_homeos
    {S H : Type*} [TopologicalSpace S] [TopologicalSpace H]
    [CompactSpace S] [CompactSpace H] [T2Space S] [T2Space H]
    {Design_S : Set S} {Design_H : Set H}
    (hDS_closed : IsClosed Design_S) (hDH_closed : IsClosed Design_H)
    (Ψ : Design_S ≃ₜ Design_H)
    (G : Decomposition S) (hG : G.IsUSC)
    (H_dec : Decomposition H) (hH : H_dec.IsUSC)
    (Φ_el : G.elements ≃ H_dec.elements)
    (hΦ_compat : ∀ (x : Design_S) (Δ : G.elements), x.1 ∈ Δ.1 ↔ (Ψ x).1 ∈ (Φ_el Δ).1)
    (hG_cover : ∀ x : S, x ∉ Design_S → ∃ Δ ∈ G.elements, x ∈ Δ)
    (hH_cover : ∀ y : H, y ∉ Design_H → ∃ Δ ∈ H_dec.elements, y ∈ Δ)
    (hG_meet : ∀ Δ ∈ G.elements, (Δ ∩ Design_S).Nonempty) :
    let D_des := designRestrictedDecomposition G Design_S
    { p : (D_des.QuotSpace ≃ₜ G.QuotSpace) × (D_des.QuotSpace ≃ₜ H_dec.QuotSpace) //
      (∀ d : Design_S, p.1 (D_des.proj d) = G.proj d.1) ∧
      (∀ d : Design_S, p.2 (D_des.proj d) = H_dec.proj (Ψ d).1) } := by
  let D_des := designRestrictedDecomposition G Design_S
  haveI : CompactSpace Design_S := isCompact_iff_compactSpace.mp hDS_closed.isCompact
  haveI : T2Space G.QuotSpace := G.t2Space_quotSpace hG
  let jS : Design_S → G.QuotSpace := fun d => G.proj d.1
  have hjS_cont : Continuous jS := G.proj_continuous.comp continuous_subtype_val
  have hjS_surj : Function.Surjective jS := by
    intro q
    obtain ⟨x, rfl⟩ := G.proj_surjective q
    by_cases hx : x ∈ Design_S
    · exact ⟨⟨x, hx⟩, rfl⟩
    · obtain ⟨Δ, hΔ, hxΔ⟩ := hG_cover x hx
      obtain ⟨d, hdΔ, hdD⟩ := hG_meet Δ hΔ
      exact ⟨⟨d, hdD⟩, G.proj_eq_iff.mpr (Or.inr ⟨Δ, hΔ, hdΔ, hxΔ⟩)⟩
  have hjS_quot : IsQuotientMap jS :=
    hjS_cont.isClosedMap.isQuotientMap hjS_cont hjS_surj
  have hrel_iff : ∀ d₁ d₂ : Design_S, D_des.rel d₁ d₂ ↔ G.rel d₁.1 d₂.1 := by
    intro d₁ d₂
    unfold Decomposition.rel
    constructor
    · rintro (rfl | ⟨_, ⟨Δ, hΔ, rfl⟩, h1, h2⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Δ, hΔ, h1, h2⟩
    · rintro (heq | ⟨Δ, hΔ, h1, h2⟩)
      · exact Or.inl (Subtype.ext heq)
      · exact Or.inr ⟨((↑) : Design_S → S) ⁻¹' Δ, ⟨Δ, hΔ, rfl⟩, h1, h2⟩
  let toG : D_des.QuotSpace → G.QuotSpace :=
    Quotient.lift jS (fun _ _ h => G.proj_eq_iff.mpr ((hrel_iff _ _).mp h))
  let fromG : G.QuotSpace → D_des.QuotSpace := fun q => D_des.proj (hjS_surj q).choose
  have htoG_proj : ∀ d : Design_S, toG (D_des.proj d) = jS d := fun _ => rfl
  have hfromG_jS : ∀ d : Design_S, fromG (jS d) = D_des.proj d := by
    intro d
    have hrel : G.rel (hjS_surj (jS d)).choose.1 d.1 :=
      G.proj_eq_iff.mp (hjS_surj (jS d)).choose_spec
    exact D_des.proj_eq_iff.mpr ((hrel_iff _ _).mpr hrel)
  have hleft : Function.LeftInverse fromG toG := by
    intro q
    obtain ⟨d, rfl⟩ := D_des.proj_surjective q
    rw [htoG_proj, hfromG_jS]
  have hright : Function.RightInverse fromG toG := by
    intro q
    obtain ⟨d, rfl⟩ := hjS_surj q
    rw [hfromG_jS, htoG_proj]
  have htoG_cont : Continuous toG :=
    D_des.proj_isQuotientMap.continuous_iff.mpr hjS_cont
  have hfromG_cont : Continuous fromG :=
    hjS_quot.continuous_iff.mpr (by
      have : fromG ∘ jS = D_des.proj := funext hfromG_jS
      rw [this]
      exact D_des.proj_continuous)
  let eG : D_des.QuotSpace ≃ₜ G.QuotSpace :=
    { toFun := toG
      invFun := fromG
      left_inv := hleft
      right_inv := hright
      continuous_toFun := htoG_cont
      continuous_invFun := hfromG_cont }
  let common := holes_gaps_common_quotient hDS_closed hDH_closed Ψ G hG H_dec hH
    Φ_el hΦ_compat hG_cover hH_cover hG_meet
  refine ⟨(eG, eG.trans common.1), htoG_proj, fun d => ?_⟩
  change common.1 (toG (D_des.proj d)) = H_dec.proj (Ψ d).1
  rw [htoG_proj]
  exact common.2.1 d

/-- **Direct Bridge to BKKPR Theorem 27.1 (`DesignQuotient.skyscraper_standard_of_design_and_shrinks`)**:
Combining `holes_gaps_common_quotient` with an α-shrink of `H_dec` and a collared β-shrink yields
a homeomorphism `S ≃ₜ H` agreeing pointwise with the design embedding `Ψ` on the attaching region
`B_S ⊆ Design_S`. -/
theorem skyscraper_standard_of_holes_gaps
    {S H S_col H_col : Type*}
    [TopologicalSpace S] [TopologicalSpace H]
    [TopologicalSpace S_col] [TopologicalSpace H_col]
    [CompactSpace S] [CompactSpace H] [T2Space S] [T2Space H]
    {Design_S : Set S} {Design_H : Set H}
    (hDS_closed : IsClosed Design_S) (hDH_closed : IsClosed Design_H)
    (Ψ : Design_S ≃ₜ Design_H)
    (G : Decomposition S) (hG : G.IsUSC)
    (H_dec : Decomposition H) (hH : H_dec.IsUSC)
    (Φ_el : G.elements ≃ H_dec.elements)
    (hΦ_compat : ∀ (x : Design_S) (Δ : G.elements), x.1 ∈ Δ.1 ↔ (Ψ x).1 ∈ (Φ_el Δ).1)
    (hG_cover : ∀ x : S, x ∉ Design_S → ∃ Δ ∈ G.elements, x ∈ Δ)
    (hH_cover : ∀ y : H, y ∉ Design_H → ∃ Δ ∈ H_dec.elements, y ∈ Δ)
    (hG_meet : ∀ Δ ∈ G.elements, (Δ ∩ Design_S).Nonempty)
    (B_S : Set Design_S)
    (h_α : H ≃ₜ H_dec.QuotSpace)
    (hα_agree : ∀ d ∈ B_S, h_α (Ψ d).1 = H_dec.proj (Ψ d).1)
    {iS : S → S_col} {iH : H → H_col}
    (hiS : IsEmbedding iS) (hiH : IsEmbedding iH)
    (hβ : ∀ f : S → H, Continuous f →
      (∀ d ∈ B_S, f d.1 = (Ψ d).1) →
      ∃ F : S_col ≃ₜ H_col,
        F '' Set.range iS = Set.range iH ∧
        ∀ d ∈ B_S, F (iS d.1) = iH (f d.1)) :
    ∃ z : S ≃ₜ H, ∀ d ∈ B_S, z d.1 = (Ψ d).1 := by
  have : T2Space G.QuotSpace := G.t2Space_quotSpace hG
  have : T2Space H_dec.QuotSpace := H_dec.t2Space_quotSpace hH
  let common := holes_gaps_common_quotient hDS_closed hDH_closed Ψ G hG H_dec hH
    Φ_el hΦ_compat hG_cover hH_cover hG_meet
  let f : S → H := fun x => h_α.symm (common.1 (G.proj x))
  have hf_cont : Continuous f :=
    h_α.symm.continuous.comp (common.1.continuous.comp G.proj_continuous)
  have hf_agree : ∀ d ∈ B_S, f d.1 = (Ψ d).1 := by
    intro d hd
    change h_α.symm (common.1 (G.proj d.1)) = (Ψ d).1
    rw [common.2.1 d, ← hα_agree d hd, Homeomorph.symm_apply_apply]
  obtain ⟨F, hF_img, hF_agree⟩ := hβ f hf_cont hf_agree
  obtain ⟨z, hz⟩ := restrict_homeomorph_of_range_image hiS hiH F hF_img
  refine ⟨z, fun d hd => ?_⟩
  apply hiH.injective
  rw [hz d.1, hF_agree d hd, hf_agree d hd]

end Poincare4DModern.Core
