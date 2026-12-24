import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Nat

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Binary Words, Ternary Cantor Set, and Design Combinatorics (BKKPR Ch. 28.1 & 28.6)

This module proves the exact combinatorial and point-set foundation used in BKKPR Chapter 28
to index the skyscraper design `𝒟 ⊆ Ŝ` and `𝒟̄ ⊆ D² × D²`:

1. Finite and infinite binary words (`FinWord := List Bool`, `InfWord := ℕ → Bool`),
   ternary Cantor intervals `cantorInterval w ⊆ [0, 1]` of width `3^{-|w|}`, and removed
   middle-third intervals `openMiddleThird w`.
2. Pairwise disjointness of equal-length Cantor intervals and of ALL removed open middle-third
   intervals (`openMiddleThird_pairwiseDisjoint`).
3. Continuous injective embedding `cantorVal : InfWord → ℝ` avoiding every `openMiddleThird w`,
   and uncountability of `cantorVal` inside every `cantorInterval w` (`exists_unperturbed_cantor_point`,
   plus the `[2/3, 1]` handle-scaled version `handleCantorVal` from BKKPR Ch. 27–28).
4. **Dyadic-Indexed Nullity Criterion (`isNullCollection_of_finWord_decay`)**: any family of
   finitely many sets per finite binary word whose diameters tend to `0` with word length is null.
5. **Nowhere-Dense Singular Image Criterion (`isNowhereDense_singularImage_of_isNowhereDense_union`)**:
   if the union of decomposition elements of a USC decomposition `D` is nowhere dense in `X`,
   then the singular image `{y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial}` is nowhere dense
   in `D.QuotSpace` (directly powering the β-shrink hypothesis in BKKPR Ch. 27 & 28.6).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Poincare4DModern.Decomposition

/-- Finite binary words indexing finite levels of the skyscraper design (BKKPR §28.1). -/
abbrev FinWord := List Bool

/-- Infinite binary words indexing uncountably many embedded skyscrapers (BKKPR §28.1). -/
abbrev InfWord := ℕ → Bool

/-- Left endpoint of the ternary Cantor subinterval `C_w ⊆ [0, 1]` (head = most significant bit). -/
def cantorLeft : FinWord → ℝ
  | [] => 0
  | b :: w => (if b then (2 : ℝ) / 3 else 0) + (1 / 3) * cantorLeft w

/-- Width `3^{-|w|}` of the ternary Cantor subinterval `C_w`. -/
def cantorWidth (w : FinWord) : ℝ := (1 / 3 : ℝ) ^ w.length

/-- Closed ternary Cantor subinterval `C_w = [cantorLeft w, cantorLeft w + 3^{-|w|}]`. -/
def cantorInterval (w : FinWord) : Set ℝ :=
  Set.Icc (cantorLeft w) (cantorLeft w + cantorWidth w)

/-- Closed middle-third subinterval `J_w ⊆ C_w`. -/
def middleThird (w : FinWord) : Set ℝ :=
  Set.Icc (cantorLeft w + cantorWidth w / 3) (cantorLeft w + 2 * cantorWidth w / 3)

/-- Open middle-third subinterval `Int(J_w) ⊆ C_w`. -/
def openMiddleThird (w : FinWord) : Set ℝ :=
  Set.Ioo (cantorLeft w + cantorWidth w / 3) (cantorLeft w + 2 * cantorWidth w / 3)

/-- Midpoint `t_w` of the middle-third interval `J_w` (BKKPR §27.2). -/
def middleThirdMidpoint (w : FinWord) : ℝ :=
  cantorLeft w + cantorWidth w / 2

lemma cantorWidth_pos (w : FinWord) : 0 < cantorWidth w := by
  unfold cantorWidth
  positivity

lemma cantorWidth_cons (b : Bool) (w : FinWord) :
    cantorWidth (b :: w) = (1 / 3 : ℝ) * cantorWidth w := by
  simp [cantorWidth, pow_succ']

lemma cantorWidth_append (u v : FinWord) :
    cantorWidth (u ++ v) = cantorWidth u * cantorWidth v := by
  simp [cantorWidth, pow_add]

lemma cantorLeft_nonneg (w : FinWord) : 0 ≤ cantorLeft w := by
  induction w with
  | nil => simp [cantorLeft]
  | cons b w ih =>
    simp only [cantorLeft]
    split_ifs <;> linarith

lemma cantorLeft_add_width_le_one (w : FinWord) : cantorLeft w + cantorWidth w ≤ 1 := by
  induction w with
  | nil => simp [cantorLeft, cantorWidth]
  | cons b w ih =>
    rw [cantorLeft, cantorWidth_cons]
    split_ifs <;> linarith

lemma cantorLeft_append (u v : FinWord) :
    cantorLeft (u ++ v) = cantorLeft u + cantorWidth u * cantorLeft v := by
  induction u with
  | nil => simp [cantorLeft, cantorWidth]
  | cons b u ih =>
    simp only [List.cons_append, cantorLeft, cantorWidth_cons, ih]
    ring

lemma cantorInterval_subset_Icc (w : FinWord) : cantorInterval w ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  exact ⟨le_trans (cantorLeft_nonneg w) hx.1, le_trans hx.2 (cantorLeft_add_width_le_one w)⟩

lemma cantorInterval_append_subset (u v : FinWord) :
    cantorInterval (u ++ v) ⊆ cantorInterval u := by
  intro x hx
  rw [cantorInterval, mem_Icc, cantorLeft_append, cantorWidth_append] at hx
  have hw := cantorWidth_pos u
  have h1 : 0 ≤ cantorLeft v := cantorLeft_nonneg v
  have h2 : cantorLeft v + cantorWidth v ≤ 1 := cantorLeft_add_width_le_one v
  constructor
  · nlinarith
  · nlinarith

lemma cantorInterval_disjoint_cons_false_true (u v : FinWord) :
    Disjoint (cantorInterval (false :: u)) (cantorInterval (true :: v)) := by
  rw [Set.disjoint_left]
  intro x hxf hxt
  rw [cantorInterval, mem_Icc, cantorLeft, cantorWidth_cons] at hxf hxt
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hxf
  simp only [↓reduceIte] at hxt
  have hu := cantorLeft_add_width_le_one u
  have hv := cantorLeft_nonneg v
  linarith

/-- Distinct finite binary words of the same length have disjoint ternary Cantor intervals. -/
theorem cantorInterval_disjoint_of_length_eq :
    ∀ {u v : FinWord}, u.length = v.length → u ≠ v → Disjoint (cantorInterval u) (cantorInterval v)
  | [], [], _, hne => absurd rfl hne
  | a :: u, b :: v, hlen, hne => by
    have hlen' : u.length = v.length := Nat.succ.inj hlen
    by_cases hab : a = b
    · subst hab
      have hne' : u ≠ v := fun h => hne (congrArg (a :: ·) h)
      have hdisj := cantorInterval_disjoint_of_length_eq hlen' hne'
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hxu hxv
      rw [cantorInterval, mem_Icc, cantorLeft, cantorWidth_cons] at hxu hxv
      let y : ℝ := 3 * (x - if a then (2 : ℝ) / 3 else 0)
      have hyu : y ∈ cantorInterval u := by
        rw [cantorInterval, mem_Icc]
        constructor <;> dsimp only [y] <;> linarith
      have hyv : y ∈ cantorInterval v := by
        rw [cantorInterval, mem_Icc]
        constructor <;> dsimp only [y] <;> linarith
      exact hdisj hyu hyv
    · cases a <;> cases b
      · exact absurd rfl hab
      · exact cantorInterval_disjoint_cons_false_true u v
      · exact (cantorInterval_disjoint_cons_false_true v u).symm
      · exact absurd rfl hab

/-- The open middle-third of `C_u` is disjoint from every child interval `C_{u ++ [b]}`. -/
lemma openMiddleThird_disjoint_child (u : FinWord) (b : Bool) :
    Disjoint (openMiddleThird u) (cantorInterval (u ++ [b])) := by
  rw [Set.disjoint_left]
  intro x hxo hxc
  rw [openMiddleThird, mem_Ioo, cantorWidth] at hxo
  rw [cantorInterval, mem_Icc, cantorLeft_append, cantorWidth_append] at hxc
  cases b
  · simp only [cantorLeft, Bool.false_eq_true, ↓reduceIte, zero_add, mul_zero,
      cantorWidth, List.length_singleton, pow_one] at hxc
    linarith
  · simp only [cantorLeft, ↓reduceIte, mul_zero, add_zero,
      cantorWidth, List.length_singleton, pow_one] at hxc
    linarith

lemma openMiddleThird_subset_cantorInterval (u : FinWord) :
    openMiddleThird u ⊆ cantorInterval u := by
  intro x hx
  have hw := cantorWidth_pos u
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- All open middle-third intervals `openMiddleThird u` (`u : FinWord`) are pairwise disjoint! -/
theorem openMiddleThird_pairwiseDisjoint :
    Pairwise (fun u v : FinWord => Disjoint (openMiddleThird u) (openMiddleThird v)) := by
  intro u v hne
  -- Helper: if `u <+: v` strictly (`v = u ++ b :: rest`), then `openMiddleThird v ⊆ cantorInterval (u ++ [b])`.
  have hprefix : ∀ (a b : FinWord) (c : Bool) (r : FinWord),
      b = a ++ (c :: r) → Disjoint (openMiddleThird a) (openMiddleThird b) := by
    intro a b c r hb
    subst hb
    have hsub1 : openMiddleThird (a ++ c :: r) ⊆ cantorInterval (a ++ c :: r) :=
      openMiddleThird_subset_cantorInterval _
    have hsub2 : cantorInterval (a ++ c :: r) ⊆ cantorInterval (a ++ [c]) := by
      have heq : a ++ c :: r = (a ++ [c]) ++ r := by simp
      rw [heq]
      exact cantorInterval_append_subset (a ++ [c]) r
    exact (openMiddleThird_disjoint_child a c).mono_right (hsub1.trans hsub2)
  -- Compare prefixes of length `min u.length v.length`.
  set k := min u.length v.length
  by_cases htake : u.take k = v.take k
  · -- One is a strict prefix of the other!
    by_cases hle : u.length ≤ v.length
    · have hk : k = u.length := min_eq_left hle
      have hpref : u <+: v := by
        have hu : u.take k = u := by rw [hk]; exact List.take_length
        rw [← hu, htake]
        exact List.take_prefix k v
      rcases hpref with ⟨t, rfl⟩
      cases t with
      | nil => exact absurd (List.append_nil u).symm hne
      | cons c r => exact hprefix u (u ++ c :: r) c r rfl
    · have hlt : v.length < u.length := not_le.mp hle
      have hk : k = v.length := min_eq_right hlt.le
      have hpref : v <+: u := by
        have hv : v.take k = v := by rw [hk]; exact List.take_length
        rw [← hv, ← htake]
        exact List.take_prefix k u
      rcases hpref with ⟨t, rfl⟩
      cases t with
      | nil => exact absurd (List.append_nil v) hne
      | cons c r => exact (hprefix v (v ++ c :: r) c r rfl).symm
  · -- Their length-`k` prefixes differ, so their Cantor intervals are disjoint!
    have hlu : (u.take k).length = k := List.length_take_of_le (min_le_left _ _)
    have hlv : (v.take k).length = k := List.length_take_of_le (min_le_right _ _)
    have hdisj := cantorInterval_disjoint_of_length_eq (hlu.trans hlv.symm) htake
    have hsu : openMiddleThird u ⊆ cantorInterval (u.take k) := by
      refine (openMiddleThird_subset_cantorInterval u).trans ?_
      have h1 := cantorInterval_append_subset (u.take k) (u.drop k)
      rwa [List.take_append_drop] at h1
    have hsv : openMiddleThird v ⊆ cantorInterval (v.take k) := by
      refine (openMiddleThird_subset_cantorInterval v).trans ?_
      have h1 := cantorInterval_append_subset (v.take k) (v.drop k)
      rwa [List.take_append_drop] at h1
    exact hdisj.mono hsu hsv

/-- First `k` bits of an infinite binary word as a `FinWord`. -/
def infPrefix (ω : InfWord) (k : ℕ) : FinWord :=
  List.ofFn fun i : Fin k => ω i.1

@[simp] lemma infPrefix_length (ω : InfWord) (k : ℕ) : (infPrefix ω k).length = k := by
  simp [infPrefix]

lemma infPrefix_succ (ω : InfWord) (k : ℕ) :
    infPrefix ω (k + 1) = infPrefix ω k ++ [ω k] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [infPrefix, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with h
    · simp
    · have hik : i = k := by simp [infPrefix] at hi1; omega
      subst hik; simp

/-- The `n`-th ternary Cantor summand `(if ω n then 2 else 0) / 3^{n + 1}`. -/
def cantorTerm (ω : InfWord) (n : ℕ) : ℝ :=
  (if ω n then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)

lemma cantorTerm_nonneg (ω : InfWord) (n : ℕ) : 0 ≤ cantorTerm ω n := by
  unfold cantorTerm
  split_ifs <;> positivity

lemma cantorTerm_le (ω : InfWord) (n : ℕ) :
    cantorTerm ω n ≤ 2 * (1 / 3 : ℝ) ^ (n + 1) := by
  unfold cantorTerm
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  split_ifs
  · exact le_rfl
  · rw [zero_div]; positivity

lemma summable_cantorTerm (ω : InfWord) : Summable (cantorTerm ω) := by
  have hgeom : Summable (fun n : ℕ => 2 * (1 / 3 : ℝ) ^ (n + 1)) := by
    have h1 : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 : Summable (fun n : ℕ => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n) := h1.mul_left (2 / 3)
    refine h2.congr fun n => ?_
    rw [pow_succ']
    ring
  exact Summable.of_nonneg_of_le (cantorTerm_nonneg ω) (cantorTerm_le ω) hgeom

/-- Point in the ternary Cantor set `C₃ ⊆ [0, 1]` encoded by an infinite binary word `ω`. -/
def cantorVal (ω : InfWord) : ℝ := ∑' n : ℕ, cantorTerm ω n

lemma sum_cantorTerm_eq_cantorLeft (ω : InfWord) (k : ℕ) :
    ∑ n ∈ Finset.range k, cantorTerm ω n = cantorLeft (infPrefix ω k) := by
  induction k with
  | zero => simp [infPrefix, cantorLeft]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, infPrefix_succ, cantorLeft_append]
    simp only [cantorLeft, mul_zero, add_zero, cantorWidth, infPrefix_length, cantorTerm]
    rw [pow_succ, one_div, inv_pow]
    split_ifs <;> ring

lemma cantorVal_sub_prefix_bounds (ω : InfWord) (k : ℕ) :
    0 ≤ cantorVal ω - cantorLeft (infPrefix ω k) ∧
    cantorVal ω - cantorLeft (infPrefix ω k) ≤ cantorWidth (infPrefix ω k) := by
  have hsum := summable_cantorTerm ω
  have hsplit : cantorVal ω - cantorLeft (infPrefix ω k) = ∑' n : ℕ, cantorTerm ω (n + k) := by
    unfold cantorVal
    rw [← sum_cantorTerm_eq_cantorLeft ω k, ← hsum.sum_add_tsum_nat_add k]
    ring
  rw [hsplit]
  constructor
  · exact tsum_nonneg fun n => cantorTerm_nonneg ω (n + k)
  · have hbound : Summable (fun n : ℕ => 2 * (1 / 3 : ℝ) ^ (n + k + 1)) := by
      have h1 : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 := h1.mul_left (2 * (1 / 3 : ℝ) ^ (k + 1))
      refine h2.congr fun n => ?_
      rw [show n + k + 1 = (k + 1) + n by omega, pow_add]
      ring
    have hle : (∑' n : ℕ, cantorTerm ω (n + k)) ≤ ∑' n : ℕ, 2 * (1 / 3 : ℝ) ^ (n + k + 1) :=
      (hsum.comp_injective (add_left_injective k)).tsum_le_tsum
        (fun n => cantorTerm_le ω (n + k)) hbound
    have heval : (∑' n : ℕ, 2 * (1 / 3 : ℝ) ^ (n + k + 1)) = (1 / 3 : ℝ) ^ k := by
      have heq : (fun n : ℕ => 2 * (1 / 3 : ℝ) ^ (n + k + 1)) =
          (fun n : ℕ => (2 * (1 / 3 : ℝ) ^ (k + 1)) * (1 / 3 : ℝ) ^ n) := by
        ext n
        rw [show n + k + 1 = (k + 1) + n by omega, pow_add]
        ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      rw [pow_succ]
      ring
    rw [heval] at hle
    simpa [cantorWidth] using hle

/-- For every `k : ℕ`, `cantorVal ω` lies in the Cantor interval of its length-`k` prefix. -/
theorem cantorVal_mem_cantorInterval (ω : InfWord) (k : ℕ) :
    cantorVal ω ∈ cantorInterval (infPrefix ω k) := by
  have hb := cantorVal_sub_prefix_bounds ω k
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Distinct infinite binary words map to distinct points of the ternary Cantor set. -/
theorem cantorVal_injective : Function.Injective cantorVal := by
  intro ω₁ ω₂ heq
  by_contra hne
  have hex : ∃ n, ω₁ n ≠ ω₂ n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨n, hn⟩ := hex
  have hpref_ne : infPrefix ω₁ (n + 1) ≠ infPrefix ω₂ (n + 1) := by
    intro hp
    have h1 := congrArg (fun l => l[n]?) hp
    simp only [infPrefix, List.getElem?_ofFn, Nat.lt_succ_self, ↓reduceDIte] at h1
    exact hn (Option.some.inj h1)
  have hdisj := cantorInterval_disjoint_of_length_eq (by simp) hpref_ne
  exact Set.disjoint_left.mp hdisj
    (cantorVal_mem_cantorInterval ω₁ (n + 1))
    (heq ▸ cantorVal_mem_cantorInterval ω₂ (n + 1))

/-- Every Cantor point avoids every removed open middle-third interval `openMiddleThird w`. -/
theorem cantorVal_not_mem_openMiddleThird (ω : InfWord) (w : FinWord) :
    cantorVal ω ∉ openMiddleThird w := by
  intro hmem
  set k := w.length
  by_cases hp : infPrefix ω k = w
  · have hmem' : cantorVal ω ∈ cantorInterval (w ++ [ω k]) := by
      rw [← hp, ← infPrefix_succ]
      exact cantorVal_mem_cantorInterval ω (k + 1)
    exact Set.disjoint_left.mp (openMiddleThird_disjoint_child w (ω k)) hmem hmem'
  · have hdisj := cantorInterval_disjoint_of_length_eq (by simp [k]) hp
    exact Set.disjoint_left.mp hdisj
      (cantorVal_mem_cantorInterval ω k)
      (openMiddleThird_subset_cantorInterval w hmem)

/-- Prepend a finite binary word `w` to an infinite binary word `tail`. -/
def prependWord (w : FinWord) (tail : InfWord) : InfWord :=
  fun n => if h : n < w.length then w[n] else tail (n - w.length)

lemma infPrefix_prependWord (w : FinWord) (tail : InfWord) :
    infPrefix (prependWord w tail) w.length = w := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp [infPrefix, prependWord]

lemma prependWord_injective (w : FinWord) : Function.Injective (prependWord w) := by
  intro t₁ t₂ h
  funext n
  have h1 := congrFun h (w.length + n)
  simp only [prependWord, Nat.not_lt.mpr (Nat.le_add_right w.length n), ↓reduceDIte,
    Nat.add_sub_cancel_left] at h1
  exact h1

/-- Every Cantor subinterval `C_w` contains a Cantor point avoiding ANY given countable bad set!
This directly guarantees uncountably many unperturbed solid-torus levels in BKKPR Ch. 28. -/
theorem exists_unperturbed_cantor_point (w : FinWord) {Bad : Set ℝ} (hBad : Bad.Countable) :
    ∃ ω : InfWord,
      infPrefix ω w.length = w ∧
      cantorVal ω ∈ cantorInterval w ∧
      cantorVal ω ∉ Bad ∧
      ∀ u : FinWord, cantorVal ω ∉ openMiddleThird u := by
  have hinj : Function.Injective (fun tail : InfWord => cantorVal (prependWord w tail)) :=
    cantorVal_injective.comp (prependWord_injective w)
  have hunc : ¬ Set.Countable (Set.univ : Set InfWord) := by
    intro hc
    have : Countable InfWord := Set.countable_univ_iff.mp hc
    obtain ⟨f, hf⟩ := exists_surjective_nat InfWord
    let diag : InfWord := fun n => !(f n n)
    obtain ⟨k, hk⟩ := hf diag
    have hkk : f k k = !(f k k) := congrFun hk k
    cases h : f k k <;> simp [h] at hkk
  have hex : ∃ tail : InfWord, cantorVal (prependWord w tail) ∉ Bad := by
    by_contra hall
    push Not at hall
    have hpre_eq : (fun tail : InfWord => cantorVal (prependWord w tail)) ⁻¹' Bad = Set.univ := by
      ext tail; simp [hall tail]
    have huniv_c : (Set.univ : Set InfWord).Countable := by
      rw [← hpre_eq]
      exact hBad.preimage hinj
    exact hunc huniv_c
  obtain ⟨tail, htail⟩ := hex
  have hm := cantorVal_mem_cantorInterval (prependWord w tail) w.length
  rw [infPrefix_prependWord] at hm
  exact ⟨prependWord w tail, infPrefix_prependWord w tail, hm, htail,
    cantorVal_not_mem_openMiddleThird _⟩

/-- Handle-scaled Cantor coordinate `2/3 + cantorVal ω / 3 ∈ [2/3, 1]` (BKKPR Ch. 27–28). -/
def handleCantorVal (ω : InfWord) : ℝ := (2 : ℝ) / 3 + cantorVal ω / 3

lemma handleCantorVal_mem_Icc (ω : InfWord) : handleCantorVal ω ∈ Set.Icc ((2 : ℝ) / 3) 1 := by
  have h0 : cantorVal ω ∈ Set.Icc (0 : ℝ) 1 :=
    cantorInterval_subset_Icc [] (cantorVal_mem_cantorInterval ω 0)
  unfold handleCantorVal
  exact ⟨by linarith [h0.1], by linarith [h0.2]⟩

lemma handleCantorVal_injective : Function.Injective handleCantorVal := by
  intro ω₁ ω₂ h
  apply cantorVal_injective
  unfold handleCantorVal at h
  linarith

/-- The set of finite binary words of length `< K` is finite. -/
theorem finite_finWord_length_lt (K : ℕ) : {w : FinWord | w.length < K}.Finite := by
  have hsub : {w : FinWord | w.length < K} ⊆
      ⋃ k ∈ Finset.range K, Set.range (fun f : Fin k → Bool => List.ofFn f) := by
    intro w hw
    rw [mem_iUnion₂]
    refine ⟨w.length, Finset.mem_range.mpr hw, ?_⟩
    exact ⟨fun i : Fin w.length => w[i.1], List.ofFn_getElem⟩
  refine ((Finset.range K).finite_toSet.biUnion fun k _ => Set.finite_range _).subset hsub

/-- **Dyadic-Indexed Nullity Criterion (BKKPR §28.5–28.6)**:
Any collection indexed by finite binary words (finitely many sets per word `w`) whose diameters
decay uniformly to `0` as `w.length → ∞` is a null collection! -/
theorem isNullCollection_of_finWord_decay
    {X : Type*} [PseudoMetricSpace X]
    (E : FinWord → Finset (Set X))
    (hdecay : ∀ ε > 0, ∃ K : ℕ, ∀ w : FinWord, K ≤ w.length → ∀ S ∈ E w, Metric.diam S < ε) :
    IsNullCollection (⋃ w : FinWord, (E w : Set (Set X))) := by
  intro ε hε
  obtain ⟨K, hK⟩ := hdecay ε hε
  have hsub : {S ∈ ⋃ w : FinWord, (E w : Set (Set X)) | ε < Metric.diam S} ⊆
      ⋃ w ∈ {w : FinWord | w.length < K}, (E w : Set (Set X)) := by
    rintro S ⟨hSmem, hSdiam⟩
    rw [mem_iUnion] at hSmem
    rcases hSmem with ⟨w, hwS⟩
    rw [mem_iUnion₂]
    refine ⟨w, ?_, hwS⟩
    by_contra hge
    have hlt := hK w (not_lt.mp hge) S hwS
    linarith
  exact ((finite_finWord_length_lt K).biUnion fun w _ => (E w).finite_toSet).subset hsub

/-- **Nowhere-Dense Singular Image Criterion (BKKPR §28.6)**:
If `D` is an upper semi-continuous decomposition of a topological space `X` such that the union
of its decomposition elements is nowhere dense in `X`, then the singular image
`{y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial}` is nowhere dense in `D.QuotSpace`! -/
theorem isNowhereDense_singularImage_of_isNowhereDense_union
    {X : Type*} [TopologicalSpace X]
    (D : Decomposition X)
    (hND : IsNowhereDense (⋃ Δ ∈ D.elements, Δ)) :
    IsNowhereDense {y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial} := by
  let U : Set X := ⋃ Δ ∈ D.elements, Δ
  let O : Set X := (closure U)ᶜ
  have hO_open : IsOpen O := isClosed_closure.isOpen_compl
  have hO_dense : Dense O := by
    rw [dense_iff_closure_eq, closure_compl, hND, compl_empty]
  have hO_disj : ∀ Δ ∈ D.elements, Disjoint O Δ := by
    intro Δ hΔ
    rw [Set.disjoint_left]
    intro x hxO hxΔ
    exact hxO (subset_closure (mem_iUnion₂.mpr ⟨Δ, hΔ, hxΔ⟩))
  -- `O` is `D`-saturated because it misses every decomposition element!
  have hO_sat : D.proj ⁻¹' (D.proj '' O) = O := by
    ext x
    constructor
    · rintro ⟨x', hx'O, hrel⟩
      have hrel' : D.rel x' x := Quotient.exact hrel
      rcases hrel' with rfl | ⟨Δ, hΔ, hx'Δ, _⟩
      · exact hx'O
      · exact False.elim (Set.disjoint_left.mp (hO_disj Δ hΔ) hx'O hx'Δ)
    · intro hxO
      exact ⟨x, hxO, rfl⟩
  have himg_open : IsOpen (D.proj '' O) := by
    rw [← D.proj_isQuotientMap.isOpen_preimage, hO_sat]
    exact hO_open
  have himg_dense : Dense (D.proj '' O) := by
    intro y
    obtain ⟨x, rfl⟩ := D.proj_surjective y
    exact image_closure_subset_closure_image D.proj_continuous ⟨x, hO_dense x, rfl⟩
  have himg_disj : Disjoint (D.proj '' O) {y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial} := by
    rw [Set.disjoint_left]
    rintro y ⟨x, hxO, rfl⟩ ⟨a, ha, b, hb, hab⟩
    have hax : D.rel a x := Quotient.exact ha
    have hbx : D.rel b x := Quotient.exact hb
    have hax' : a = x := by
      rcases hax with rfl | ⟨Δ, hΔ, _, hxΔ⟩
      · rfl
      · exact False.elim (Set.disjoint_left.mp (hO_disj Δ hΔ) hxO hxΔ)
    have hbx' : b = x := by
      rcases hbx with rfl | ⟨Δ, hΔ, _, hxΔ⟩
      · rfl
      · exact False.elim (Set.disjoint_left.mp (hO_disj Δ hΔ) hxO hxΔ)
    exact hab (hax'.trans hbx'.symm)
  -- `D.proj '' O` is open, dense, and disjoint from `Sing`, hence disjoint from `closure Sing`!
  have hdisj_cl : Disjoint (D.proj '' O) (closure {y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial}) :=
    himg_disj.closure_right himg_open
  have hcl_sub : closure {y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial} ⊆ (D.proj '' O)ᶜ :=
    hdisj_cl.subset_compl_left
  change interior (closure {y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial}) = ∅
  apply Set.eq_empty_of_subset_empty
  calc interior (closure {y : D.QuotSpace | (D.proj ⁻¹' {y}).Nontrivial})
      ⊆ interior (D.proj '' O)ᶜ := interior_mono hcl_sub
    _ = (closure (D.proj '' O))ᶜ := interior_compl
    _ = Set.univᶜ := by rw [himg_dense.closure_eq]
    _ = ∅ := compl_univ

end Poincare4DModern.Core
