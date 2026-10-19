import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Piecewise linear radial reparametrisations

Freedman 1982, §7, p. 418: "Let `g` be the natural homeomorphism of the pair `(C(Z), a)` which is
invariant and piecewise linear on each cone line which (1) is fixed off `V_n ⊆ B_n` and (2) carries
each set `V_j ∪ B_j` onto `B_j`. Note that the graph of `g` on any cone line is made of at most `n`
straight segments and an infinite straight ray."

On the cone line over `z`, `g` is the piecewise linear map `pl n b c` below with breakpoints
`0 = b 0 ≤ b 1 ≤ ⋯ ≤ b n` mapped to values `0 = c 0 ≤ c 1 ≤ ⋯ ≤ c n = b n`, and the identity beyond
`b n`. Pieces may be degenerate (`b j = b (j+1)`, then also `c j = c (j+1)`): this is how the number of
active breakpoints varies with the direction `z` while the formula stays uniform. We prove continuity
(jointly in `z` and the radius, including at degenerate pieces), strict monotonicity, the values on each
piece, surjectivity and the joint continuity of the inverse family. The ramp representation
`∑ (c (j+1) - c j) · clamp ((t - b j) / (b (j+1) - b j))` avoids case splits on pieces.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.PL

open Set Finset Filter Topology Function

/-- Clamp to `[0, 1]`. -/
def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp_nonneg (x : ℝ) : 0 ≤ clamp x := le_max_left _ _

theorem clamp_le_one (x : ℝ) : clamp x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  rw [clamp, max_eq_left]; exact (min_le_right _ _).trans h

theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  rw [clamp, min_eq_left h, max_eq_right zero_le_one]

theorem clamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp x = x := by
  rw [clamp, min_eq_right h1, max_eq_right h0]

theorem clamp_mono : Monotone clamp := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clamp_lt_clamp {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hxy : x < y) : clamp x < clamp y := by
  rw [clamp_of_mem hx0 hx1.le, clamp]
  exact lt_of_lt_of_le (lt_min hx1 hxy) (le_max_right _ _)

/-- The ramp coordinate of `t` on the piece `[b j, b (j+1)]` (equal to `0` on a degenerate piece). -/
def ratio (b : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ := (t - b j) * (b (j + 1) - b j)⁻¹

/-- The piecewise linear map with breakpoints `b 0 = 0 ≤ ⋯ ≤ b n`, values `c 0 = 0 ≤ ⋯ ≤ c n = b n`,
extended by the identity outside `[0, b n]`. -/
def pl (n : ℕ) (b c : ℕ → ℝ) (t : ℝ) : ℝ :=
  (∑ j ∈ range n, (c (j + 1) - c j) * clamp (ratio b j t)) + max (t - b n) 0 + min t 0

/-- Admissible piecewise linear data (degenerate pieces allowed). -/
structure PLData (n : ℕ) (b c : ℕ → ℝ) : Prop where
  one_le : 1 ≤ n
  b_zero : b 0 = 0
  c_zero : c 0 = 0
  top_eq : c n = b n
  top_pos : 0 < b n
  b_mono : ∀ j, j < n → b j ≤ b (j + 1)
  c_mono : ∀ j, j < n → c j ≤ c (j + 1)
  strict : ∀ j, j < n → b j < b (j + 1) → c j < c (j + 1)
  deg : ∀ j, j < n → b j = b (j + 1) → c j = c (j + 1)

variable {n : ℕ} {b c : ℕ → ℝ}

namespace PLData

theorem b_mono' (h : PLData n b c) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : b i ≤ b j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (h.b_mono _ (by omega))

theorem c_mono' (h : PLData n b c) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : c i ≤ c j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (h.c_mono _ (by omega))

theorem b_nonneg (h : PLData n b c) {j : ℕ} (hj : j ≤ n) : 0 ≤ b j := by
  have := h.b_mono' (Nat.zero_le j) hj
  rwa [h.b_zero] at this

theorem c_nonneg (h : PLData n b c) {j : ℕ} (hj : j ≤ n) : 0 ≤ c j := by
  have := h.c_mono' (Nat.zero_le j) hj
  rwa [h.c_zero] at this

theorem b_le_top (h : PLData n b c) {j : ℕ} (hj : j ≤ n) : b j ≤ b n := h.b_mono' hj le_rfl

theorem c_le_top (h : PLData n b c) {j : ℕ} (hj : j ≤ n) : c j ≤ c n := h.c_mono' hj le_rfl

theorem gap_nonneg (h : PLData n b c) {j : ℕ} (hj : j < n) : 0 ≤ b (j + 1) - b j :=
  sub_nonneg.2 (h.b_mono j hj)

theorem coef_nonneg (h : PLData n b c) {j : ℕ} (hj : j < n) : 0 ≤ c (j + 1) - c j :=
  sub_nonneg.2 (h.c_mono j hj)

end PLData

/-! ### The individual terms -/

theorem term_of_le (h : PLData n b c) {j : ℕ} (hj : j < n) {t : ℝ} (ht : b (j + 1) ≤ t) :
    (c (j + 1) - c j) * clamp (ratio b j t) = c (j + 1) - c j := by
  rcases (h.gap_nonneg hj).lt_or_eq with hg | hg
  · rw [clamp_of_one_le, mul_one]
    rw [ratio, ← mul_inv_cancel₀ hg.ne']
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 hg).le
  · have hdeg := h.deg j hj (by linarith)
    rw [hdeg, sub_self, zero_mul]

theorem term_of_ge (h : PLData n b c) {j : ℕ} (hj : j < n) {t : ℝ} (ht : t ≤ b j) :
    (c (j + 1) - c j) * clamp (ratio b j t) = 0 := by
  rw [clamp_of_nonpos, mul_zero]
  exact mul_nonpos_iff.2 (Or.inr ⟨sub_nonpos.2 ht, inv_nonneg.2 (h.gap_nonneg hj)⟩)

theorem term_nonneg (h : PLData n b c) {j : ℕ} (hj : j < n) (t : ℝ) :
    0 ≤ (c (j + 1) - c j) * clamp (ratio b j t) :=
  mul_nonneg (h.coef_nonneg hj) (clamp_nonneg _)

theorem term_le_coef (h : PLData n b c) {j : ℕ} (hj : j < n) (t : ℝ) :
    (c (j + 1) - c j) * clamp (ratio b j t) ≤ c (j + 1) - c j :=
  mul_le_of_le_one_right (h.coef_nonneg hj) (clamp_le_one _)

theorem term_mono (h : PLData n b c) {j : ℕ} (hj : j < n) {t t' : ℝ} (htt : t ≤ t') :
    (c (j + 1) - c j) * clamp (ratio b j t) ≤ (c (j + 1) - c j) * clamp (ratio b j t') :=
  mul_le_mul_of_nonneg_left
    (clamp_mono (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (h.gap_nonneg hj))))
    (h.coef_nonneg hj)

/-! ### Values of `pl` -/

theorem pl_breakpoint (h : PLData n b c) {m : ℕ} (hm : m ≤ n) : pl n b c (b m) = c m := by
  unfold pl
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  have h1 : ∑ j ∈ range m, (c (j + 1) - c j) * clamp (ratio b j (b m)) =
      ∑ j ∈ range m, (c (j + 1) - c j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact term_of_le h (by omega) (h.b_mono' (by omega) hm)
  have h2 : ∑ j ∈ Ico m n, (c (j + 1) - c j) * clamp (ratio b j (b m)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    exact term_of_ge h hj.2 (h.b_mono' hj.1 hj.2.le)
  rw [h1, h2, Finset.sum_range_sub, h.c_zero, max_eq_right (sub_nonpos.2 (h.b_le_top hm)),
    min_eq_right (h.b_nonneg hm)]
  ring

theorem pl_zero (h : PLData n b c) : pl n b c 0 = 0 := by
  have := pl_breakpoint h (Nat.zero_le n)
  rwa [h.b_zero, h.c_zero] at this

theorem pl_of_nonpos (h : PLData n b c) {t : ℝ} (ht : t ≤ 0) : pl n b c t = t := by
  unfold pl
  have h1 : ∑ j ∈ range n, (c (j + 1) - c j) * clamp (ratio b j t) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact term_of_ge h hj (ht.trans (h.b_nonneg hj.le))
  rw [h1, max_eq_right (by linarith [h.top_pos]), min_eq_left ht]
  ring

theorem pl_of_top_le (h : PLData n b c) {t : ℝ} (ht : b n ≤ t) : pl n b c t = t := by
  unfold pl
  have h1 : ∑ j ∈ range n, (c (j + 1) - c j) * clamp (ratio b j t) =
      ∑ j ∈ range n, (c (j + 1) - c j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact term_of_le h hj ((h.b_le_top hj).trans ht)
  rw [h1, Finset.sum_range_sub, h.c_zero, h.top_eq, max_eq_left (by linarith),
    min_eq_right (by linarith [h.top_pos])]
  ring

theorem pl_piece (h : PLData n b c) {i : ℕ} (hi : i < n) {t : ℝ} (h1 : b i ≤ t)
    (h2 : t ≤ b (i + 1)) : pl n b c t = c i + (c (i + 1) - c i) * clamp (ratio b i t) := by
  unfold pl
  rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ n from hi), Finset.sum_range_succ]
  have hA : ∑ j ∈ range i, (c (j + 1) - c j) * clamp (ratio b j t) =
      ∑ j ∈ range i, (c (j + 1) - c j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact term_of_le h (by omega) ((h.b_mono' (show j + 1 ≤ i by omega) hi.le).trans h1)
  have hB : ∑ j ∈ Ico (i + 1) n, (c (j + 1) - c j) * clamp (ratio b j t) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    exact term_of_ge h hj.2 (h2.trans (h.b_mono' hj.1 hj.2.le))
  rw [hA, hB, Finset.sum_range_sub, h.c_zero,
    max_eq_right (sub_nonpos.2 (h2.trans (h.b_le_top hi))), min_eq_right ((h.b_nonneg hi.le).trans h1)]
  ring

theorem pl_piece_bounds (h : PLData n b c) {i : ℕ} (hi : i < n) {t : ℝ} (h1 : b i ≤ t)
    (h2 : t ≤ b (i + 1)) : c i ≤ pl n b c t ∧ pl n b c t ≤ c (i + 1) := by
  rw [pl_piece h hi h1 h2]
  have := term_nonneg h hi t
  have := term_le_coef h hi t
  constructor <;> linarith

theorem exists_piece (h : PLData n b c) {t : ℝ} (h0 : 0 ≤ t) (ht : t < b n) :
    ∃ i, i < n ∧ b i ≤ t ∧ t < b (i + 1) := by
  classical
  have hex : ∃ j, t < b j := ⟨n, ht⟩
  have hk : t < b (Nat.find hex) := Nat.find_spec hex
  have hkn : Nat.find hex ≤ n := Nat.find_min' hex ht
  have hk0 : Nat.find hex ≠ 0 := by
    intro hk0
    rw [hk0, h.b_zero] at hk
    exact absurd hk (not_lt.2 h0)
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    exact not_lt.1 this
  · have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [e]; exact hk

theorem pl_monotone (h : PLData n b c) : Monotone (pl n b c) := by
  intro t t' htt
  unfold pl
  refine add_le_add (add_le_add (Finset.sum_le_sum fun j hj => ?_)
    (max_le_max (by linarith) le_rfl)) (min_le_min htt le_rfl)
  rw [Finset.mem_range] at hj
  exact term_mono h hj htt

theorem pl_nonneg (h : PLData n b c) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pl n b c t := by
  have := pl_monotone h ht
  rwa [pl_zero h] at this

theorem pl_strictMono (h : PLData n b c) : StrictMono (pl n b c) := by
  intro t t' hlt
  rcases le_or_gt t' 0 with ht' | ht'
  · rw [pl_of_nonpos h (hlt.le.trans ht'), pl_of_nonpos h ht']; exact hlt
  rcases le_or_gt (b n) t with ht | ht
  · rw [pl_of_top_le h ht, pl_of_top_le h (ht.trans hlt.le)]; exact hlt
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [pl_of_nonpos h ht0.le]
    calc t < 0 := ht0
      _ = pl n b c 0 := (pl_zero h).symm
      _ ≤ pl n b c t' := pl_monotone h ht'.le
  · obtain ⟨i, hi, hi1, hi2⟩ := exists_piece h ht0 ht
    rw [pl_piece h hi hi1 hi2.le]
    have hgap : 0 < b (i + 1) - b i := by linarith
    have hcoef : 0 < c (i + 1) - c i := sub_pos.2 (h.strict i hi (by linarith))
    have key : c i + (c (i + 1) - c i) * clamp (ratio b i t') ≤ pl n b c t' := by
      unfold pl
      have hsub : ∑ j ∈ range (i + 1), (c (j + 1) - c j) * clamp (ratio b j t') ≤
          ∑ j ∈ range n, (c (j + 1) - c j) * clamp (ratio b j t') :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
          fun j hj _ => term_nonneg h (Finset.mem_range.1 hj) t'
      rw [Finset.sum_range_succ] at hsub
      have hA : ∑ j ∈ range i, (c (j + 1) - c j) * clamp (ratio b j t') =
          ∑ j ∈ range i, (c (j + 1) - c j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        exact term_of_le h (by omega)
          (((h.b_mono' (show j + 1 ≤ i by omega) hi.le).trans hi1).trans hlt.le)
      rw [hA, Finset.sum_range_sub, h.c_zero] at hsub
      have hmax : 0 ≤ max (t' - b n) 0 := le_max_right _ _
      rw [min_eq_right ht'.le]
      linarith
    have hc : clamp (ratio b i t) < clamp (ratio b i t') := by
      apply clamp_lt_clamp
      · exact mul_nonneg (sub_nonneg.2 hi1) (inv_pos.2 hgap).le
      · rw [ratio, ← mul_inv_cancel₀ hgap.ne']
        exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hgap)
      · exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hgap)
    have := mul_lt_mul_of_pos_left hc hcoef
    linarith

theorem pl_continuous : Continuous (pl n b c) := by
  unfold pl ratio
  refine ((continuous_finsetSum _ fun j _ => ?_).add
    ((continuous_id.sub continuous_const).max continuous_const)).add
    (continuous_id.min continuous_const)
  exact continuous_const.mul
    (continuous_clamp.comp ((continuous_id.sub continuous_const).mul continuous_const))

theorem pl_surjective (h : PLData n b c) : Surjective (pl n b c) := by
  intro s
  rcases le_or_gt s 0 with hs | hs
  · exact ⟨s, pl_of_nonpos h hs⟩
  rcases le_or_gt (b n) s with hs' | hs'
  · exact ⟨s, pl_of_top_le h hs'⟩
  have hmem : s ∈ Icc (pl n b c 0) (pl n b c (b n)) := by
    rw [pl_zero h, pl_of_top_le h le_rfl]; exact ⟨hs.le, hs'.le⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc h.top_pos.le pl_continuous.continuousOn hmem
  exact ⟨t, ht⟩

/-! ### The inverse -/

/-- The inverse reparametrisation. -/
def plInv (h : PLData n b c) : ℝ → ℝ := surjInv (pl_surjective h)

theorem pl_plInv (h : PLData n b c) (s : ℝ) : pl n b c (plInv h s) = s :=
  surjInv_eq (pl_surjective h) s

theorem plInv_pl (h : PLData n b c) (t : ℝ) : plInv h (pl n b c t) = t :=
  (pl_strictMono h).injective (pl_plInv h _)

theorem plInv_nonpos (h : PLData n b c) {s : ℝ} (hs : s ≤ 0) : plInv h s ≤ 0 := by
  have : pl n b c (plInv h s) ≤ pl n b c 0 := by rw [pl_plInv, pl_zero h]; exact hs
  exact (pl_strictMono h).le_iff_le.1 this

/-! ### Families parametrised by a direction space -/

section Family

variable {Z : Type*} [TopologicalSpace Z] {b c : Z → ℕ → ℝ}

/-- One ramp term of the family. -/
def term (b c : Z → ℕ → ℝ) (j : ℕ) (q : Z × ℝ) : ℝ :=
  (c q.1 (j + 1) - c q.1 j) * clamp (ratio (b q.1) j q.2)

theorem continuous_term (hb : ∀ j, Continuous fun z => b z j) (hc : ∀ j, Continuous fun z => c z j)
    (hz : ∀ z, PLData n (b z) (c z)) {j : ℕ} (hj : j < n) : Continuous (term b c j) := by
  have hcoef : Continuous fun q : Z × ℝ => c q.1 (j + 1) - c q.1 j :=
    ((hc (j + 1)).comp continuous_fst).sub ((hc j).comp continuous_fst)
  rw [continuous_iff_continuousAt]
  intro q₀
  by_cases hg : b q₀.1 (j + 1) - b q₀.1 j = 0
  · have hc0 : c q₀.1 (j + 1) - c q₀.1 j = 0 := by
      rw [(hz q₀.1).deg j hj (by linarith), sub_self]
    have hval : term b c j q₀ = 0 := by rw [term, hc0, zero_mul]
    rw [ContinuousAt, hval]
    refine squeeze_zero (fun q => term_nonneg (hz q.1) hj q.2) (fun q => term_le_coef (hz q.1) hj q.2) ?_
    have := hcoef.tendsto q₀
    rwa [hc0] at this
  · have hgap : ContinuousAt (fun q : Z × ℝ => b q.1 (j + 1) - b q.1 j) q₀ :=
      (((hb (j + 1)).comp continuous_fst).sub ((hb j).comp continuous_fst)).continuousAt
    have hinv : ContinuousAt (fun q : Z × ℝ => (b q.1 (j + 1) - b q.1 j)⁻¹) q₀ := hgap.inv₀ hg
    have hnum : ContinuousAt (fun q : Z × ℝ => q.2 - b q.1 j) q₀ :=
      (continuous_snd.sub ((hb j).comp continuous_fst)).continuousAt
    show ContinuousAt (fun q : Z × ℝ =>
      (c q.1 (j + 1) - c q.1 j) * clamp ((q.2 - b q.1 j) * (b q.1 (j + 1) - b q.1 j)⁻¹)) q₀
    exact hcoef.continuousAt.mul (continuous_clamp.continuousAt.comp (hnum.mul hinv))

theorem continuous_pl_family (hb : ∀ j, Continuous fun z => b z j)
    (hc : ∀ j, Continuous fun z => c z j) (hz : ∀ z, PLData n (b z) (c z)) :
    Continuous fun q : Z × ℝ => pl n (b q.1) (c q.1) q.2 := by
  have e : (fun q : Z × ℝ => pl n (b q.1) (c q.1) q.2) =
      fun q => (∑ j ∈ range n, term b c j q) + max (q.2 - b q.1 n) 0 + min q.2 0 := by
    funext q; rfl
  rw [e]
  refine ((continuous_finsetSum _ fun j hj => continuous_term hb hc hz (Finset.mem_range.1 hj)).add
    ((continuous_snd.sub ((hb n).comp continuous_fst)).max continuous_const)).add
    (continuous_snd.min continuous_const)

theorem continuous_plInv_family (hb : ∀ j, Continuous fun z => b z j)
    (hc : ∀ j, Continuous fun z => c z j) (hz : ∀ z, PLData n (b z) (c z)) :
    Continuous fun q : Z × ℝ => plInv (hz q.1) q.2 := by
  have hcont := continuous_pl_family hb hc hz
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, t₀⟩
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro l hl
    have hl' : Continuous fun q : Z × ℝ => pl n (b q.1) (c q.1) l :=
      hcont.comp (continuous_fst.prodMk continuous_const)
    have hopen : IsOpen {q : Z × ℝ | pl n (b q.1) (c q.1) l < q.2} := isOpen_lt hl' continuous_snd
    have hmem : (z₀, t₀) ∈ {q : Z × ℝ | pl n (b q.1) (c q.1) l < q.2} := by
      show pl n (b z₀) (c z₀) l < t₀
      have := pl_strictMono (hz z₀) hl
      rwa [pl_plInv] at this
    filter_upwards [hopen.mem_nhds hmem] with q hq
    have : pl n (b q.1) (c q.1) l < pl n (b q.1) (c q.1) (plInv (hz q.1) q.2) := by rwa [pl_plInv]
    exact (pl_strictMono (hz q.1)).lt_iff_lt.1 this
  · intro u hu
    have hu' : Continuous fun q : Z × ℝ => pl n (b q.1) (c q.1) u :=
      hcont.comp (continuous_fst.prodMk continuous_const)
    have hopen : IsOpen {q : Z × ℝ | q.2 < pl n (b q.1) (c q.1) u} := isOpen_lt continuous_snd hu'
    have hmem : (z₀, t₀) ∈ {q : Z × ℝ | q.2 < pl n (b q.1) (c q.1) u} := by
      show t₀ < pl n (b z₀) (c z₀) u
      have := pl_strictMono (hz z₀) hu
      rwa [pl_plInv] at this
    filter_upwards [hopen.mem_nhds hmem] with q hq
    have : pl n (b q.1) (c q.1) (plInv (hz q.1) q.2) < pl n (b q.1) (c q.1) u := by rwa [pl_plInv]
    exact (pl_strictMono (hz q.1)).lt_iff_lt.1 this

end Family

end Poincare4D.BingShrinking.PL

end
