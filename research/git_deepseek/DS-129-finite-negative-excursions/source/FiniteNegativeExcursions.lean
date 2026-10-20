import FiniteTransverseLevelCrossings
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Finset.Max

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Classical

/-! # Finite ordered negative excursions of a transverse `C¹` level arc

This module consumes the finite ordered transverse crossing enumeration of
`FiniteTransverseLevelCrossings`.  It proves that the negative sublevel set of
a `C¹` function on `[0,1]`, with all level crossings transverse and with both
endpoints above the level, is a finite disjoint union of open intervals whose
endpoints are crossing points with opposite nonzero derivative signs.

No finiteness or enumeration of crossings is reproved here. -/

/-- The ordered endpoints `0, τ₀, τ₁, … , τ_{M-1}, 1` of the gap partition.
`gapPoint tau 0 = 0`, `gapPoint tau (k+1) = tau k` for `k < M`, and
`gapPoint tau (M+1) = 1`. -/
noncomputable def gapPoint {M : ℕ} (tau : Fin M → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if h : k < M then tau ⟨k, h⟩ else 1

@[simp] theorem gapPoint_zero {M : ℕ} (tau : Fin M → ℝ) : gapPoint tau 0 = 0 := rfl

theorem gapPoint_succ {M : ℕ} (tau : Fin M → ℝ) (k : ℕ) :
    gapPoint tau (k + 1) = if h : k < M then tau ⟨k, h⟩ else 1 := rfl

theorem gapPoint_succ_of_lt {M : ℕ} (tau : Fin M → ℝ) {k : ℕ} (h : k < M) :
    gapPoint tau (k + 1) = tau ⟨k, h⟩ := by
  simp [gapPoint_succ, h]

theorem gapPoint_succ_of_not_lt {M : ℕ} (tau : Fin M → ℝ) {k : ℕ} (h : ¬ k < M) :
    gapPoint tau (k + 1) = 1 := by
  simp [gapPoint_succ, h]

theorem gapPoint_eq_of_eq_succ {M : ℕ} (tau : Fin M → ℝ) {k j : ℕ}
    (hk : k = j + 1) (hj : j < M) : gapPoint tau k = tau ⟨j, hj⟩ := by
  subst k
  exact gapPoint_succ_of_lt tau hj

theorem gapPoint_pos_of_pos_of_le {M : ℕ} {tau : Fin M → ℝ}
    (hI : ∀ i : Fin M, tau i ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk0 : 0 < k) (hkM : k ≤ M) :
    0 < gapPoint tau k := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j < M := by omega
  rw [gapPoint_succ_of_lt tau hj]
  exact (hI ⟨j, hj⟩).1

theorem gapPoint_lt_one_of_pos_of_le {M : ℕ} {tau : Fin M → ℝ}
    (hI : ∀ i : Fin M, tau i ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk0 : 0 < k) (hkM : k ≤ M) :
    gapPoint tau k < 1 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j < M := by omega
  rw [gapPoint_succ_of_lt tau hj]
  exact (hI ⟨j, hj⟩).2

theorem gapPoint_nonneg {M : ℕ} {tau : Fin M → ℝ}
    (hI : ∀ i : Fin M, tau i ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk : k ≤ M) :
    0 ≤ gapPoint tau k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · exact le_of_lt (gapPoint_pos_of_pos_of_le hI hk0 hk)

theorem gapPoint_le_one {M : ℕ} {tau : Fin M → ℝ}
    (hI : ∀ i : Fin M, tau i ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk : k ≤ M) :
    gapPoint tau k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · norm_num
  · exact le_of_lt (gapPoint_lt_one_of_pos_of_le hI hk0 hk)

theorem gapPoint_succ_le_one {M : ℕ} {tau : Fin M → ℝ}
    (hI : ∀ i : Fin M, tau i ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk : k ≤ M) :
    gapPoint tau (k + 1) ≤ 1 := by
  by_cases h : k < M
  · exact gapPoint_le_one hI (by omega)
  · rw [gapPoint_succ_of_not_lt tau h]

theorem gapPoint_lt_succ {M : ℕ} {tau : Fin M → ℝ}
    (hmono : StrictMono tau) (hI : ∀ i : Fin M, tau i ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ M) : gapPoint tau k < gapPoint tau (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · by_cases hM : M = 0
    · subst M
      rw [gapPoint_zero, gapPoint_succ_of_not_lt tau (by omega : ¬ (0 : ℕ) < 0)]
      norm_num
    · have h0M : 0 < M := Nat.pos_of_ne_zero hM
      rw [gapPoint_zero, gapPoint_succ_of_lt tau h0M]
      exact (hI ⟨0, h0M⟩).1
  · by_cases hkM : k < M
    · have hk1 : k - 1 < M := by omega
      have hck : gapPoint tau k = tau ⟨k - 1, hk1⟩ :=
        gapPoint_eq_of_eq_succ tau (by omega : k = (k - 1) + 1) hk1
      rw [hck, gapPoint_succ_of_lt tau hkM]
      exact hmono (by simp [Fin.lt_def]; omega)
    · have hk_eq : k = M := by omega
      subst k
      have hM1 : M - 1 < M := by omega
      have hcM : gapPoint tau M = tau ⟨M - 1, hM1⟩ :=
        gapPoint_eq_of_eq_succ tau (by omega : M = (M - 1) + 1) hM1
      rw [hcM, gapPoint_succ_of_not_lt tau (by omega : ¬ M < M)]
      exact (hI ⟨M - 1, hM1⟩).2

/-- The genuine interval sign lemma: a continuous real function which never
takes the value `a` on an open interval is entirely below `a` or entirely
above `a` there. -/
theorem level_sign_constant {phi : ℝ → ℝ} (hcont : Continuous phi) {a l r : ℝ}
    (hlr : l < r) (hno : ∀ t ∈ Ioo l r, phi t ≠ a) :
    (∀ t ∈ Ioo l r, phi t < a) ∨ (∀ t ∈ Ioo l r, a < phi t) := by
  classical
  obtain ⟨z, hz⟩ := exists_between hlr
  have hzmem : z ∈ Ioo l r := ⟨hz.1, hz.2⟩
  have hsub (u v : ℝ) (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) :
      Icc (phi u) (phi v) ⊆ phi '' Ioo l r :=
    isPreconnected_Ioo.intermediate_value hu hv hcont.continuousOn
  rcases lt_trichotomy (phi z) a with hlt | heq | hgt
  · left
    intro t ht
    by_contra hnot
    have hle : a ≤ phi t := le_of_not_gt hnot
    have hne : a ≠ phi t := (hno t ht).symm
    have hagt : a < phi t := lt_of_le_of_ne hle hne
    have ha : a ∈ Icc (phi z) (phi t) := ⟨le_of_lt hlt, le_of_lt hagt⟩
    obtain ⟨w, hwmem, hw⟩ := hsub z t hzmem ht ha
    exact hno w hwmem hw
  · exact absurd heq (hno z hzmem)
  · right
    intro t ht
    by_contra hnot
    have hle : phi t ≤ a := le_of_not_gt hnot
    have hne : phi t ≠ a := hno t ht
    have hlt' : phi t < a := lt_of_le_of_ne hle hne
    have ha : a ∈ Icc (phi t) (phi z) := ⟨le_of_lt hlt', le_of_lt hgt⟩
    obtain ⟨w, hwmem, hw⟩ := hsub t z ht hzmem ha
    exact hno w hwmem hw

theorem level_sign_constant_of_pos {phi : ℝ → ℝ} (hcont : Continuous phi) {a l r : ℝ}
    (hlr : l < r) (hno : ∀ t ∈ Ioo l r, phi t ≠ a) {z : ℝ} (hz : z ∈ Ioo l r)
    (hzpos : a < phi z) :
    ∀ t ∈ Ioo l r, a < phi t := by
  rcases level_sign_constant hcont hlr hno with hneg | hpos
  · exact absurd (hneg z hz) (not_lt.mpr (le_of_lt hzpos))
  · exact hpos

theorem level_sign_constant_of_neg {phi : ℝ → ℝ} (hcont : Continuous phi) {a l r : ℝ}
    (hlr : l < r) (hno : ∀ t ∈ Ioo l r, phi t ≠ a) {z : ℝ} (hz : z ∈ Ioo l r)
    (hzneg : phi z < a) :
    ∀ t ∈ Ioo l r, phi t < a := by
  rcases level_sign_constant hcont hlr hno with hneg | hpos
  · exact hneg
  · exact absurd (hpos z hz) (not_lt.mpr (le_of_lt hzneg))

/-! ## One-sided derivative signs -/

theorem deriv_nonpos_of_gt_on_left {phi : ℝ → ℝ} {a L x : ℝ}
    (hderiv : HasDerivAt phi (deriv phi x) x) (hx : phi x = a) (hL : L < x)
    (hpos : ∀ t ∈ Ioo L x, a < phi t) :
    deriv phi x ≤ 0 := by
  have hlim : Tendsto (slope phi x) (𝓝[<] x) (𝓝 (deriv phi x)) :=
    hderiv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)
  have hev : ∀ᶠ t in 𝓝[<] x, slope phi x t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hL] with t ht
    have hnum : 0 < phi t - phi x := sub_pos.mpr (by simpa [hx] using hpos t ht)
    have hden : t - x < 0 := sub_neg.mpr ht.2
    rw [slope_def_field]
    exact le_of_lt (div_neg_of_pos_of_neg hnum hden)
  exact le_of_tendsto hlim hev

theorem deriv_nonneg_of_lt_on_left {phi : ℝ → ℝ} {a L x : ℝ}
    (hderiv : HasDerivAt phi (deriv phi x) x) (hx : phi x = a) (hL : L < x)
    (hneg : ∀ t ∈ Ioo L x, phi t < a) :
    0 ≤ deriv phi x := by
  have hlim : Tendsto (slope phi x) (𝓝[<] x) (𝓝 (deriv phi x)) :=
    hderiv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)
  have hev : ∀ᶠ t in 𝓝[<] x, 0 ≤ slope phi x t := by
    filter_upwards [Ioo_mem_nhdsLT hL] with t ht
    have hnum : phi t - phi x < 0 := sub_neg.mpr (by simpa [hx] using hneg t ht)
    have hden : t - x < 0 := sub_neg.mpr ht.2
    rw [slope_def_field]
    exact le_of_lt (div_pos_of_neg_of_neg hnum hden)
  exact ge_of_tendsto hlim hev

theorem deriv_nonneg_of_gt_on_right {phi : ℝ → ℝ} {a x R : ℝ}
    (hderiv : HasDerivAt phi (deriv phi x) x) (hx : phi x = a) (hR : x < R)
    (hpos : ∀ t ∈ Ioo x R, a < phi t) :
    0 ≤ deriv phi x := by
  have hlim : Tendsto (slope phi x) (𝓝[>] x) (𝓝 (deriv phi x)) :=
    hderiv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  have hev : ∀ᶠ t in 𝓝[>] x, 0 ≤ slope phi x t := by
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    have hnum : 0 < phi t - phi x := sub_pos.mpr (by simpa [hx] using hpos t ht)
    have hden : 0 < t - x := sub_pos.mpr ht.1
    rw [slope_def_field]
    exact le_of_lt (div_pos hnum hden)
  exact ge_of_tendsto hlim hev

theorem deriv_nonpos_of_lt_on_right {phi : ℝ → ℝ} {a x R : ℝ}
    (hderiv : HasDerivAt phi (deriv phi x) x) (hx : phi x = a) (hR : x < R)
    (hneg : ∀ t ∈ Ioo x R, phi t < a) :
    deriv phi x ≤ 0 := by
  have hlim : Tendsto (slope phi x) (𝓝[>] x) (𝓝 (deriv phi x)) :=
    hderiv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  have hev : ∀ᶠ t in 𝓝[>] x, slope phi x t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    have hnum : phi t - phi x < 0 := sub_neg.mpr (by simpa [hx] using hneg t ht)
    have hden : 0 < t - x := sub_pos.mpr ht.1
    rw [slope_def_field]
    exact le_of_lt (div_neg_of_neg_of_pos hnum hden)
  exact le_of_tendsto hlim hev

/-! ## Boundary witnesses -/

theorem exists_mem_Ioo_zero_of_eventually_gt {phi : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ), a < phi t) :
    ∃ t ∈ Ioo (0 : ℝ) c, a < phi t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨min c ε / 2, ?_, ?_⟩
  · constructor
    · have : 0 < min c ε := lt_min hc hε
      linarith
    · have h1 : min c ε ≤ c := min_le_left _ _
      linarith
  · have htpos : 0 < min c ε / 2 := by positivity
    have hdist : dist (min c ε / 2) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
      have h2 : min c ε ≤ ε := min_le_right _ _
      linarith
    exact hball hdist

theorem exists_mem_Ioo_one_of_eventually_gt {phi : ℝ → ℝ} {a c : ℝ} (hc : c < 1)
    (hev : ∀ᶠ t in 𝓝 (1 : ℝ), a < phi t) :
    ∃ t ∈ Ioo c 1, a < phi t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hlt : max c (1 - ε) < 1 := max_lt hc (by linarith)
  obtain ⟨t, ht1, ht2⟩ := exists_between hlt
  refine ⟨t, ⟨lt_of_le_of_lt (le_max_left _ _) ht1, ht2⟩, ?_⟩
  have hnear : dist t 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht2)]
    have hlt' : 1 - ε < t := lt_of_le_of_lt (le_max_right _ _) ht1
    linarith
  exact hball hnear

/-! ## Gaps contain no crossings -/

theorem gap_no_crossing {phi : ℝ → ℝ} {a : ℝ} {M : ℕ} {tau : Fin M → ℝ}
    (hmono : StrictMono tau) (hrange : Set.range tau = levelCrossingSet phi a)
    (hI : ∀ i : Fin M, tau i ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ M) :
    ∀ t ∈ Ioo (gapPoint tau k) (gapPoint tau (k + 1)), phi t ≠ a := by
  intro t ht hphia
  have htIcc : t ∈ Icc (0 : ℝ) 1 := by
    have h1 : 0 ≤ gapPoint tau k := gapPoint_nonneg hI hk
    have h2 : gapPoint tau (k + 1) ≤ 1 := gapPoint_succ_le_one hI hk
    exact ⟨le_trans h1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) h2⟩
  have htS : t ∈ Set.range tau := by
    rw [hrange]
    exact ⟨htIcc, hphia⟩
  obtain ⟨j, rfl⟩ := htS
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · by_cases hM : M = 0
    · subst M
      exact Fin.elim0 j
    · have h0M : 0 < M := Nat.pos_of_ne_zero hM
      rw [gapPoint_zero, gapPoint_succ_of_lt tau h0M] at ht
      have hjlt : j < (⟨0, h0M⟩ : Fin M) := hmono.lt_iff_lt.mp ht.2
      have : ¬ j < (⟨0, h0M⟩ : Fin M) := by
        simp [Fin.lt_def]
      exact this hjlt
  · by_cases hkM : k < M
    · have hk1 : k - 1 < M := by omega
      have hck : gapPoint tau k = tau ⟨k - 1, hk1⟩ :=
        gapPoint_eq_of_eq_succ tau (by omega : k = (k - 1) + 1) hk1
      rw [hck, gapPoint_succ_of_lt tau hkM] at ht
      have hj1 : (⟨k - 1, hk1⟩ : Fin M) < j := hmono.lt_iff_lt.mp ht.1
      have hj2 : j < (⟨k, hkM⟩ : Fin M) := hmono.lt_iff_lt.mp ht.2
      have h1 : k - 1 < j.val := hj1
      have h2 : j.val < k := hj2
      omega
    · have hk_eq : k = M := by omega
      subst k
      have hM1 : M - 1 < M := by omega
      have hcM : gapPoint tau M = tau ⟨M - 1, hM1⟩ :=
        gapPoint_eq_of_eq_succ tau (by omega : M = (M - 1) + 1) hM1
      rw [hcM, gapPoint_succ_of_not_lt tau (by omega : ¬ M < M)] at ht
      have hj1 : (⟨M - 1, hM1⟩ : Fin M) < j := hmono.lt_iff_lt.mp ht.1
      have h1 : M - 1 < j.val := hj1
      have h2 : j.val < M := j.is_lt
      omega

/-! ## Finite ordered negative excursions -/

/-- **Finite negative excursions.**  Let `phi` be `C¹` on `ℝ`, all its crossings
of the level `a` in `[0,1]` transverse, and let `phi 0 > a`, `phi 1 > a`.  Then
the negative set `{t ∈ [0,1] | phi t < a}` is a finite disjoint union of open
intervals with endpoints at transverse level crossings, ordered from a
downward crossing to the next upward crossing.  The empty negative set is
represented by `N = 0`. -/
theorem finite_negative_excursions (phi : ℝ → ℝ) (hphi : ContDiff ℝ 1 phi) (a : ℝ)
    (htrans : ∀ t ∈ Icc (0 : ℝ) 1, phi t = a → deriv phi t ≠ 0)
    (h0 : a < phi 0) (h1 : a < phi 1) :
    ∃ (N : ℕ) (l r : Fin N → ℝ),
      (∀ i : Fin N, 0 < l i ∧ l i < r i ∧ r i < 1 ∧ phi (l i) = a ∧
        phi (r i) = a ∧ deriv phi (l i) < 0 ∧ 0 < deriv phi (r i)) ∧
      (∀ i j : Fin N, i < j → r i < l j) ∧
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ phi t < a} = ⋃ i : Fin N, Ioo (l i) (r i) := by
  classical
  have h0ne : phi 0 ≠ a := ne_of_gt h0
  have h1ne : phi 1 ≠ a := ne_of_gt h1
  obtain ⟨M, tau, hmono, hrange, hI⟩ :=
    exists_strictMono_ordered_crossings_interior phi hphi a htrans h0ne h1ne
  let c : ℕ → ℝ := gapPoint tau
  have hc_eq : ∀ k, c k = gapPoint tau k := fun _ => rfl
  have htauS : ∀ i : Fin M, phi (tau i) = a := by
    intro i
    have hi : tau i ∈ levelCrossingSet phi a := by
      change tau i ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ phi t = a}
      rw [← hrange]
      exact Set.mem_range_self i
    exact hi.2
  have htauTrans : ∀ i : Fin M, deriv phi (tau i) ≠ 0 := by
    intro i
    exact htrans (tau i) ⟨le_of_lt (hI i).1, le_of_lt (hI i).2⟩ (htauS i)
  have hderivAt : ∀ x : ℝ, HasDerivAt phi (deriv phi x) x := fun x =>
    (hphi.differentiable_one x).hasDerivAt
  have hgap0 : ∀ t ∈ Ioo (c 0) (c 1), a < phi t := by
    have hlr0 : c 0 < c 1 := by
      have := gapPoint_lt_succ hmono hI (k := 0) (by omega : (0 : ℕ) ≤ M)
      simpa [c] using this
    have hno0 : ∀ t ∈ Ioo (c 0) (c 1), phi t ≠ a := by
      simpa [c] using gap_no_crossing hmono hrange hI (k := 0) (by omega : (0 : ℕ) ≤ M)
    have hev0 : ∀ᶠ t in 𝓝 (0 : ℝ), a < phi t :=
      (continuous_const.continuousAt).eventually_lt hphi.continuous.continuousAt h0
    have hc1pos : 0 < c 1 := lt_of_lt_of_le hlr0 (le_refl (c 1)) |>.trans_eq rfl
    obtain ⟨z0, hz0, hz0pos⟩ :=
      exists_mem_Ioo_zero_of_eventually_gt (phi := phi) (a := a) (c := c 1)
        (by simpa [c] using hc1pos) (by simpa using hev0)
    exact level_sign_constant_of_pos hphi.continuous hlr0 hno0 hz0 hz0pos
  have hgapM : ∀ t ∈ Ioo (c M) (c (M + 1)), a < phi t := by
    have hcM1 : c (M + 1) = 1 := by simp [c, gapPoint_succ_of_not_lt tau (by omega : ¬ M < M)]
    have hlrM : c M < c (M + 1) := by
      have := gapPoint_lt_succ hmono hI (k := M) (le_refl M)
      simpa [c] using this
    have hcMlt1 : c M < 1 := by simpa [hcM1] using hlrM
    have hnoM : ∀ t ∈ Ioo (c M) (c (M + 1)), phi t ≠ a := by
      simpa [c] using gap_no_crossing hmono hrange hI (k := M) (le_refl M)
    have hev1 : ∀ᶠ t in 𝓝 (1 : ℝ), a < phi t :=
      (continuous_const.continuousAt).eventually_lt hphi.continuous.continuousAt h1
    obtain ⟨z1, hz1, hz1pos⟩ :=
      exists_mem_Ioo_one_of_eventually_gt (phi := phi) (a := a) (c := c M)
        (by simpa [c] using hcMlt1) (by simpa using hev1)
    have hz1' : z1 ∈ Ioo (c M) (c (M + 1)) := by
      simpa [hcM1] using hz1
    exact level_sign_constant_of_pos hphi.continuous hlrM hnoM hz1' hz1pos
  have hgap_parity : ∀ k : ℕ, k ≤ M →
      (Even k → ∀ t, t ∈ Ioo (c k) (c (k + 1)) → a < phi t) ∧
      (Odd k → ∀ t, t ∈ Ioo (c k) (c (k + 1)) → phi t < a) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨?_, ?_⟩
        · intro _; simpa [c] using hgap0
        · intro hodd
          rcases hodd with ⟨j, hj⟩
          omega
    | succ k ih =>
        intro hkMs
        have hkM : k ≤ M := by omega
        have hklt : k < M := by omega
        have hPk := ih hkM
        have hcsucc : c (k + 1) = tau ⟨k, hklt⟩ := by
          simpa [c] using gapPoint_succ_of_lt tau hklt
        have hlrk : c k < c (k + 1) := by
          simpa [c] using gapPoint_lt_succ hmono hI hkM
        have hlrk1 : c (k + 1) < c ((k + 1) + 1) := by
          simpa [c] using gapPoint_lt_succ hmono hI (k := k + 1) (by omega : k + 1 ≤ M)
        have hnok1 : ∀ t ∈ Ioo (c (k + 1)) (c ((k + 1) + 1)), phi t ≠ a := by
          simpa [c] using gap_no_crossing hmono hrange hI (k := k + 1) (by omega : k + 1 ≤ M)
        rcases Nat.even_or_odd k with hke | hko
        · have hposk : ∀ t ∈ Ioo (c k) (c (k + 1)), a < phi t := hPk.1 hke
          have hle : deriv phi (tau ⟨k, hklt⟩) ≤ 0 := by
            refine deriv_nonpos_of_gt_on_left (hderivAt _) (htauS _) (L := c k) ?_ ?_
            · simpa [hcsucc] using hlrk
            · intro t ht
              exact hposk t (by simpa [hcsucc] using ht)
          have hnegderiv : deriv phi (tau ⟨k, hklt⟩) < 0 :=
            lt_of_le_of_ne hle (htauTrans _)
          have hnegnext : ∀ t ∈ Ioo (c (k + 1)) (c ((k + 1) + 1)), phi t < a := by
            rcases level_sign_constant hphi.continuous hlrk1 hnok1 with hneg | hpos
            · exact hneg
            · exfalso
              have hge : 0 ≤ deriv phi (tau ⟨k, hklt⟩) := by
                refine deriv_nonneg_of_gt_on_right (hderivAt _) (htauS _) (R := c ((k + 1) + 1)) ?_ ?_
                · simpa [hcsucc] using hlrk1
                · intro t ht
                  exact hpos t (by simpa [hcsucc] using ht)
              linarith
          refine ⟨?_, ?_⟩
          · intro heven
            rcases hke with ⟨u, hu⟩
            rcases heven with ⟨v, hv⟩
            exfalso
            omega
          · intro _; exact hnegnext
        · have hnegk : ∀ t ∈ Ioo (c k) (c (k + 1)), phi t < a := hPk.2 hko
          have hge : 0 ≤ deriv phi (tau ⟨k, hklt⟩) := by
            refine deriv_nonneg_of_lt_on_left (hderivAt _) (htauS _) (L := c k) ?_ ?_
            · simpa [hcsucc] using hlrk
            · intro t ht
              exact hnegk t (by simpa [hcsucc] using ht)
          have hposderiv : 0 < deriv phi (tau ⟨k, hklt⟩) :=
            lt_of_le_of_ne hge (Ne.symm (htauTrans _))
          have hposnext : ∀ t ∈ Ioo (c (k + 1)) (c ((k + 1) + 1)), a < phi t := by
            rcases level_sign_constant hphi.continuous hlrk1 hnok1 with hneg | hpos
            · exfalso
              have hle : deriv phi (tau ⟨k, hklt⟩) ≤ 0 := by
                refine deriv_nonpos_of_lt_on_right (hderivAt _) (htauS _) (R := c ((k + 1) + 1)) ?_ ?_
                · simpa [hcsucc] using hlrk1
                · intro t ht
                  exact hneg t (by simpa [hcsucc] using ht)
              linarith
            · exact hpos
          refine ⟨?_, ?_⟩
          · intro _; exact hposnext
          · intro hodd
            rcases hko with ⟨u, hu⟩
            rcases hodd with ⟨v, hv⟩
            exfalso
            omega
  have hEvenM : Even M := by
    rcases Nat.even_or_odd M with hEven | hOdd
    · exact hEven
    · exfalso
      have hlrM : c M < c (M + 1) := by
        simpa [c] using gapPoint_lt_succ hmono hI (k := M) (le_refl M)
      obtain ⟨t, ht⟩ := exists_between hlrM
      have hpos := hgapM t ht
      have hneg := (hgap_parity M le_rfl).2 hOdd t ht
      linarith
  obtain ⟨K, hK⟩ := hEvenM
  let N : ℕ := M / 2
  have hN : N = K := by omega
  have hM2N : M = 2 * N := by omega
  let l : Fin N → ℝ := fun i => tau ⟨2 * (i : ℕ), by omega⟩
  let r : Fin N → ℝ := fun i => tau ⟨2 * (i : ℕ) + 1, by omega⟩
  have hneg_on : ∀ (i : Fin N) (t : ℝ), t ∈ Ioo (l i) (r i) → phi t < a := by
    intro i t ht
    have h2i : 2 * (i : ℕ) < M := by omega
    have h2i1 : 2 * (i : ℕ) + 1 < M := by omega
    have hcl : c (2 * (i : ℕ) + 1) = l i := by
      change gapPoint tau (2 * (i : ℕ) + 1) = tau ⟨2 * (i : ℕ), by omega⟩
      rw [gapPoint_succ_of_lt tau h2i]
    have hcr : c (2 * (i : ℕ) + 2) = r i := by
      change gapPoint tau (2 * (i : ℕ) + 2) =
        tau ⟨2 * (i : ℕ) + 1, by omega⟩
      rw [show 2 * (i : ℕ) + 2 = (2 * (i : ℕ) + 1) + 1 by omega]
      rw [gapPoint_succ_of_lt tau h2i1]
    have htgap : t ∈ Ioo (c (2 * (i : ℕ) + 1)) (c (2 * (i : ℕ) + 2)) := by
      rw [hcl, hcr]
      exact ht
    have hodd : Odd (2 * (i : ℕ) + 1) := ⟨i, rfl⟩
    exact (hgap_parity (2 * (i : ℕ) + 1) (by omega)).2 hodd t htgap
  have hprops : ∀ i : Fin N,
      0 < l i ∧ l i < r i ∧ r i < 1 ∧ phi (l i) = a ∧
        phi (r i) = a ∧ deriv phi (l i) < 0 ∧ 0 < deriv phi (r i) := by
    intro i
    have h2i : 2 * (i : ℕ) < M := by omega
    have h2i1 : 2 * (i : ℕ) + 1 < M := by omega
    have hli : 0 < l i := (hI ⟨2 * (i : ℕ), h2i⟩).1
    have hri : r i < 1 := (hI ⟨2 * (i : ℕ) + 1, h2i1⟩).2
    have hlr : l i < r i := by
      exact hmono (by simp [Fin.lt_def])
    have hphil : phi (l i) = a := htauS ⟨2 * (i : ℕ), h2i⟩
    have hphir : phi (r i) = a := htauS ⟨2 * (i : ℕ) + 1, h2i1⟩
    have hdl : deriv phi (l i) < 0 := by
      have hle : deriv phi (l i) ≤ 0 := by
        refine deriv_nonpos_of_lt_on_right (hderivAt _) hphil hlr ?_
        intro t ht
        exact hneg_on i t ht
      exact lt_of_le_of_ne hle (htauTrans ⟨2 * (i : ℕ), h2i⟩)
    have hdr : 0 < deriv phi (r i) := by
      have hge : 0 ≤ deriv phi (r i) := by
        refine deriv_nonneg_of_lt_on_left (hderivAt _) hphir hlr ?_
        intro t ht
        exact hneg_on i t ht
      exact lt_of_le_of_ne hge (Ne.symm (htauTrans ⟨2 * (i : ℕ) + 1, h2i1⟩))
    exact ⟨hli, hlr, hri, hphil, hphir, hdl, hdr⟩
  have hsep : ∀ i j : Fin N, i < j → r i < l j := by
    intro i j hij
    exact hmono (by
      simp [Fin.lt_def]
      omega)
  have hcover : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ phi t < a} =
      ⋃ i : Fin N, Ioo (l i) (r i) := by
    ext t
    constructor
    · rintro ⟨htIcc, htneg⟩
      have htne0 : t ≠ 0 := by
        intro h
        rw [h] at htneg
        linarith
      have htne1 : t ≠ 1 := by
        intro h
        rw [h] at htneg
        linarith
      have ht0 : 0 < t := lt_of_le_of_ne htIcc.1 (Ne.symm htne0)
      have ht1 : t < 1 := lt_of_le_of_ne htIcc.2 htne1
      have hIVT : a ∈ phi '' Ioo t 1 := by
        exact intermediate_value_Ioo (le_of_lt ht1) hphi.continuous.continuousOn
          ⟨htneg, h1⟩
      obtain ⟨x, hx, hphix⟩ := hIVT
      have hxIcc : x ∈ Icc (0 : ℝ) 1 :=
        ⟨le_of_lt (lt_trans ht0 hx.1), le_of_lt hx.2⟩
      have hxcross : x ∈ levelCrossingSet phi a := ⟨hxIcc, hphix⟩
      have hxrange : x ∈ Set.range tau := by
        rw [hrange]
        exact hxcross
      obtain ⟨j, hjx⟩ := hxrange
      have htj : t < tau j := by
        rw [hjx]
        exact hx.1
      let S : Finset (Fin M) := Finset.univ.filter (fun k : Fin M => t < tau k)
      have hSne : S.Nonempty := ⟨j, by simp [S, htj]⟩
      let j0 : Fin M := S.min' hSne
      have hj0mem : j0 ∈ S := by
        simpa [j0] using Finset.min'_mem S hSne
      have htj0 : t < tau j0 := by
        have h := (Finset.mem_filter.mp hj0mem).2
        simpa [j0] using h
      have hmin : ∀ k : Fin M, t < tau k → j0 ≤ k := by
        intro k hk
        have hkS : k ∈ S := by
          simp [S, hk]
        exact Finset.min'_le S k hkS
      have hleft : c j0.val < t := by
        rcases Nat.eq_zero_or_pos j0.val with hj0 | hj0pos
        · simpa [c, hj0] using ht0
        · have hprev : j0.val - 1 < M := by omega
          have hcprev : c j0.val = tau ⟨j0.val - 1, hprev⟩ := by
            simpa [c] using gapPoint_eq_of_eq_succ tau
              (by omega : j0.val = (j0.val - 1) + 1) hprev
          rw [hcprev]
          have hnot : ¬ t < tau ⟨j0.val - 1, hprev⟩ := by
            intro hlt
            have hle := hmin (⟨j0.val - 1, hprev⟩ : Fin M) hlt
            have hleval : j0.val ≤ j0.val - 1 := hle
            omega
          have hle : tau ⟨j0.val - 1, hprev⟩ ≤ t := le_of_not_gt hnot
          have hne : tau ⟨j0.val - 1, hprev⟩ ≠ t := by
            intro heq
            have hphit : phi t = a := by
              rw [← heq]
              exact htauS ⟨j0.val - 1, hprev⟩
            linarith
          exact lt_of_le_of_ne hle hne
      have hgapmem : t ∈ Ioo (c j0.val) (c (j0.val + 1)) := by
        constructor
        · exact hleft
        · have hcsucc : c (j0.val + 1) = tau j0 := by
            simpa [c] using gapPoint_succ_of_lt tau j0.is_lt
          rw [hcsucc]
          exact htj0
      have hoddj : Odd j0.val := by
        rcases Nat.even_or_odd j0.val with heven | hodd
        · exfalso
          have hpos := (hgap_parity j0.val (le_of_lt j0.is_lt)).1 heven t hgapmem
          linarith
        · exact hodd
      obtain ⟨i, hi⟩ := hoddj
      have hiN : i < N := by
        have hjM : j0.val < M := j0.is_lt
        omega
      rw [Set.mem_iUnion]
      refine ⟨⟨i, hiN⟩, ?_⟩
      constructor
      · have hl : l ⟨i, hiN⟩ = c j0.val := by
          have hc : c j0.val = tau ⟨j0.val - 1, by omega⟩ := by
            simpa [c] using gapPoint_eq_of_eq_succ tau
              (by omega : j0.val = (j0.val - 1) + 1)
              (by omega : j0.val - 1 < M)
          rw [hc]
          change tau ⟨2 * (i : ℕ), by omega⟩ =
            tau ⟨j0.val - 1, by omega⟩
          congr 1
          apply Fin.ext
          simp only [Fin.val_mk]
          omega
        rw [hl]
        exact hleft
      · have hr : r ⟨i, hiN⟩ = tau j0 := by
          change tau ⟨2 * (i : ℕ) + 1, by omega⟩ = tau j0
          congr 1
          apply Fin.ext
          simp only [Fin.val_mk]
          omega
        rw [hr]
        exact htj0
    · intro ht
      rw [Set.mem_iUnion] at ht
      rcases ht with ⟨i, htmem⟩
      have h2i : 2 * (i : ℕ) < M := by omega
      have h2i1 : 2 * (i : ℕ) + 1 < M := by omega
      have hli : 0 < l i := (hI ⟨2 * (i : ℕ), h2i⟩).1
      have hri : r i < 1 := (hI ⟨2 * (i : ℕ) + 1, h2i1⟩).2
      refine ⟨⟨?_, ?_⟩, hneg_on i t htmem⟩
      · exact le_of_lt (lt_trans hli htmem.1)
      · exact le_of_lt (lt_trans htmem.2 hri)
  exact ⟨N, l, r, hprops, hsep, hcover⟩

end
