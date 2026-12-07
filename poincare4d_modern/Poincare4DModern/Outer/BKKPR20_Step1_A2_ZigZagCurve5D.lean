import Poincare4DModern.Outer.BKKPR20_Step1_A2_Euc4ModelBase5D
import Poincare4DModern.Outer.BKKPR20_Step1_A2_ZigzagObstruction5D

/-!
# W2-A2 — Global Zig-Zag Birth Model & Explicit Monotone Connecting Curves in `ℝ⁵`

Constructs the global pre-reparametrized Morse function `a2RefF0 : Euc5 → ℝ`, its gradient
`a2RefGradF0`, the base `(1, 2)` birth vector field `a2RefVBirth`, and explicit `C^∞`
monotone-`x₀` connecting profiles `a2LinkProfile` between every consecutive odd/even pair
of index-1 critical points.

Combined with `BKKPR20_Step1_A2_Refutation5D` (global tube gluing + spread barrier), this
realizes a complete `BoundedSpreadMorseStructure5D` satisfying `W2No05`, `HasControlledEndPaths5D`,
`W2CollarVertical5D`, and `HasIndex1ZigZagTail5D_A2`, proving `¬ W2OneFourPlanHyp5D`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical RealInnerProductSpace

private abbrev Euc5 := Euc 5

/-! ## Section 1: Smooth Transition Derivative Bound & 1D `C^∞` Inverse Lemmas -/

section A2OneDimSmoothInv

/-- `deriv Real.smoothTransition` is globally bounded on `ℝ` by some `M ≥ 1`. -/
lemma exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M := by
  have hcont : Continuous (fun u : ℝ => |deriv Real.smoothTransition u|) :=
    continuous_abs.comp (continuousOn_univ.mp
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffOn.deriv_of_isOpen (m := (⊤ : ℕ∞))
        isOpen_univ (by simp)).continuousOn))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  refine ⟨max 1 |deriv Real.smoothTransition u₀|, le_max_left _ _, fun u => ?_⟩
  by_cases h0 : u < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds h0) fun t ht =>
        Real.smoothTransition.zero_of_nonpos ht.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · by_cases h1 : 1 < u
    · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h1) fun t ht =>
          Real.smoothTransition.one_of_one_le ht.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_trans zero_le_one (le_max_left _ _)
    · push Not at h0 h1
      exact le_trans (hu₀ ⟨h0, h1⟩) (le_max_right _ _)

/-- 1D `C^∞` inverse on a bounded open interval `(a, b) → (c, d)`. -/
lemma a2_exists_smooth_inv_Ioo {f f' : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Set.Icc a b))
    (hf_cd : ContDiffOn ℝ ∞ f (Set.Ioo a b))
    (hf_d : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x ∧ 0 < f' x)
    (hfa : f a = c) (hfb : f b = d) :
    ∃ g : ℝ → ℝ,
      (∀ y ∈ Set.Ioo c d, g y ∈ Set.Ioo a b) ∧
      (∀ y ∈ Set.Ioo c d, f (g y) = y) ∧
      (∀ x ∈ Set.Ioo a b, g (f x) = x) ∧
      (∀ y ∈ Set.Ioo c d, HasDerivAt g (1 / f' (g y)) y) ∧
      ContDiffOn ℝ ∞ g (Set.Ioo c d) := by
  have hmono_Icc : StrictMonoOn f (Set.Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hf_d x hx).1.deriv]
    exact (hf_d x hx).2
  have hsurj : ∀ y ∈ Set.Ioo c d, ∃ x ∈ Set.Ioo a b, f x = y := by
    intro y hy
    have hmem : y ∈ Set.Ioo (f a) (f b) := by rwa [hfa, hfb]
    exact intermediate_value_Ioo hab.le hcont hmem
  let g : ℝ → ℝ := fun y => if hy : y ∈ Set.Ioo c d then Classical.choose (hsurj y hy) else a
  have hg_mem : ∀ y ∈ Set.Ioo c d, g y ∈ Set.Ioo a b := fun y hy => by
    simp only [g, hy, ↓reduceDIte]; exact (Classical.choose_spec (hsurj y hy)).1
  have hfg : ∀ y ∈ Set.Ioo c d, f (g y) = y := fun y hy => by
    simp only [g, hy, ↓reduceDIte]; exact (Classical.choose_spec (hsurj y hy)).2
  have hgf : ∀ x ∈ Set.Ioo a b, g (f x) = x := fun x hx => by
    have hfx : f x ∈ Set.Ioo c d := by
      rw [← hfa, ← hfb]
      exact ⟨hmono_Icc (Set.left_mem_Icc.mpr hab.le) (Set.Ioo_subset_Icc_self hx) hx.1,
        hmono_Icc (Set.Ioo_subset_Icc_self hx) (Set.right_mem_Icc.mpr hab.le) hx.2⟩
    exact hmono_Icc.injOn (Set.Ioo_subset_Icc_self (hg_mem (f x) hfx))
      (Set.Ioo_subset_Icc_self hx) (hfg (f x) hfx)
  have hloc : ∀ y ∈ Set.Ioo c d, HasDerivAt g (1 / f' (g y)) y ∧ ContDiffAt ℝ ∞ g y := by
    intro y hy
    set x := g y
    have hx : x ∈ Set.Ioo a b := hg_mem y hy
    have hfx : f x = y := hfg y hy
    have hcd_x : ContDiffAt ℝ ∞ f x := hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)
    have hsd : HasStrictDerivAt f (f' x) x :=
      hcd_x.hasStrictDerivAt' (hf_d x hx).1 (by simp)
    have hne : f' x ≠ 0 := (hf_d x hx).2.ne'
    let hsfe := hsd.hasStrictFDerivAt_equiv hne
    let loc := hsfe.localInverse f _ x
    have hloc_cd : ContDiffAt ℝ ∞ loc (f x) :=
      hcd_x.to_localInverse hsfe.hasFDerivAt (by simp)
    have hloc_fx : loc (f x) = x := hsfe.localInverse_apply_image
    have hcont_loc : ContinuousAt loc (f x) := hloc_cd.continuousAt
    have hev : g =ᶠ[𝓝 y] loc := by
      rw [← hfx]
      filter_upwards [isOpen_Ioo.mem_nhds (hfx ▸ hy), hsfe.eventually_right_inverse,
        hcont_loc.eventually (isOpen_Ioo.mem_nhds (hloc_fx ▸ hx))] with z hz_cd hright hloc_ab
      exact hmono_Icc.injOn (Set.Ioo_subset_Icc_self (hg_mem z hz_cd))
        (Set.Ioo_subset_Icc_self hloc_ab) ((hfg z hz_cd).trans hright.symm)
    have hderiv_loc : HasDerivAt loc (1 / f' x) y := by
      rw [← hfx, one_div]
      exact (hsd.to_localInverse hne).hasDerivAt
    exact ⟨hderiv_loc.congr_of_eventuallyEq hev, (hfx ▸ hloc_cd).congr_of_eventuallyEq hev⟩
  exact ⟨g, hg_mem, hfg, hgf, fun y hy => (hloc y hy).1,
    fun y hy => (hloc y hy).2.contDiffWithinAt⟩

/-- 1D `C^∞` inverse from `(a, b)` onto all of `ℝ` when `T → -∞` at `a⁺` and `T → +∞` at `b⁻`. -/
lemma a2_exists_smooth_inv_univ {T T' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hT_cd : ContDiffOn ℝ ∞ T (Set.Ioo a b))
    (hT_d : ∀ x ∈ Set.Ioo a b, HasDerivAt T (T' x) x ∧ 0 < T' x)
    (hbot : Tendsto T (𝓝[>] a) atBot) (htop : Tendsto T (𝓝[<] b) atTop) :
    ∃ φ : ℝ → ℝ,
      (∀ t : ℝ, φ t ∈ Set.Ioo a b) ∧
      (∀ t : ℝ, T (φ t) = t) ∧
      (∀ t : ℝ, HasDerivAt φ (1 / T' (φ t)) t) ∧
      Tendsto φ atBot (𝓝 a) ∧
      Tendsto φ atTop (𝓝 b) := by
  have hmono : StrictMonoOn T (Set.Ioo a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hT_cd.continuousOn fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hT_d x hx).1.deriv]
    exact (hT_d x hx).2
  have hsurj : ∀ t : ℝ, ∃ x ∈ Set.Ioo a b, T x = t := by
    intro t
    have hev_lo : ∀ᶠ x in 𝓝[>] a, T x < t := hbot.eventually (Filter.eventually_lt_atBot t)
    have hev_hi : ∀ᶠ x in 𝓝[<] b, t < T x := htop.eventually (Filter.eventually_gt_atTop t)
    obtain ⟨x₁, hx₁_ab, hx₁_lt⟩ : ∃ x₁ ∈ Set.Ioo a b, T x₁ < t := by
      obtain ⟨x₁, h1, h2⟩ := (hev_lo.and (Ioo_mem_nhdsGT hab)).exists
      exact ⟨x₁, h2, h1⟩
    obtain ⟨x₂, hx₂_ab, hx₂_gt⟩ : ∃ x₂ ∈ Set.Ioo a b, t < T x₂ := by
      obtain ⟨x₂, h1, h2⟩ := (hev_hi.and (Ioo_mem_nhdsLT hab)).exists
      exact ⟨x₂, h2, h1⟩
    have hx₁₂ : x₁ < x₂ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · linarith
      · linarith [hmono hx₂_ab hx₁_ab hgt]
    have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo a b := fun x hx => ⟨lt_of_lt_of_le hx₁_ab.1 hx.1, lt_of_le_of_lt hx.2 hx₂_ab.2⟩
    obtain ⟨x, hx_Ioo, hTx⟩ := intermediate_value_Ioo hx₁₂.le (hT_cd.continuousOn.mono hsub) ⟨hx₁_lt, hx₂_gt⟩
    exact ⟨x, hsub (Set.Ioo_subset_Icc_self hx_Ioo), hTx⟩
  let φ : ℝ → ℝ := fun t => Classical.choose (hsurj t)
  have hφ_mem : ∀ t : ℝ, φ t ∈ Set.Ioo a b := fun t => (Classical.choose_spec (hsurj t)).1
  have hTφ : ∀ t : ℝ, T (φ t) = t := fun t => (Classical.choose_spec (hsurj t)).2
  have hφ_mono : StrictMono φ := fun t₁ t₂ hlt => by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have := congrArg T heq; rw [hTφ, hTφ] at this; linarith
    · have := hmono (hφ_mem t₂) (hφ_mem t₁) hgt; rw [hTφ, hTφ] at this; linarith
  have hφ_bot : Tendsto φ atBot (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let x₀ := min (a + ε / 2) ((a + b) / 2)
    have hx₀ : x₀ ∈ Set.Ioo a b := ⟨lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    refine Filter.eventually_lt_atBot (T x₀) |>.mono fun t ht => ?_
    have hlt : φ t < x₀ := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have := congrArg T heq; rw [hTφ] at this; linarith
      · have := hmono hx₀ (hφ_mem t) hgt; rw [hTφ] at this; linarith
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hφ_mem t).1)]
    linarith [min_le_left (a + ε / 2) ((a + b) / 2)]
  have hφ_top : Tendsto φ atTop (𝓝 b) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let x₀ := max (b - ε / 2) ((a + b) / 2)
    have hx₀ : x₀ ∈ Set.Ioo a b := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
      max_lt (by linarith) (by linarith)⟩
    refine Filter.eventually_gt_atTop (T x₀) |>.mono fun t ht => ?_
    have hgt : x₀ < φ t := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · have := congrArg T heq; rw [hTφ] at this; linarith
      · have := hmono (hφ_mem t) hx₀ hlt'; rw [hTφ] at this; linarith
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hφ_mem t).2)]
    linarith [le_max_left (b - ε / 2) ((a + b) / 2)]
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (1 / T' (φ t)) t := fun t => by
    set x := φ t
    have hx : x ∈ Set.Ioo a b := hφ_mem t
    have hTx : T x = t := hTφ t
    have hcd_x : ContDiffAt ℝ ∞ T x := hT_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)
    have hsd : HasStrictDerivAt T (T' x) x := hcd_x.hasStrictDerivAt' (hT_d x hx).1 (by simp)
    have hne : T' x ≠ 0 := (hT_d x hx).2.ne'
    let hsfe := hsd.hasStrictFDerivAt_equiv hne
    let loc := hsfe.localInverse T _ x
    have hloc_tx : loc (T x) = x := hsfe.localInverse_apply_image
    have hcont_loc : ContinuousAt loc (T x) := (hsd.to_localInverse hne).hasDerivAt.continuousAt
    have hev : φ =ᶠ[𝓝 t] loc := by
      rw [← hTx]
      filter_upwards [hsfe.eventually_right_inverse,
        hcont_loc.eventually (isOpen_Ioo.mem_nhds (hloc_tx ▸ hx))] with z hright hloc_ab
      exact hmono.injOn (hφ_mem z) hloc_ab ((hTφ z).trans hright.symm)
    have hderiv_loc : HasDerivAt loc (1 / T' x) t := by
      rw [← hTx, one_div]
      exact (hsd.to_localInverse hne).hasDerivAt
    exact hderiv_loc.congr_of_eventuallyEq hev
  exact ⟨φ, hφ_mem, hTφ, hφ_d, hφ_bot, hφ_top⟩

end A2OneDimSmoothInv

/-! ## Section 2: Global Parameters, Pre-Reparametrized Function `a2RefF0`, and Base Field `a2RefVBirth` -/

section A2GlobalBirthModel

def a2RefRho : ℝ := 1 / 10

lemma a2RefRho_pos : (0 : ℝ) < a2RefRho := by unfold a2RefRho; norm_num

def a2RefM : ℝ := Classical.choose exists_smoothTransition_deriv_bound

lemma a2RefM_ge_one : (1 : ℝ) ≤ a2RefM :=
  (Classical.choose_spec exists_smoothTransition_deriv_bound).1

lemma a2RefM_bound (u : ℝ) : |deriv Real.smoothTransition u| ≤ a2RefM :=
  (Classical.choose_spec exists_smoothTransition_deriv_bound).2 u

def a2RefDelta : ℝ := a2RefRho ^ 2 / (100 * a2RefM)

lemma a2RefDelta_pos : (0 : ℝ) < a2RefDelta := by
  unfold a2RefDelta; have := a2RefRho_pos; have := a2RefM_ge_one; positivity

lemma a2RefDelta_le : a2RefDelta ≤ 1 / 10000 := by
  unfold a2RefDelta a2RefRho
  have hM : (1 : ℝ) ≤ a2RefM := a2RefM_ge_one
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma a2Ref_small : 8 * a2RefM * a2RefDelta < a2RefRho ^ 2 := by
  unfold a2RefDelta
  have hM : (0 : ℝ) < a2RefM := lt_of_lt_of_le zero_lt_one a2RefM_ge_one
  have hρ : (0 : ℝ) < a2RefRho ^ 2 := sq_pos_of_pos a2RefRho_pos
  have heq : 8 * a2RefM * (a2RefRho ^ 2 / (100 * a2RefM)) = (8 / 100 : ℝ) * a2RefRho ^ 2 := by
    field_simp [hM.ne']
  rw [heq]; linarith

def a2RefC0 : ℝ :=
  a2LocalBirth12Fun a2RefRho a2RefDelta (a2Birth12_p2 a2RefDelta) -
    a2LocalBirth12Fun a2RefRho a2RefDelta (a2Birth12_p1 a2RefDelta)

lemma a2RefC0_bounds : a2RefDelta ≤ a2RefC0 ∧ a2RefC0 ≤ (3 / 2 : ℝ) * a2RefDelta :=
  a2LocalBirth12Fun_gap_bounds a2RefRho_pos a2RefDelta_pos

lemma a2RefC0_pos : (0 : ℝ) < a2RefC0 := lt_of_lt_of_le a2RefDelta_pos a2RefC0_bounds.1

lemma a2RefC0_le : a2RefC0 ≤ 1 / 100 := by
  linarith [a2RefC0_bounds.2, a2RefDelta_le]

def a2RefEps : ℝ := a2RefC0 / 4

lemma a2RefEps_pos : (0 : ℝ) < a2RefEps := by unfold a2RefEps; linarith [a2RefC0_pos]

lemma a2RefEps_le : a2RefEps ≤ 1 / 10000 := by
  unfold a2RefEps; linarith [a2RefC0_bounds.2, a2RefDelta_le]

def a2RefV1 : ℝ := a2LocalBirth12Fun a2RefRho a2RefDelta (a2Birth12_p1 a2RefDelta)

def a2RefCd : ℝ := -a2RefDelta * birthDelta (3 / 4)

lemma a2RefV1_eq : a2RefV1 = 3 * a2RefDelta / 4 - a2RefCd := by
  unfold a2RefV1 a2RefCd a2LocalBirth12Fun a2Birth12_p1
  have hrp : a2Birth12RPerpSq (mkEuc5 0 0 0 0 (3 * a2RefDelta / 4)) = 0 := by simp [a2Birth12RPerpSq]
  have hxs : a2Birth12XShift (mkEuc5 0 0 0 0 (3 * a2RefDelta / 4)) / a2RefDelta = 3 / 4 := by
    simp [a2Birth12XShift]; field_simp [a2RefDelta_pos.ne']
  rw [hrp, birthRadBump_one_of_le a2RefRho_pos (by positivity), one_mul, hxs]
  simp only [mkEuc5_four]; ring

lemma a2RefCd_bounds : 2 * a2RefDelta ≤ a2RefCd ∧ a2RefCd ≤ (7 / 2 : ℝ) * a2RefDelta := by
  unfold a2RefCd
  have hint : ∀ a b : ℝ, IntervalIntegrable birthDerivShift volume a b := fun a b =>
    contDiff_birthDerivShift.continuous.intervalIntegrable a b
  have hle0 : ∀ t ∈ Set.Icc (-1 : ℝ) (3 / 4), -2 ≤ birthDerivShift t ∧ birthDerivShift t ≤ 0 := fun t ht => by
    rw [birthDerivShift, birthBumpOut_zero_of_le_one (by linarith [ht.2]), mul_zero, add_zero]
    exact ⟨by linarith [birthBumpIn_le_one t], by linarith [birthBumpIn_nonneg t]⟩
  have hmid : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), birthDerivShift t = -2 := by
    have heq : EqOn birthDerivShift (fun _ => (-2 : ℝ)) (uIcc (-(1 / 2) : ℝ) (1 / 2)) := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [birthDerivShift, birthBumpOut_zero_of_le_one (by linarith [ht.2]), mul_zero, add_zero,
        birthBumpIn_one_of_mem_Icc ht]; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]; norm_num
  have hhi : birthDelta (3 / 4) ≤ -2 := by
    unfold birthDelta
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (-1) (-(1 / 2))) (hint (-(1 / 2)) (1 / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (-1) (1 / 2)) (hint (1 / 2) (3 / 4))
    have hL : ∫ t in (-1 : ℝ)..(-(1 / 2)), birthDerivShift t ≤ 0 := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
        (hint _ _) ((continuous_const (y := (0 : ℝ))).intervalIntegrable _ _)
        (fun t ht => (hle0 t ⟨ht.1, by linarith [ht.2]⟩).2)
      simpa using h
    have hR : ∫ t in (1 / 2 : ℝ)..(3 / 4), birthDerivShift t ≤ 0 := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
        (hint _ _) ((continuous_const (y := (0 : ℝ))).intervalIntegrable _ _)
        (fun t ht => (hle0 t ⟨by linarith [ht.1], ht.2⟩).2)
      simpa using h
    linarith
  have hlo : -(7 / 2 : ℝ) ≤ birthDelta (3 / 4) := by
    unfold birthDelta
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 3 / 4)
      ((continuous_const (y := (-2 : ℝ))).intervalIntegrable _ _) (hint _ _)
      (fun t ht => (hle0 t ht).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hδ := a2RefDelta_pos
  exact ⟨by nlinarith, by nlinarith⟩

/-- Pre-reparametrized target critical height `h'(n)` of the `n`-th index-1 point. -/
def a2RefH' (n : ℕ) : ℝ :=
  if n % 2 = 0 then
    1 - 5 * a2RefEps * (9 / (10 * ((n / 2 : ℕ) : ℝ) + 100))
  else
    1 - 5 * a2RefEps * (10 / (10 * ((n / 2 : ℕ) : ℝ) + 100))

lemma a2RefH'_even (k : ℕ) :
    a2RefH' (2 * k) = 1 - 5 * a2RefEps * (9 / (10 * (k : ℝ) + 100)) := by
  unfold a2RefH'
  have hm : (2 * k) % 2 = 0 := by omega
  have hd : (2 * k) / 2 = k := by omega
  simp [hm, hd]

lemma a2RefH'_odd (k : ℕ) :
    a2RefH' (2 * k + 1) = 1 - 5 * a2RefEps * (10 / (10 * (k : ℝ) + 100)) := by
  unfold a2RefH'
  have hm : (2 * k + 1) % 2 ≠ 0 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [hm, hd]

lemma a2RefH'_bounds (n : ℕ) :
    1 - a2RefEps / 2 ≤ a2RefH' n ∧ a2RefH' n < 1 := by
  have hε := a2RefEps_pos
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [a2RefH'_even]
    have hden : (100 : ℝ) ≤ 10 * (k : ℝ) + 100 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) < 9 / (10 * (k : ℝ) + 100) := by positivity
    have hle : 9 / (10 * (k : ℝ) + 100) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [a2RefH'_odd]
    have hden : (100 : ℝ) ≤ 10 * (k : ℝ) + 100 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) < 10 / (10 * (k : ℝ) + 100) := by positivity
    have hle : 10 / (10 * (k : ℝ) + 100) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact ⟨by nlinarith, by nlinarith⟩

lemma a2RefH'_odd_lt_even (k : ℕ) :
    a2RefH' (2 * k + 1) < a2RefH' (2 * k) ∧
    a2RefH' (2 * k) - a2RefH' (2 * k + 1) ≤ a2RefEps := by
  rw [a2RefH'_odd, a2RefH'_even]
  have hε := a2RefEps_pos
  have hden : (100 : ℝ) ≤ 10 * (k : ℝ) + 100 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiff : 10 / (10 * (k : ℝ) + 100) - 9 / (10 * (k : ℝ) + 100) = 1 / (10 * (k : ℝ) + 100) := by ring
  have hpos : (0 : ℝ) < 1 / (10 * (k : ℝ) + 100) := by positivity
  have hle : 1 / (10 * (k : ℝ) + 100) ≤ 1 / 100 := by rw [div_le_iff₀ (by linarith)]; linarith
  constructor <;> nlinarith

lemma a2RefH'_odd_lt_even_succ (k : ℕ) :
    a2RefH' (2 * k + 1) < a2RefH' (2 * k + 2) ∧
    a2RefH' (2 * k + 2) - a2RefH' (2 * k + 1) ≤ a2RefEps := by
  have hev : a2RefH' (2 * k + 2) = a2RefH' (2 * (k + 1)) := rfl
  rw [hev, a2RefH'_even, a2RefH'_odd]
  have hε := a2RefEps_pos
  have hd1 : (100 : ℝ) ≤ 10 * (k : ℝ) + 100 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd2 : 10 * ((k + 1 : ℕ) : ℝ) + 100 = 10 * (k : ℝ) + 110 := by push_cast; ring
  rw [hd2]
  have hlt : 9 / (10 * (k : ℝ) + 110) < 10 / (10 * (k : ℝ) + 100) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hle : 10 / (10 * (k : ℝ) + 100) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hnn : (0 : ℝ) ≤ 9 / (10 * (k : ℝ) + 110) := by positivity
  constructor <;> nlinarith

/-- Vertical shift `z_n` placing the `n`-th index-1 critical point at `a2RefH' n`. -/
def a2SiteShift (n : ℕ) : ℝ := a2RefH' n - a2RefV1

lemma a2SiteShift_close_one (n : ℕ) : |a2SiteShift n - 1| ≤ 1 / 1000 := by
  unfold a2SiteShift
  rw [a2RefV1_eq]
  have hH := a2RefH'_bounds n
  have hCd := a2RefCd_bounds
  have hδ := a2RefDelta_pos
  have hδ_le := a2RefDelta_le
  have hε := a2RefEps_pos
  have hε_le := a2RefEps_le
  rw [abs_le]
  constructor <;> linarith

/-- Linear coordinate swap for site `n`: identity for even `n`, swaps coordinates `0` and `1` for odd `n`. -/
def a2SiteRot (n : ℕ) : Euc5 ≃ₗᵢ[ℝ] Euc5 :=
  if n % 2 = 0 then LinearIsometryEquiv.refl ℝ Euc5
  else
    { toLinearEquiv :=
        { toFun := fun z => mkEuc5 (z 1) (z 0) (z 2) (z 3) (z 4)
          invFun := fun z => mkEuc5 (z 1) (z 0) (z 2) (z 3) (z 4)
          map_add' := fun a b => by apply euc5_ext <;> simp
          map_smul' := fun r a => by apply euc5_ext <;> simp
          left_inv := fun z => by apply euc5_ext <;> simp
          right_inv := fun z => by apply euc5_ext <;> simp }
      norm_map' := fun z => by
        have hsq : ‖mkEuc5 (z 1) (z 0) (z 2) (z 3) (z 4)‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, Fin.sum_univ_five]
          simp [mkEuc5]; ring
        change ‖mkEuc5 (z 1) (z 0) (z 2) (z 3) (z 4)‖ = ‖z‖
        nlinarith [norm_nonneg z, norm_nonneg (mkEuc5 (z 1) (z 0) (z 2) (z 3) (z 4))] }

lemma a2SiteRot_invol (n : ℕ) (z : Euc5) : a2SiteRot n (a2SiteRot n z) = z := by
  unfold a2SiteRot
  split_ifs
  · rfl
  · apply euc5_ext <;> simp

lemma a2SiteRot_inner (n : ℕ) (u v : Euc5) : ⟪a2SiteRot n u, a2SiteRot n v⟫ = ⟪u, v⟫ :=
  (a2SiteRot n).inner_map_map u v

lemma a2SiteRot_even {n : ℕ} (he : n % 2 = 0) (z : Euc5) : a2SiteRot n z = z := by
  simp [a2SiteRot, he]

lemma a2SiteRot_odd {n : ℕ} (ho : n % 2 ≠ 0) (z : Euc5) :
    a2SiteRot n z = mkEuc5 (z 1) (z 0) (z 2) (z 3) (z 4) := by
  simp [a2SiteRot, ho]

/-- Local birth coordinates centered at `(2n, 0, 0, 0, a2SiteShift n)`. -/
def a2SiteCoord (n : ℕ) (z : Euc5) : Euc5 :=
  a2SiteRot n (z - mkEuc5 (2 * (n : ℝ)) 0 0 0 (a2SiteShift n))

lemma contDiff_a2SiteCoord (n : ℕ) : ContDiff ℝ ∞ (a2SiteCoord n) :=
  (a2SiteRot n).toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)

lemma hasFDerivAt_a2SiteCoord (n : ℕ) (z : Euc5) :
    HasFDerivAt (a2SiteCoord n) ((a2SiteRot n).toContinuousLinearEquiv : Euc5 →L[ℝ] Euc5) z := by
  have h1 : HasFDerivAt (fun w : Euc5 => w - mkEuc5 (2 * (n : ℝ)) 0 0 0 (a2SiteShift n))
      (ContinuousLinearMap.id ℝ Euc5) z :=
    (hasFDerivAt_id z).sub_const _
  have h2 := (a2SiteRot n).toContinuousLinearEquiv.hasFDerivAt.comp z h1
  exact h2.congr_fderiv (by ext v; simp)

lemma a2SiteCoord_rPerpSq (n : ℕ) (z : Euc5) :
    a2Birth12RPerpSq (a2SiteCoord n z) =
      (z 0 - 2 * (n : ℝ)) ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  unfold a2SiteCoord a2Birth12RPerpSq
  by_cases he : n % 2 = 0
  · rw [a2SiteRot_even he]; simp
  · rw [a2SiteRot_odd he]; simp; ring

lemma a2SiteCoord_four (n : ℕ) (z : Euc5) :
    (a2SiteCoord n z) 4 = z 4 - a2SiteShift n := by
  unfold a2SiteCoord
  by_cases he : n % 2 = 0
  · rw [a2SiteRot_even he]; simp
  · rw [a2SiteRot_odd he]; simp

/-- The `n`-th index-1 critical point `p_n` in global `z`-coordinates. -/
def a2RefP (n : ℕ) : Euc5 :=
  mkEuc5 (2 * (n : ℝ)) 0 0 0 (a2SiteShift n + 3 * a2RefDelta / 4)

/-- The `n`-th index-2 partner critical point `q_n` in global `z`-coordinates. -/
def a2RefQ (n : ℕ) : Euc5 :=
  mkEuc5 (2 * (n : ℝ)) 0 0 0 (a2SiteShift n - 3 * a2RefDelta / 4)

lemma a2SiteCoord_a2RefP (n : ℕ) : a2SiteCoord n (a2RefP n) = a2Birth12_p1 a2RefDelta := by
  unfold a2SiteCoord a2RefP a2Birth12_p1
  by_cases he : n % 2 = 0
  · rw [a2SiteRot_even he]; apply euc5_ext <;> simp
  · rw [a2SiteRot_odd he]; apply euc5_ext <;> simp

lemma a2SiteCoord_a2RefQ (n : ℕ) : a2SiteCoord n (a2RefQ n) = a2Birth12_p2 a2RefDelta := by
  unfold a2SiteCoord a2RefQ a2Birth12_p2
  by_cases he : n % 2 = 0
  · rw [a2SiteRot_even he]; apply euc5_ext <;> simp <;> ring
  · rw [a2SiteRot_odd he]; apply euc5_ext <;> simp <;> ring

/-- Uniqueness of the site `n` when `|z 0 - 2 n| < 1 / 2`. -/
lemma a2Site_unique {z : Euc5} {m n : ℕ}
    (hm : |z 0 - 2 * (m : ℝ)| < 1 / 2) (hn : |z 0 - 2 * (n : ℝ)| < 1 / 2) : m = n := by
  have h1 := abs_lt.mp hm
  have h2 := abs_lt.mp hn
  have hdiff : |(m : ℝ) - (n : ℝ)| < 1 / 2 := by
    rw [abs_lt]; constructor <;> linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    linarith [(abs_lt.mp hdiff).1]
  · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    linarith [(abs_lt.mp hdiff).2]

/-- Global pre-reparametrized Morse function `F_0 : Euc5 → ℝ` placing one `(1, 2)` birth pair
at every integer site `(2n, 0, 0, 0, a2SiteShift n)`. -/
def a2RefF0 (z : Euc5) : ℝ :=
  if h : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 2 then
    let n := Classical.choose h
    a2SiteShift n + a2LocalBirth12Fun a2RefRho a2RefDelta (a2SiteCoord n z)
  else z 4

/-- Global Euclidean gradient of `a2RefF0`. -/
def a2RefGradF0 (z : Euc5) : Euc5 :=
  if h : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 2 then
    let n := Classical.choose h
    a2SiteRot n (a2GradLocalBirth12Fun a2RefRho a2RefDelta (a2SiteCoord n z))
  else mkEuc5 0 0 0 0 1

/-- Global base birth vector field `V_birth : Euc5 → Euc5` (before gluing connecting tubes). -/
def a2RefVBirth (z : Euc5) : Euc5 :=
  if h : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 2 then
    let n := Classical.choose h
    a2SiteRot n (a2Birth12BlendedVF a2RefRho a2RefDelta (a2SiteCoord n z))
  else mkEuc5 0 0 0 0 6

lemma a2RefF0_eq_at_site {z : Euc5} {n : ℕ} (hn : |z 0 - 2 * (n : ℝ)| < 1 / 2) :
    a2RefF0 z = a2SiteShift n + a2LocalBirth12Fun a2RefRho a2RefDelta (a2SiteCoord n z) := by
  have hex : ∃ m : ℕ, |z 0 - 2 * (m : ℝ)| < 1 / 2 := ⟨n, hn⟩
  unfold a2RefF0
  rw [dif_pos hex]
  have heq : Classical.choose hex = n := a2Site_unique (Classical.choose_spec hex) hn
  rw [heq]

lemma a2RefGradF0_eq_at_site {z : Euc5} {n : ℕ} (hn : |z 0 - 2 * (n : ℝ)| < 1 / 2) :
    a2RefGradF0 z = a2SiteRot n (a2GradLocalBirth12Fun a2RefRho a2RefDelta (a2SiteCoord n z)) := by
  have hex : ∃ m : ℕ, |z 0 - 2 * (m : ℝ)| < 1 / 2 := ⟨n, hn⟩
  unfold a2RefGradF0
  rw [dif_pos hex]
  have heq : Classical.choose hex = n := a2Site_unique (Classical.choose_spec hex) hn
  rw [heq]

lemma a2RefVBirth_eq_at_site {z : Euc5} {n : ℕ} (hn : |z 0 - 2 * (n : ℝ)| < 1 / 2) :
    a2RefVBirth z = a2SiteRot n (a2Birth12BlendedVF a2RefRho a2RefDelta (a2SiteCoord n z)) := by
  have hex : ∃ m : ℕ, |z 0 - 2 * (m : ℝ)| < 1 / 2 := ⟨n, hn⟩
  unfold a2RefVBirth
  rw [dif_pos hex]
  have heq : Classical.choose hex = n := a2Site_unique (Classical.choose_spec hex) hn
  rw [heq]

lemma a2RefF0_eq_z4_of_out {z : Euc5}
    (hz : (∀ n : ℕ, a2RefRho ≤ |z 0 - 2 * (n : ℝ)|) ∨ z 4 ≤ 1 / 2 ∨ 3 / 2 ≤ z 4) :
    a2RefF0 z = z 4 := by
  by_cases hex : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 2
  · obtain ⟨n, hn⟩ := hex
    rw [a2RefF0_eq_at_site hn]
    have hout : a2RefRho ^ 2 ≤ a2Birth12RPerpSq (a2SiteCoord n z) ∨
        a2RefRho ^ 2 + 2 * a2RefDelta ≤ |(a2SiteCoord n z) 4| := by
      rcases hz with hhor | hlo | hhi
      · left
        rw [a2SiteCoord_rPerpSq]
        have hge := hhor n
        have hsq : a2RefRho ^ 2 ≤ (z 0 - 2 * (n : ℝ)) ^ 2 := by
          rcases le_abs.mp hge with h | h <;> nlinarith [a2RefRho_pos]
        nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
      · right
        rw [a2SiteCoord_four]
        have hs := (abs_le.mp (a2SiteShift_close_one n)).1
        have hρ : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
        have hδ := a2RefDelta_le
        rw [abs_of_neg (by linarith)]; linarith
      · right
        rw [a2SiteCoord_four]
        have hs := (abs_le.mp (a2SiteShift_close_one n)).2
        have hρ : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
        have hδ := a2RefDelta_le
        rw [abs_of_pos (by linarith)]; linarith
    rw [a2LocalBirth12Fun_eq_proj4_of_out a2RefRho_pos a2RefDelta_pos hout, a2SiteCoord_four]
    ring
  · unfold a2RefF0; rw [dif_neg hex]

lemma a2RefVBirth_eq_six_e4_of_out {z : Euc5}
    (hz : (∀ n : ℕ, a2RefRho < |z 0 - 2 * (n : ℝ)|) ∨
      1 / 4 < z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ∨ z 4 ≤ 1 / 2 ∨ 3 / 2 ≤ z 4) :
    a2RefVBirth z = mkEuc5 0 0 0 0 6 := by
  by_cases hex : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 2
  · obtain ⟨n, hn⟩ := hex
    rw [a2RefVBirth_eq_at_site hn]
    have hout : a2RefRho ^ 2 < a2Birth12RPerpSq (a2SiteCoord n z) ∨
        2 * (a2RefRho ^ 2 + 2 * a2RefDelta) < |(a2SiteCoord n z) 4| := by
      rcases hz with hhor | htrans | hlo | hhi
      · left
        rw [a2SiteCoord_rPerpSq]
        have hgt := hhor n
        have hsq : a2RefRho ^ 2 < (z 0 - 2 * (n : ℝ)) ^ 2 := by
          rcases lt_abs.mp hgt with h | h <;> nlinarith [a2RefRho_pos]
        nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
      · left
        rw [a2SiteCoord_rPerpSq]
        have hρ : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
        nlinarith [sq_nonneg (z 0 - 2 * (n : ℝ))]
      · right
        rw [a2SiteCoord_four]
        have hs := (abs_le.mp (a2SiteShift_close_one n)).1
        have hρ : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
        have hδ := a2RefDelta_le
        rw [abs_of_neg (by linarith)]; linarith
      · right
        rw [a2SiteCoord_four]
        have hs := (abs_le.mp (a2SiteShift_close_one n)).2
        have hρ : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
        have hδ := a2RefDelta_le
        rw [abs_of_pos (by linarith)]; linarith
    rw [a2Birth12BlendedVF_eq_six_e4_of_out a2RefRho_pos a2RefDelta_pos hout]
    by_cases he : n % 2 = 0
    · rw [a2SiteRot_even he]
    · rw [a2SiteRot_odd he]; apply euc5_ext <;> simp
  · unfold a2RefVBirth; rw [dif_neg hex]

/-- Open neighborhood around any `z` outside all sites where `|w 0 - 2n| > 1/5` for all `n`. -/
lemma a2Ref_out_nhds {z : Euc5} (hz : ∀ n : ℕ, 1 / 4 ≤ |z 0 - 2 * (n : ℝ)|) :
    ∀ᶠ w in 𝓝 z, ∀ n : ℕ, a2RefRho < |w 0 - 2 * (n : ℝ)| := by
  have hopen : IsOpen {w : Euc5 | |w 0 - z 0| < 1 / 10} :=
    isOpen_lt (continuous_abs.comp (((EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous).sub continuous_const))
      continuous_const
  refine Filter.eventually_of_mem (hopen.mem_nhds (by simp)) fun w hw n => ?_
  have h1 := hz n
  have h2 : |w 0 - z 0| < 1 / 10 := hw
  have htri : |z 0 - 2 * (n : ℝ)| ≤ |w 0 - z 0| + |w 0 - 2 * (n : ℝ)| := by
    have heq : z 0 - 2 * (n : ℝ) = -(w 0 - z 0) + (w 0 - 2 * (n : ℝ)) := by ring
    calc |z 0 - 2 * (n : ℝ)| = |-(w 0 - z 0) + (w 0 - 2 * (n : ℝ))| := by rw [heq]
      _ ≤ |-(w 0 - z 0)| + |w 0 - 2 * (n : ℝ)| := abs_add_le _ _
      _ = |w 0 - z 0| + |w 0 - 2 * (n : ℝ)| := by rw [abs_neg]
  unfold a2RefRho; linarith

lemma contDiff_a2RefF0 : ContDiff ℝ ∞ a2RefF0 := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hex : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 4
  · obtain ⟨n, hn⟩ := hex
    have hopen : IsOpen {w : Euc5 | |w 0 - 2 * (n : ℝ)| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp (((EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous).sub continuous_const))
        continuous_const
    have hev : a2RefF0 =ᶠ[𝓝 z] fun w =>
        a2SiteShift n + a2LocalBirth12Fun a2RefRho a2RefDelta (a2SiteCoord n w) :=
      Filter.eventually_of_mem (hopen.mem_nhds (by change |z 0 - 2 * (n : ℝ)| < 1 / 2; linarith))
        fun w hw => a2RefF0_eq_at_site hw
    exact (contDiff_const.add ((contDiff_a2LocalBirth12Fun a2RefRho a2RefDelta).comp
      (contDiff_a2SiteCoord n))).contDiffAt.congr_of_eventuallyEq hev
  · push Not at hex
    have hev : a2RefF0 =ᶠ[𝓝 z] fun w => w 4 :=
      (a2Ref_out_nhds hex).mono fun w hw => a2RefF0_eq_z4_of_out (Or.inl fun n => (hw n).le)
    exact (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt.congr_of_eventuallyEq hev

lemma contDiff_a2RefGradF0 : ContDiff ℝ ∞ a2RefGradF0 := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hex : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 4
  · obtain ⟨n, hn⟩ := hex
    have hopen : IsOpen {w : Euc5 | |w 0 - 2 * (n : ℝ)| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp (((EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous).sub continuous_const))
        continuous_const
    have hev : a2RefGradF0 =ᶠ[𝓝 z] fun w =>
        a2SiteRot n (a2GradLocalBirth12Fun a2RefRho a2RefDelta (a2SiteCoord n w)) :=
      Filter.eventually_of_mem (hopen.mem_nhds (by change |z 0 - 2 * (n : ℝ)| < 1 / 2; linarith))
        fun w hw => a2RefGradF0_eq_at_site hw
    exact ((a2SiteRot n).toContinuousLinearEquiv.contDiff.comp
      ((contDiff_a2GradLocalBirth12Fun a2RefRho a2RefDelta_pos).comp
        (contDiff_a2SiteCoord n))).contDiffAt.congr_of_eventuallyEq hev
  · push Not at hex
    have hev : a2RefGradF0 =ᶠ[𝓝 z] fun _ => mkEuc5 0 0 0 0 1 :=
      (a2Ref_out_nhds hex).mono fun w hw => by
        by_cases h' : ∃ n : ℕ, |w 0 - 2 * (n : ℝ)| < 1 / 2
        · obtain ⟨n, hn⟩ := h'
          rw [a2RefGradF0_eq_at_site hn]
          have hout : a2RefRho ^ 2 < a2Birth12RPerpSq (a2SiteCoord n w) := by
            rw [a2SiteCoord_rPerpSq]
            have hsq : a2RefRho ^ 2 < (w 0 - 2 * (n : ℝ)) ^ 2 :=
              sq_lt_sq.mpr (by rw [abs_of_pos a2RefRho_pos]; exact hw n)
            nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
          rw [a2GradLocalBirth12Fun_eq_e4_of_out a2RefRho_pos a2RefDelta_pos (Or.inl hout)]
          by_cases he : n % 2 = 0
          · rw [a2SiteRot_even he]
          · rw [a2SiteRot_odd he]; apply euc5_ext <;> simp
        · unfold a2RefGradF0; rw [dif_neg h']
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma contDiff_a2RefVBirth : ContDiff ℝ ∞ a2RefVBirth := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hex : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 4
  · obtain ⟨n, hn⟩ := hex
    have hopen : IsOpen {w : Euc5 | |w 0 - 2 * (n : ℝ)| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp (((EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous).sub continuous_const))
        continuous_const
    have hev : a2RefVBirth =ᶠ[𝓝 z] fun w =>
        a2SiteRot n (a2Birth12BlendedVF a2RefRho a2RefDelta (a2SiteCoord n w)) :=
      Filter.eventually_of_mem (hopen.mem_nhds (by change |z 0 - 2 * (n : ℝ)| < 1 / 2; linarith))
        fun w hw => a2RefVBirth_eq_at_site hw
    exact ((a2SiteRot n).toContinuousLinearEquiv.contDiff.comp
      ((contDiff_a2Birth12BlendedVF a2RefRho a2RefDelta_pos).comp
        (contDiff_a2SiteCoord n))).contDiffAt.congr_of_eventuallyEq hev
  · push Not at hex
    have hev : a2RefVBirth =ᶠ[𝓝 z] fun _ => mkEuc5 0 0 0 0 6 :=
      (a2Ref_out_nhds hex).mono fun w hw => a2RefVBirth_eq_six_e4_of_out (Or.inl hw)
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma hasFDerivAt_a2RefF0 (z : Euc5) :
    HasFDerivAt a2RefF0 (innerSL ℝ (a2RefGradF0 z)) z := by
  by_cases hex : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 4
  · obtain ⟨n, hn⟩ := hex
    have hn' : |z 0 - 2 * (n : ℝ)| < 1 / 2 := by linarith
    have hopen : IsOpen {w : Euc5 | |w 0 - 2 * (n : ℝ)| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp (((EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous).sub continuous_const))
        continuous_const
    have hev : a2RefF0 =ᶠ[𝓝 z] fun w =>
        a2SiteShift n + a2LocalBirth12Fun a2RefRho a2RefDelta (a2SiteCoord n w) :=
      Filter.eventually_of_mem (hopen.mem_nhds hn') fun w hw => a2RefF0_eq_at_site hw
    have hcomp := ((hasFDerivAt_a2LocalBirth12Fun a2RefRho a2RefDelta_pos (a2SiteCoord n z)).comp z
      (hasFDerivAt_a2SiteCoord n z)).const_add (a2SiteShift n)
    refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_
    rw [a2RefGradF0_eq_at_site hn']
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [← a2SiteRot_inner n (a2SiteRot n _) v, a2SiteRot_invol]; rfl
  · push Not at hex
    have hev : a2RefF0 =ᶠ[𝓝 z] fun w => w 4 :=
      (a2Ref_out_nhds hex).mono fun w hw => a2RefF0_eq_z4_of_out (Or.inl fun n => (hw n).le)
    have hgrad : a2RefGradF0 z = mkEuc5 0 0 0 0 1 := by
      by_cases h' : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 2
      · obtain ⟨n, hn⟩ := h'
        rw [a2RefGradF0_eq_at_site hn]
        have hout : a2RefRho ^ 2 < a2Birth12RPerpSq (a2SiteCoord n z) := by
          rw [a2SiteCoord_rPerpSq]
          have hge := hex n
          have hρ : a2RefRho = 1 / 10 := rfl
          have hsq : a2RefRho ^ 2 < (z 0 - 2 * (n : ℝ)) ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos a2RefRho_pos]; linarith)
          nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
        rw [a2GradLocalBirth12Fun_eq_e4_of_out a2RefRho_pos a2RefDelta_pos (Or.inl hout)]
        by_cases he : n % 2 = 0
        · rw [a2SiteRot_even he]
        · rw [a2SiteRot_odd he]; apply euc5_ext <;> simp
      · unfold a2RefGradF0; rw [dif_neg h']
    refine ((EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ).hasFDerivAt.congr_of_eventuallyEq hev).congr_fderiv ?_
    rw [hgrad]; ext v
    simp [innerSL_apply_apply, inner_euc5, EuclideanSpace.proj]

lemma a2RefF0_critical_iff (z : Euc5) :
    a2RefGradF0 z = 0 ↔ ∃ n : ℕ, z = a2RefP n ∨ z = a2RefQ n := by
  constructor
  · intro hg0
    by_cases hex : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 2
    · obtain ⟨n, hn⟩ := hex
      rw [a2RefGradF0_eq_at_site hn] at hg0
      have hloc0 : a2GradLocalBirth12Fun a2RefRho a2RefDelta (a2SiteCoord n z) = 0 := by
        have := congrArg (a2SiteRot n) hg0
        rwa [a2SiteRot_invol, map_zero] at this
      have hfd0 : fderiv ℝ (a2LocalBirth12Fun a2RefRho a2RefDelta) (a2SiteCoord n z) = 0 := by
        rw [(hasFDerivAt_a2LocalBirth12Fun a2RefRho a2RefDelta_pos _).fderiv, hloc0, map_zero]
      rcases (a2LocalBirth12Fun_critical_iff a2RefRho_pos a2RefDelta_pos a2RefM_bound a2Ref_small _).mp hfd0
        with h1 | h2
      · refine ⟨n, Or.inl ?_⟩
        rw [← a2SiteCoord_a2RefP n] at h1
        have := congrArg (a2SiteRot n) h1
        simp only [a2SiteCoord, a2SiteRot_invol] at this
        exact sub_left_inj.mp this
      · refine ⟨n, Or.inr ?_⟩
        rw [← a2SiteCoord_a2RefQ n] at h2
        have := congrArg (a2SiteRot n) h2
        simp only [a2SiteCoord, a2SiteRot_invol] at this
        exact sub_left_inj.mp this
    · unfold a2RefGradF0 at hg0; rw [dif_neg hex] at hg0
      have := congrArg (fun v : Euc5 => v 4) hg0
      simp at this
  · rintro ⟨n, rfl | rfl⟩
    · have hn : |(a2RefP n) 0 - 2 * (n : ℝ)| < 1 / 2 := by simp [a2RefP]
      rw [a2RefGradF0_eq_at_site hn, a2SiteCoord_a2RefP]
      have hfd0 := (a2LocalBirth12Fun_critical_iff a2RefRho_pos a2RefDelta_pos a2RefM_bound a2Ref_small
        (a2Birth12_p1 a2RefDelta)).mpr (Or.inl rfl)
      rw [(hasFDerivAt_a2LocalBirth12Fun a2RefRho a2RefDelta_pos _).fderiv] at hfd0
      have hloc0 : a2GradLocalBirth12Fun a2RefRho a2RefDelta (a2Birth12_p1 a2RefDelta) = 0 :=
        (InnerProductSpace.toDual ℝ Euc5).injective (by rw [map_zero]; exact hfd0)
      rw [hloc0, map_zero]
    · have hn : |(a2RefQ n) 0 - 2 * (n : ℝ)| < 1 / 2 := by simp [a2RefQ]
      rw [a2RefGradF0_eq_at_site hn, a2SiteCoord_a2RefQ]
      have hfd0 := (a2LocalBirth12Fun_critical_iff a2RefRho_pos a2RefDelta_pos a2RefM_bound a2Ref_small
        (a2Birth12_p2 a2RefDelta)).mpr (Or.inr rfl)
      rw [(hasFDerivAt_a2LocalBirth12Fun a2RefRho a2RefDelta_pos _).fderiv] at hfd0
      have hloc0 : a2GradLocalBirth12Fun a2RefRho a2RefDelta (a2Birth12_p2 a2RefDelta) = 0 :=
        (InnerProductSpace.toDual ℝ Euc5).injective (by rw [map_zero]; exact hfd0)
      rw [hloc0, map_zero]

lemma a2RefF0_at_P (n : ℕ) : a2RefF0 (a2RefP n) = a2RefH' n := by
  have hn : |(a2RefP n) 0 - 2 * (n : ℝ)| < 1 / 2 := by simp [a2RefP]
  rw [a2RefF0_eq_at_site hn, a2SiteCoord_a2RefP]
  unfold a2SiteShift a2RefV1; ring

lemma a2RefF0_at_Q (n : ℕ) : a2RefF0 (a2RefQ n) = a2RefH' n + a2RefC0 := by
  have hn : |(a2RefQ n) 0 - 2 * (n : ℝ)| < 1 / 2 := by simp [a2RefQ]
  rw [a2RefF0_eq_at_site hn, a2SiteCoord_a2RefQ]
  unfold a2SiteShift a2RefC0 a2RefV1; ring

lemma a2RefVBirth_inner_nonneg (z : Euc5) :
    0 ≤ ⟪a2RefGradF0 z, a2RefVBirth z⟫ ∧
    (0 < ⟪a2RefGradF0 z, a2RefVBirth z⟫ ↔ ∀ n : ℕ, z ≠ a2RefP n ∧ z ≠ a2RefQ n) := by
  by_cases hex : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 2
  · obtain ⟨n, hn⟩ := hex
    rw [a2RefGradF0_eq_at_site hn, a2RefVBirth_eq_at_site hn, a2SiteRot_inner]
    have hloc := a2Birth12BlendedVF_inner_nonneg a2RefRho_pos a2RefDelta_pos a2RefM_bound a2Ref_small
      (a2SiteCoord n z)
    refine ⟨hloc.1, hloc.2.trans ⟨fun hne m => ?_, fun hall => ?_⟩⟩
    · constructor <;> intro heq <;> subst heq
      · have hmn : m = n := a2Site_unique (by simp [a2RefP]) hn
        subst hmn; exact hne.1 (a2SiteCoord_a2RefP m)
      · have hmn : m = n := a2Site_unique (by simp [a2RefQ]) hn
        subst hmn; exact hne.2 (a2SiteCoord_a2RefQ m)
    · constructor <;> intro heq
      · rw [← a2SiteCoord_a2RefP n] at heq
        have := congrArg (a2SiteRot n) heq
        simp only [a2SiteCoord, a2SiteRot_invol] at this
        exact (hall n).1 (sub_left_inj.mp this)
      · rw [← a2SiteCoord_a2RefQ n] at heq
        have := congrArg (a2SiteRot n) heq
        simp only [a2SiteCoord, a2SiteRot_invol] at this
        exact (hall n).2 (sub_left_inj.mp this)
  · unfold a2RefGradF0 a2RefVBirth
    rw [dif_neg hex, dif_neg hex, inner_euc5]
    simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    refine ⟨by norm_num, ⟨fun _ n => ?_, fun _ => by norm_num⟩⟩
    constructor <;> intro heq <;> subst heq
    · exact hex ⟨n, by simp [a2RefP]⟩
    · exact hex ⟨n, by simp [a2RefQ]⟩

end A2GlobalBirthModel

/-! ## Section 3: Explicit `C^∞` Monotone Link Profile `a2LinkProfile` -/

section A2LinkProfile

/-- Auxiliary smooth slope `g(t)` for building the quadratic-turn height function `h(p) = p - u₀(p)²`. -/
private def a2ProfG (Δ t : ℝ) : ℝ :=
  let r₀ := Δ / 16
  ((1 - Δ) / 2) * Real.smoothTransition ((t - r₀ ^ 2) / r₀ ^ 2) / Real.sqrt (t + r₀ ^ 2)

private lemma contDiff_a2ProfG {Δ : ℝ} (hΔ : 0 < Δ) : ContDiff ℝ ∞ (a2ProfG Δ) := by
  set r₀ := Δ / 16
  have hr₀ : 0 < r₀ := by positivity
  have hr₀2 : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < r₀ ^ 2
  · have hev : a2ProfG Δ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s hs => by
        unfold a2ProfG; dsimp only
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by change s - r₀ ^ 2 ≤ 0; linarith [show s < r₀ ^ 2 from hs]) hr₀2.le),
          mul_zero, zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at ht
    have hnum : ContDiffAt ℝ ∞ (fun s : ℝ => ((1 - Δ) / 2) * Real.smoothTransition ((s - r₀ ^ 2) / r₀ ^ 2)) t :=
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))).contDiffAt
    have hden : ContDiffAt ℝ ∞ (fun s : ℝ => Real.sqrt (s + r₀ ^ 2)) t :=
      ((contDiff_id.add contDiff_const).contDiffAt).sqrt (by change t + r₀ ^ 2 ≠ 0; linarith)
    exact hnum.div hden (Real.sqrt_pos.mpr (by change 0 < t + r₀ ^ 2; linarith)).ne'

private def a2ProfU0 (Δ p : ℝ) : ℝ := ∫ t in (0 : ℝ)..p, a2ProfG Δ t

private def a2ProfH (Δ p : ℝ) : ℝ := p - a2ProfU0 Δ p ^ 2

private lemma contDiff_a2ProfU0 {Δ : ℝ} (hΔ : 0 < Δ) : ContDiff ℝ ∞ (a2ProfU0 Δ) := by
  have hhd : ∀ p : ℝ, HasDerivAt (a2ProfU0 Δ) (a2ProfG Δ p) p := fun p =>
    intervalIntegral.integral_hasDerivAt_right
      ((contDiff_a2ProfG hΔ).continuous.intervalIntegrable 0 p)
      ((contDiff_a2ProfG hΔ).continuous.stronglyMeasurableAtFilter volume (𝓝 p))
      (contDiff_a2ProfG hΔ).continuous.continuousAt
  exact contDiff_infty.mpr fun n => by
    induction n with
    | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p => (hhd p).continuousAt)
    | succ m _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun p => (hhd p).differentiableAt, by simp, ?_⟩
      have hEq : deriv (a2ProfU0 Δ) = a2ProfG Δ := funext fun p => (hhd p).deriv
      rw [hEq]
      exact (contDiff_a2ProfG hΔ).of_le (by simp)

private lemma contDiff_a2ProfH {Δ : ℝ} (hΔ : 0 < Δ) : ContDiff ℝ ∞ (a2ProfH Δ) :=
  contDiff_id.sub ((contDiff_a2ProfU0 hΔ).pow 2)

private lemma a2ProfU0_properties {Δ : ℝ} (hΔ : 0 < Δ) (hΔ_le : Δ ≤ 1 / 10000) :
    let r₀ := Δ / 16
    (∀ p ∈ Set.Icc (0 : ℝ) (r₀ ^ 2), a2ProfU0 Δ p = 0 ∧ a2ProfH Δ p = p) ∧
    (∀ p ≥ 0, 0 ≤ a2ProfU0 Δ p ∧
      HasDerivAt (a2ProfH Δ) (1 - 2 * a2ProfU0 Δ p * a2ProfG Δ p) p ∧
      Δ ≤ 1 - 2 * a2ProfU0 Δ p * a2ProfG Δ p ∧
      1 - 2 * a2ProfU0 Δ p * a2ProfG Δ p ≤ 1) ∧
    (∀ p ∈ Set.Icc (1 / 1000 : ℝ) (1 / 20), (1 / 100 : ℝ) < a2ProfU0 Δ p) ∧
    a2ProfH Δ (1 / 25) < Δ / 4 := by
  intro r₀
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀2 : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
  have hg_cd := contDiff_a2ProfG hΔ
  have hhd_u0 : ∀ p : ℝ, HasDerivAt (a2ProfU0 Δ) (a2ProfG Δ p) p := fun p =>
    intervalIntegral.integral_hasDerivAt_right
      (hg_cd.continuous.intervalIntegrable 0 p)
      (hg_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 p))
      hg_cd.continuous.continuousAt
  have hg_bounds : ∀ t ≥ 0, 0 ≤ a2ProfG Δ t ∧ a2ProfG Δ t ≤ ((1 - Δ) / 2) / Real.sqrt (t + r₀ ^ 2) := fun t ht => by
    unfold a2ProfG; dsimp only
    have hst := Real.smoothTransition.nonneg ((t - r₀ ^ 2) / r₀ ^ 2)
    have hst1 := Real.smoothTransition.le_one ((t - r₀ ^ 2) / r₀ ^ 2)
    have hsq : 0 < Real.sqrt (t + r₀ ^ 2) := Real.sqrt_pos.mpr (by linarith)
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) hst) hsq.le
    · exact div_le_div_of_nonneg_right (by nlinarith) hsq.le
  have hsqrt_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ t in a..b, ((1 - Δ) / 2) / Real.sqrt (t + r₀ ^ 2) =
        (1 - Δ) * (Real.sqrt (b + r₀ ^ 2) - Real.sqrt (a + r₀ ^ 2)) := by
    intro a b ha hab
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => (1 - Δ) * Real.sqrt (s + r₀ ^ 2))
          (((1 - Δ) / 2) / Real.sqrt (t + r₀ ^ 2)) t := fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      have hpos : t + r₀ ^ 2 ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ => s + r₀ ^ 2) 1 t := by simpa using (hasDerivAt_id t).add_const (r₀ ^ 2)
      have h2 := (h1.sqrt hpos).const_mul (1 - Δ)
      refine h2.congr_deriv ?_; ring
    have hint : IntervalIntegrable (fun t : ℝ => ((1 - Δ) / 2) / Real.sqrt (t + r₀ ^ 2)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.div
        ((continuousOn_id.add continuousOn_const).sqrt)
        (fun t ht => (Real.sqrt_pos.mpr (by linarith [ht.1])).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring
  have hpart1 : ∀ p ∈ Set.Icc (0 : ℝ) (r₀ ^ 2), a2ProfU0 Δ p = 0 ∧ a2ProfH Δ p = p := fun p hp => by
    have hu : a2ProfU0 Δ p = 0 := by
      unfold a2ProfU0
      have heq : EqOn (a2ProfG Δ) (fun _ => (0 : ℝ)) (uIcc 0 p) := fun t ht => by
        rw [Set.uIcc_of_le hp.1] at ht
        unfold a2ProfG; dsimp only
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by change t - r₀ ^ 2 ≤ 0; linarith [ht.2, hp.2]) hr₀2.le), mul_zero, zero_div]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    exact ⟨hu, by unfold a2ProfH; rw [hu]; ring⟩
  have hpart2 : ∀ p ≥ 0, 0 ≤ a2ProfU0 Δ p ∧
      HasDerivAt (a2ProfH Δ) (1 - 2 * a2ProfU0 Δ p * a2ProfG Δ p) p ∧
      Δ ≤ 1 - 2 * a2ProfU0 Δ p * a2ProfG Δ p ∧
      1 - 2 * a2ProfU0 Δ p * a2ProfG Δ p ≤ 1 := fun p hp => by
    have hu_nn : 0 ≤ a2ProfU0 Δ p :=
      intervalIntegral.integral_nonneg hp fun t ht => (hg_bounds t ht.1).1
    have hu_ub : a2ProfU0 Δ p ≤ (1 - Δ) * Real.sqrt (p + r₀ ^ 2) := by
      have hint_ub : IntervalIntegrable (fun t : ℝ => ((1 - Δ) / 2) / Real.sqrt (t + r₀ ^ 2)) volume 0 p := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hp]
        exact continuousOn_const.div ((continuousOn_id.add continuousOn_const).sqrt)
          (fun t ht => (Real.sqrt_pos.mpr (by linarith [ht.1])).ne')
      have hle := intervalIntegral.integral_mono_on (μ := volume) hp
        (hg_cd.continuous.intervalIntegrable 0 p) hint_ub (fun t ht => (hg_bounds t ht.1).2)
      rw [hsqrt_int 0 p le_rfl hp] at hle
      change a2ProfU0 Δ p ≤ (1 - Δ) * (Real.sqrt (p + r₀ ^ 2) - Real.sqrt (0 + r₀ ^ 2)) at hle
      have hsq0 : 0 ≤ Real.sqrt (0 + r₀ ^ 2) := Real.sqrt_nonneg _
      nlinarith
    have hhd_h : HasDerivAt (a2ProfH Δ) (1 - 2 * a2ProfU0 Δ p * a2ProfG Δ p) p := by
      have hsq := (hhd_u0 p).pow 2
      have hsub := (hasDerivAt_id p).sub hsq
      refine hsub.congr_deriv ?_; ring
    have hg_p := hg_bounds p hp
    have hsq_pos : 0 < Real.sqrt (p + r₀ ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hprod : 2 * a2ProfU0 Δ p * a2ProfG Δ p ≤ (1 - Δ) ^ 2 := by
      calc 2 * a2ProfU0 Δ p * a2ProfG Δ p
          ≤ 2 * ((1 - Δ) * Real.sqrt (p + r₀ ^ 2)) * (((1 - Δ) / 2) / Real.sqrt (p + r₀ ^ 2)) := by
            have h1 := mul_le_mul_of_nonneg_left hu_ub (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul h1 hg_p.2 hg_p.1
              (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (Real.sqrt_nonneg _)))
        _ = (1 - Δ) ^ 2 := by field_simp [hsq_pos.ne']
    exact ⟨hu_nn, hhd_h, by nlinarith, by nlinarith [hg_p.1]⟩
  have hu_lb : ∀ p : ℝ, 2 * r₀ ^ 2 ≤ p →
      (1 - Δ) * (Real.sqrt (p + r₀ ^ 2) - Real.sqrt (3 * r₀ ^ 2)) ≤ a2ProfU0 Δ p := fun p hp => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_cd.continuous.intervalIntegrable (μ := volume) 0 (2 * r₀ ^ 2))
      (hg_cd.continuous.intervalIntegrable (μ := volume) (2 * r₀ ^ 2) p)
    have h1_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * r₀ ^ 2), a2ProfG Δ t :=
      intervalIntegral.integral_nonneg (by positivity) fun t ht => (hg_bounds t ht.1).1
    have heq2 : EqOn (a2ProfG Δ) (fun t => ((1 - Δ) / 2) / Real.sqrt (t + r₀ ^ 2))
        (uIcc (2 * r₀ ^ 2) p) := fun t ht => by
      rw [Set.uIcc_of_le hp] at ht
      unfold a2ProfG; dsimp only
      have h1 : 1 ≤ (t - (Δ / 16) ^ 2) / (Δ / 16) ^ 2 := by
        change 1 ≤ (t - r₀ ^ 2) / r₀ ^ 2
        rw [le_div_iff₀ hr₀2]; linarith [ht.1]
      rw [Real.smoothTransition.one_of_one_le h1, mul_one]
    have h2 : ∫ t in (2 * r₀ ^ 2)..p, a2ProfG Δ t =
        (1 - Δ) * (Real.sqrt (p + r₀ ^ 2) - Real.sqrt (3 * r₀ ^ 2)) := by
      rw [intervalIntegral.integral_congr heq2, hsqrt_int (2 * r₀ ^ 2) p (by positivity) hp]
      have : 2 * r₀ ^ 2 + r₀ ^ 2 = 3 * r₀ ^ 2 := by ring
      rw [this]
    change (∫ t in (0 : ℝ)..(2 * r₀ ^ 2), a2ProfG Δ t) +
      (∫ t in (2 * r₀ ^ 2)..p, a2ProfG Δ t) = a2ProfU0 Δ p at hadd
    linarith
  have hsq3 : Real.sqrt (3 * r₀ ^ 2) ≤ 2 * r₀ := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hr₀_tiny : r₀ ≤ 1 / 160000 := by dsimp [r₀]; linarith
  have hpart3 : ∀ p ∈ Set.Icc (1 / 1000 : ℝ) (1 / 20), (1 / 100 : ℝ) < a2ProfU0 Δ p := fun p hp => by
    have h2r : 2 * r₀ ^ 2 ≤ p := by nlinarith [hp.1]
    have hlb := hu_lb p h2r
    have hsqp : (3 / 100 : ℝ) ≤ Real.sqrt (p + r₀ ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by linarith [hp.1])]; linarith [hp.1]
    nlinarith
  have hpart4 : a2ProfH Δ (1 / 25) < Δ / 4 := by
    have h2r : 2 * r₀ ^ 2 ≤ (1 / 25 : ℝ) := by nlinarith
    have hlb := hu_lb (1 / 25) h2r
    have hsqp : (1 / 5 : ℝ) ≤ Real.sqrt (1 / 25 + r₀ ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hlb2 : (1 - Δ) * (1 / 5 - 2 * (Δ / 16)) ≤ a2ProfU0 Δ (1 / 25) := by
      have hr₀_eq : r₀ = Δ / 16 := rfl
      rw [← hr₀_eq]; nlinarith
    have h1 : 1 / 5 - 13 / 40 * Δ ≤ (1 - Δ) * (1 / 5 - 2 * (Δ / 16)) := by nlinarith
    have h2 : 1 / 5 - 13 / 40 * Δ ≤ a2ProfU0 Δ (1 / 25) := le_trans h1 hlb2
    have hsq_lb : (1 / 5 - 13 / 40 * Δ) ^ 2 ≤ a2ProfU0 Δ (1 / 25) ^ 2 := by nlinarith
    unfold a2ProfH
    nlinarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- Auxiliary local exit/entry parameter functions `q_out`, `w₁_out`, `u_out`, `q_in`, `u_in`, `w₁_in`. -/
private def a2ProfQOut (Δ p : ℝ) : ℝ :=
  a2ProfH Δ p - (1 - birthRadBump a2RefRho p) * a2RefCd

private def a2ProfQIn (Δ p : ℝ) : ℝ :=
  -a2ProfH Δ p - (1 - birthRadBump a2RefRho p) * a2RefCd

private def a2ProfW1Out (Δ s : ℝ) : ℝ :=
  Real.sqrt ((s ^ 2 + a2ProfQOut Δ (s ^ 2)) / 2)

private def a2ProfUOut (Δ s : ℝ) : ℝ :=
  Real.sqrt ((a2ProfU0 Δ (s ^ 2) ^ 2 + (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd) / 2)

private def a2ProfUIn (Δ s : ℝ) : ℝ :=
  Real.sqrt ((s ^ 2 - a2ProfQIn Δ (s ^ 2)) / 2)

private def a2ProfW1In (Δ s : ℝ) : ℝ :=
  Real.sqrt ((a2ProfU0 Δ (s ^ 2) ^ 2 - (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd) / 2)

private lemma deriv_birthRadBump_bounds (p : ℝ) :
    -(2 * a2RefM / a2RefRho ^ 2) ≤ deriv (birthRadBump a2RefRho) p ∧
    deriv (birthRadBump a2RefRho) p ≤ 0 := by
  have hρ2 : (0 : ℝ) < a2RefRho ^ 2 := sq_pos_of_pos a2RefRho_pos
  have hhd : HasDerivAt (birthRadBump a2RefRho)
      (deriv Real.smoothTransition ((a2RefRho ^ 2 - p) / (a2RefRho ^ 2 / 2)) *
        (-(2 / a2RefRho ^ 2))) p := by
    have hlin : HasDerivAt (fun s : ℝ => (a2RefRho ^ 2 - s) / (a2RefRho ^ 2 / 2))
        (-(2 / a2RefRho ^ 2)) p := by
      have h1 : HasDerivAt (fun s : ℝ => a2RefRho ^ 2 - s) (-1 : ℝ) p := by
        simpa using (hasDerivAt_id p).const_sub (a2RefRho ^ 2)
      refine (h1.div_const (a2RefRho ^ 2 / 2)).congr_deriv ?_
      field_simp [hρ2.ne']
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((a2RefRho ^ 2 - p) / (a2RefRho ^ 2 / 2)))
        ((a2RefRho ^ 2 - p) / (a2RefRho ^ 2 / 2)) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
    exact hst.comp p hlin
  rw [hhd.deriv]
  have hmono_d : 0 ≤ deriv Real.smoothTransition ((a2RefRho ^ 2 - p) / (a2RefRho ^ 2 / 2)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hbd := (abs_le.mp (a2RefM_bound ((a2RefRho ^ 2 - p) / (a2RefRho ^ 2 / 2)))).2
  constructor
  · have h1 : deriv Real.smoothTransition ((a2RefRho ^ 2 - p) / (a2RefRho ^ 2 / 2)) * (2 / a2RefRho ^ 2) ≤
        a2RefM * (2 / a2RefRho ^ 2) :=
      mul_le_mul_of_nonneg_right hbd (by positivity)
    have h2 : a2RefM * (2 / a2RefRho ^ 2) = 2 * a2RefM / a2RefRho ^ 2 := by ring
    linarith
  · exact mul_nonpos_of_nonneg_of_nonpos hmono_d (by rw [neg_nonpos]; positivity)

private lemma a2Prof_exit_entry_data {Δ : ℝ} (hΔ : 0 < Δ) (hΔ_le : Δ ≤ 1 / 10000) :
    let r₀ := Δ / 16
    -- Exit map `s ↦ w₁_out(s)` on `[0, 1/5]`
    ContinuousOn (a2ProfW1Out Δ) (Set.Icc 0 (1 / 5)) ∧
    ContDiffOn ℝ ∞ (a2ProfW1Out Δ) (Set.Ioo 0 (1 / 5)) ∧
    ContDiffOn ℝ ∞ (a2ProfUOut Δ) (Set.Ioo 0 (1 / 5)) ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) (1 / 5), 0 < deriv (a2ProfW1Out Δ) s) ∧
    a2ProfW1Out Δ 0 = 0 ∧
    (11 / 100 : ℝ) < a2ProfW1Out Δ (16 / 100) ∧ a2ProfW1Out Δ (16 / 100) < 12 / 100 ∧
    (14 / 100 : ℝ) < a2ProfW1Out Δ (1 / 5) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) r₀, a2ProfW1Out Δ s = s ∧ a2ProfUOut Δ s = 0) ∧
    -- Entry map `s ↦ u_in(s)` on `[0, 1/5]`
    ContinuousOn (a2ProfUIn Δ) (Set.Icc 0 (1 / 5)) ∧
    ContDiffOn ℝ ∞ (a2ProfUIn Δ) (Set.Ioo 0 (1 / 5)) ∧
    ContDiffOn ℝ ∞ (a2ProfW1In Δ) (Set.Ioo 0 (1 / 5)) ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) (1 / 5), 0 < deriv (a2ProfUIn Δ) s) ∧
    a2ProfUIn Δ 0 = 0 ∧
    (11 / 100 : ℝ) < a2ProfUIn Δ (16 / 100) ∧ a2ProfUIn Δ (16 / 100) < 12 / 100 ∧
    (14 / 100 : ℝ) < a2ProfUIn Δ (1 / 5) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) r₀, a2ProfUIn Δ s = s ∧ a2ProfW1In Δ s = 0) := by
  intro r₀
  obtain ⟨hinner, hderiv, hu_pos_mid, hh_end⟩ := a2ProfU0_properties hΔ hΔ_le
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀_le : r₀ ≤ 1 / 160000 := by dsimp [r₀]; linarith
  have hρ2 : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
  have hCd_lo := a2RefCd_bounds.1
  have hCd_hi := a2RefCd_bounds.2
  have hCd_small : a2RefCd ≤ 4 / 10000 := by linarith [a2RefDelta_le]
  have hCd_pos : 0 < a2RefCd := by linarith [a2RefDelta_pos]
  have hCd_b'_bound : ∀ p : ℝ, -(2 / 25 : ℝ) ≤ deriv (birthRadBump a2RefRho) p * a2RefCd ∧
      deriv (birthRadBump a2RefRho) p * a2RefCd ≤ 0 := fun p => by
    obtain ⟨hlo, hhi⟩ := deriv_birthRadBump_bounds p
    constructor
    · have h1 : (2 * a2RefM / a2RefRho ^ 2) * a2RefCd ≤ 2 / 25 := by
        have hM : 0 < a2RefM := lt_of_lt_of_le zero_lt_one a2RefM_ge_one
        have hδ_eq : a2RefDelta = a2RefRho ^ 2 / (100 * a2RefM) := rfl
        have h2 : (2 * a2RefM / a2RefRho ^ 2) * ((7 / 2 : ℝ) * a2RefDelta) = 7 / 100 := by
          rw [hδ_eq]; field_simp [hM.ne', a2RefRho_pos.ne']
        have h3 : (2 * a2RefM / a2RefRho ^ 2) * a2RefCd ≤
            (2 * a2RefM / a2RefRho ^ 2) * ((7 / 2 : ℝ) * a2RefDelta) :=
          mul_le_mul_of_nonneg_left hCd_hi (by positivity)
        linarith
      nlinarith
    · exact mul_nonpos_of_nonpos_of_nonneg hhi hCd_pos.le
  -- Monotonicity of `a2ProfH Δ` on `[0, ∞)`
  have hh_mono : MonotoneOn (a2ProfH Δ) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (contDiff_a2ProfH hΔ).continuous.continuousOn
      (fun x _ => (contDiff_a2ProfH hΔ).differentiable (by simp) x |>.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x hx.le).2.1.deriv]
    linarith [(hderiv x hx.le).2.2.1]
  have hh0 : a2ProfH Δ 0 = 0 := (hinner 0 ⟨le_rfl, by positivity⟩).2
  -- Positivity of the radicands for `s ∈ (0, 1/5]`
  have hrad_w1_pos : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 5), 0 < (s ^ 2 + a2ProfQOut Δ (s ^ 2)) / 2 := by
    intro s hs
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hs2_le : s ^ 2 ≤ 1 / 25 := by nlinarith [hs.1, hs.2]
    have hh_nn : 0 ≤ a2ProfH Δ (s ^ 2) := hh0 ▸ hh_mono Set.self_mem_Ici hs2_nn hs2_nn
    unfold a2ProfQOut
    by_cases hmid : s ^ 2 ≤ a2RefRho ^ 2 / 2
    · rw [birthRadBump_one_of_le a2RefRho_pos hmid]; linarith
    · push Not at hmid
      have hb0 : 0 ≤ birthRadBump a2RefRho (s ^ 2) := Real.smoothTransition.nonneg _
      have hb1 : birthRadBump a2RefRho (s ^ 2) ≤ 1 := Real.smoothTransition.le_one _
      nlinarith
  have hrad_uin_pos : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 5), 0 < (s ^ 2 - a2ProfQIn Δ (s ^ 2)) / 2 := by
    intro s hs
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hh_nn : 0 ≤ a2ProfH Δ (s ^ 2) := hh0 ▸ hh_mono Set.self_mem_Ici hs2_nn hs2_nn
    have hb1 : birthRadBump a2RefRho (s ^ 2) ≤ 1 := Real.smoothTransition.le_one _
    unfold a2ProfQIn; nlinarith
  -- Smoothness of `a2ProfQOut` and `a2ProfQIn`
  have hqout_cd : ContDiff ℝ ∞ (a2ProfQOut Δ) :=
    (contDiff_a2ProfH hΔ).sub ((contDiff_const.sub (contDiff_birthRadBump a2RefRho)).mul contDiff_const)
  have hqin_cd : ContDiff ℝ ∞ (a2ProfQIn Δ) :=
    (contDiff_a2ProfH hΔ).neg.sub ((contDiff_const.sub (contDiff_birthRadBump a2RefRho)).mul contDiff_const)
  -- `W1Out` smoothness & derivative on `(0, 1/5)`
  have hw1_cd : ContDiffOn ℝ ∞ (a2ProfW1Out Δ) (Set.Ioo 0 (1 / 5)) := fun s hs => by
    have hcd : ContDiffAt ℝ ∞ (fun t : ℝ => (t ^ 2 + a2ProfQOut Δ (t ^ 2)) / 2) s :=
      (((contDiff_id.pow 2).add (hqout_cd.comp (contDiff_id.pow 2))).div_const 2).contDiffAt
    exact (hcd.sqrt (hrad_w1_pos s ⟨hs.1, hs.2.le⟩).ne').contDiffWithinAt
  have hw1_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 5), 0 < deriv (a2ProfW1Out Δ) s := fun s hs => by
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hq_d : HasDerivAt (a2ProfQOut Δ)
        ((1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) + deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd)
        (s ^ 2) := by
      have h1 := (hderiv (s ^ 2) hs2_nn).2.1
      have h2 : HasDerivAt (fun p => (1 - birthRadBump a2RefRho p) * a2RefCd)
          (-(deriv (birthRadBump a2RefRho) (s ^ 2)) * a2RefCd) (s ^ 2) := by
        have hb := ((contDiff_birthRadBump a2RefRho).differentiable (by simp) (s ^ 2)).hasDerivAt
        exact ((hasDerivAt_const (s ^ 2) (1 : ℝ)).sub hb).mul_const a2RefCd |>.congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hrad_d : HasDerivAt (fun t : ℝ => (t ^ 2 + a2ProfQOut Δ (t ^ 2)) / 2)
        (s * (1 + (1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) +
          deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd)) s := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hcomp : HasDerivAt (fun t : ℝ => a2ProfQOut Δ (t ^ 2))
          (((1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) + deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd) *
            (2 * s)) s :=
        HasDerivAt.comp (h := fun t : ℝ => t ^ 2) s hq_d hsq
      exact ((hsq.add hcomp).div_const 2).congr_deriv (by ring)
    have hpos := hrad_w1_pos s ⟨hs.1, hs.2.le⟩
    have hhd : HasDerivAt (a2ProfW1Out Δ)
        (s * (1 + (1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) +
          deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd) /
          (2 * Real.sqrt ((s ^ 2 + a2ProfQOut Δ (s ^ 2)) / 2))) s :=
      hrad_d.sqrt hpos.ne'
    rw [hhd.deriv]
    have hnum_pos : 0 < s * (1 + (1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) +
        deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd) := by
      have h1 := (hderiv (s ^ 2) hs2_nn).2.2.1
      have h2 := (hCd_b'_bound (s ^ 2)).1
      exact mul_pos hs.1 (by linarith)
    exact div_pos hnum_pos (mul_pos two_pos (Real.sqrt_pos.mpr hpos))
  -- `UIn` smoothness & derivative on `(0, 1/5)`
  have huin_cd : ContDiffOn ℝ ∞ (a2ProfUIn Δ) (Set.Ioo 0 (1 / 5)) := fun s hs => by
    have hcd : ContDiffAt ℝ ∞ (fun t : ℝ => (t ^ 2 - a2ProfQIn Δ (t ^ 2)) / 2) s :=
      (((contDiff_id.pow 2).sub (hqin_cd.comp (contDiff_id.pow 2))).div_const 2).contDiffAt
    exact (hcd.sqrt (hrad_uin_pos s ⟨hs.1, hs.2.le⟩).ne').contDiffWithinAt
  have huin_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 5), 0 < deriv (a2ProfUIn Δ) s := fun s hs => by
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hq_d : HasDerivAt (a2ProfQIn Δ)
        (-(1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) + deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd)
        (s ^ 2) := by
      have h1 := (hderiv (s ^ 2) hs2_nn).2.1.neg
      have h2 : HasDerivAt (fun p => (1 - birthRadBump a2RefRho p) * a2RefCd)
          (-(deriv (birthRadBump a2RefRho) (s ^ 2)) * a2RefCd) (s ^ 2) := by
        have hb := ((contDiff_birthRadBump a2RefRho).differentiable (by simp) (s ^ 2)).hasDerivAt
        exact ((hasDerivAt_const (s ^ 2) (1 : ℝ)).sub hb).mul_const a2RefCd |>.congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hrad_d : HasDerivAt (fun t : ℝ => (t ^ 2 - a2ProfQIn Δ (t ^ 2)) / 2)
        (s * (1 + (1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) -
          deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd)) s := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hcomp : HasDerivAt (fun t : ℝ => a2ProfQIn Δ (t ^ 2))
          ((-(1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) + deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd) *
            (2 * s)) s :=
        HasDerivAt.comp (h := fun t : ℝ => t ^ 2) s hq_d hsq
      exact ((hsq.sub hcomp).div_const 2).congr_deriv (by ring)
    have hpos := hrad_uin_pos s ⟨hs.1, hs.2.le⟩
    have hhd : HasDerivAt (a2ProfUIn Δ)
        (s * (1 + (1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) -
          deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd) /
          (2 * Real.sqrt ((s ^ 2 - a2ProfQIn Δ (s ^ 2)) / 2))) s :=
      hrad_d.sqrt hpos.ne'
    rw [hhd.deriv]
    have hnum_pos : 0 < s * (1 + (1 - 2 * a2ProfU0 Δ (s ^ 2) * a2ProfG Δ (s ^ 2)) -
        deriv (birthRadBump a2RefRho) (s ^ 2) * a2RefCd) := by
      have h1 := (hderiv (s ^ 2) hs2_nn).2.2.1
      have h2 := (hCd_b'_bound (s ^ 2)).2
      exact mul_pos hs.1 (by linarith)
    exact div_pos hnum_pos (mul_pos two_pos (Real.sqrt_pos.mpr hpos))
  -- `UOut` and `W1In` smoothness on `(0, 1/5)` (using `u₀(s²)/√2` on `s² < ρ²/2` and positive radicand on `s² > 1/1000`)
  have huout_cd : ContDiffOn ℝ ∞ (a2ProfUOut Δ) (Set.Ioo 0 (1 / 5)) := fun s hs => by
    by_cases hsmall : s ^ 2 < a2RefRho ^ 2 / 2
    · have hopen : IsOpen {t : ℝ | t ^ 2 < a2RefRho ^ 2 / 2} :=
        isOpen_lt (continuous_id.pow 2) continuous_const
      have hev : a2ProfUOut Δ =ᶠ[𝓝 s] fun t => a2ProfU0 Δ (t ^ 2) / Real.sqrt 2 :=
        Filter.eventually_of_mem (hopen.mem_nhds hsmall) fun t ht => by
          unfold a2ProfUOut
          rw [birthRadBump_one_of_le a2RefRho_pos ht.le, sub_self, zero_mul, add_zero,
            Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hderiv (t ^ 2) (sq_nonneg t)).1]
      exact (((contDiff_a2ProfU0 hΔ).comp (contDiff_id.pow 2)).div_const _).contDiffAt.congr_of_eventuallyEq
        hev |>.contDiffWithinAt
    · push Not at hsmall
      have hrad_pos : 0 < (a2ProfU0 Δ (s ^ 2) ^ 2 + (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd) / 2 := by
        have hu_gt := hu_pos_mid (s ^ 2) ⟨by linarith, by nlinarith [hs.1, hs.2]⟩
        have hb1 := Real.smoothTransition.le_one ((a2RefRho ^ 2 - s ^ 2) / (a2RefRho ^ 2 / 2))
        have h1 : 0 ≤ (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd :=
          mul_nonneg (by unfold birthRadBump; linarith) hCd_pos.le
        nlinarith
      have hcd : ContDiffAt ℝ ∞ (fun t : ℝ =>
          (a2ProfU0 Δ (t ^ 2) ^ 2 + (1 - birthRadBump a2RefRho (t ^ 2)) * a2RefCd) / 2) s :=
        ((((((contDiff_a2ProfU0 hΔ).comp (contDiff_id.pow 2)).pow 2).add
          ((contDiff_const.sub ((contDiff_birthRadBump a2RefRho).comp (contDiff_id.pow 2))).mul
            contDiff_const)).div_const 2)).contDiffAt
      exact (hcd.sqrt hrad_pos.ne').contDiffWithinAt
  have hw1in_cd : ContDiffOn ℝ ∞ (a2ProfW1In Δ) (Set.Ioo 0 (1 / 5)) := fun s hs => by
    by_cases hsmall : s ^ 2 < a2RefRho ^ 2 / 2
    · have hopen : IsOpen {t : ℝ | t ^ 2 < a2RefRho ^ 2 / 2} :=
        isOpen_lt (continuous_id.pow 2) continuous_const
      have hev : a2ProfW1In Δ =ᶠ[𝓝 s] fun t => a2ProfU0 Δ (t ^ 2) / Real.sqrt 2 :=
        Filter.eventually_of_mem (hopen.mem_nhds hsmall) fun t ht => by
          unfold a2ProfW1In
          rw [birthRadBump_one_of_le a2RefRho_pos ht.le, sub_self, zero_mul, sub_zero,
            Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hderiv (t ^ 2) (sq_nonneg t)).1]
      exact (((contDiff_a2ProfU0 hΔ).comp (contDiff_id.pow 2)).div_const _).contDiffAt.congr_of_eventuallyEq
        hev |>.contDiffWithinAt
    · push Not at hsmall
      have hrad_pos : 0 < (a2ProfU0 Δ (s ^ 2) ^ 2 - (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd) / 2 := by
        have hh_le : a2ProfH Δ (s ^ 2) ≤ a2ProfH Δ (1 / 25) :=
          hh_mono (sq_nonneg s) (by norm_num) (by nlinarith [hs.1, hs.2])
        have hu2 : a2ProfU0 Δ (s ^ 2) ^ 2 = s ^ 2 - a2ProfH Δ (s ^ 2) := by unfold a2ProfH; ring
        have hb0 : 0 ≤ birthRadBump a2RefRho (s ^ 2) := Real.smoothTransition.nonneg _
        nlinarith
      have hcd : ContDiffAt ℝ ∞ (fun t : ℝ =>
          (a2ProfU0 Δ (t ^ 2) ^ 2 - (1 - birthRadBump a2RefRho (t ^ 2)) * a2RefCd) / 2) s :=
        ((((((contDiff_a2ProfU0 hΔ).comp (contDiff_id.pow 2)).pow 2).sub
          ((contDiff_const.sub ((contDiff_birthRadBump a2RefRho).comp (contDiff_id.pow 2))).mul
            contDiff_const)).div_const 2)).contDiffAt
      exact (hcd.sqrt hrad_pos.ne').contDiffWithinAt
  -- Inner values on `[0, r₀]`
  have hinner_out : ∀ s ∈ Set.Icc (0 : ℝ) r₀, a2ProfW1Out Δ s = s ∧ a2ProfUOut Δ s = 0 := fun s hs => by
    have hs2 : s ^ 2 ∈ Set.Icc (0 : ℝ) (r₀ ^ 2) := ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    have hb1 : birthRadBump a2RefRho (s ^ 2) = 1 :=
      birthRadBump_one_of_le a2RefRho_pos (by nlinarith [hs2.2])
    obtain ⟨hu0, hh_eq⟩ := hinner (s ^ 2) hs2
    constructor
    · unfold a2ProfW1Out a2ProfQOut
      rw [hb1, hh_eq]; norm_num; exact Real.sqrt_sq hs.1
    · unfold a2ProfUOut
      rw [hb1, hu0]; norm_num
  have hinner_in : ∀ s ∈ Set.Icc (0 : ℝ) r₀, a2ProfUIn Δ s = s ∧ a2ProfW1In Δ s = 0 := fun s hs => by
    have hs2 : s ^ 2 ∈ Set.Icc (0 : ℝ) (r₀ ^ 2) := ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    have hb1 : birthRadBump a2RefRho (s ^ 2) = 1 :=
      birthRadBump_one_of_le a2RefRho_pos (by nlinarith [hs2.2])
    obtain ⟨hu0, hh_eq⟩ := hinner (s ^ 2) hs2
    constructor
    · unfold a2ProfUIn a2ProfQIn
      rw [hb1, hh_eq]; norm_num; exact Real.sqrt_sq hs.1
    · unfold a2ProfW1In
      rw [hb1, hu0]; norm_num
  -- Numerical bounds at `s = 16/100` and `s = 1/5`
  have hb0_16 : birthRadBump a2RefRho ((16 / 100 : ℝ) ^ 2) = 0 :=
    birthRadBump_zero_of_ge a2RefRho_pos (by rw [hρ2]; norm_num)
  have hb0_20 : birthRadBump a2RefRho ((1 / 5 : ℝ) ^ 2) = 0 :=
    birthRadBump_zero_of_ge a2RefRho_pos (by rw [hρ2]; norm_num)
  have hh_16_nn : 0 ≤ a2ProfH Δ ((16 / 100 : ℝ) ^ 2) :=
    hh0 ▸ hh_mono Set.self_mem_Ici (by norm_num : (0 : ℝ) ≤ (16 / 100 : ℝ) ^ 2) (by norm_num)
  have hh_16_le : a2ProfH Δ ((16 / 100 : ℝ) ^ 2) ≤ a2ProfH Δ (1 / 25) :=
    hh_mono (by norm_num : (0 : ℝ) ≤ (16 / 100 : ℝ) ^ 2) (by norm_num) (by norm_num)
  have hh_20_nn : 0 ≤ a2ProfH Δ ((1 / 5 : ℝ) ^ 2) :=
    hh0 ▸ hh_mono Set.self_mem_Ici (by norm_num : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ 2) (by norm_num)
  have hw1_16_lo : (11 / 100 : ℝ) < a2ProfW1Out Δ (16 / 100) := by
    unfold a2ProfW1Out a2ProfQOut; rw [hb0_16]
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hw1_16_hi : a2ProfW1Out Δ (16 / 100) < 12 / 100 := by
    unfold a2ProfW1Out a2ProfQOut; rw [hb0_16]
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hw1_20_lo : (14 / 100 : ℝ) < a2ProfW1Out Δ (1 / 5) := by
    unfold a2ProfW1Out a2ProfQOut; rw [hb0_20]
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have huin_16_lo : (11 / 100 : ℝ) < a2ProfUIn Δ (16 / 100) := by
    unfold a2ProfUIn a2ProfQIn; rw [hb0_16]
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have huin_16_hi : a2ProfUIn Δ (16 / 100) < 12 / 100 := by
    unfold a2ProfUIn a2ProfQIn; rw [hb0_16]
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have huin_20_lo : (14 / 100 : ℝ) < a2ProfUIn Δ (1 / 5) := by
    unfold a2ProfUIn a2ProfQIn; rw [hb0_20]
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hw1_cont : ContinuousOn (a2ProfW1Out Δ) (Set.Icc 0 (1 / 5)) :=
    (Real.continuous_sqrt.comp (((continuous_id.pow 2).add (hqout_cd.continuous.comp (continuous_id.pow 2))).div_const 2)).continuousOn
  have huin_cont : ContinuousOn (a2ProfUIn Δ) (Set.Icc 0 (1 / 5)) :=
    (Real.continuous_sqrt.comp (((continuous_id.pow 2).sub (hqin_cd.continuous.comp (continuous_id.pow 2))).div_const 2)).continuousOn
  exact ⟨hw1_cont, hw1_cd, huout_cd, hw1_deriv, (hinner_out 0 ⟨le_rfl, hr₀.le⟩).1,
    hw1_16_lo, hw1_16_hi, hw1_20_lo, hinner_out,
    huin_cont, huin_cd, hw1in_cd, huin_deriv, (hinner_in 0 ⟨le_rfl, hr₀.le⟩).1,
    huin_16_lo, huin_16_hi, huin_20_lo, hinner_in⟩

/-- Standalone smooth strictly-increasing height bridge on `[12/100, 188/100]` matching
`zL` on `[12/100, 125/1000]` and `zR` on `[1875/1000, 188/100]`. -/
private lemma a2_smooth_bridge_z {zL zR : ℝ → ℝ} {h_lo h_hi Δ : ℝ}
    (hΔ : 0 < Δ) (hΔ_eq : Δ = h_hi - h_lo)
    (hzL_cd : ContDiffOn ℝ ∞ zL (Set.Ioo 0 (14 / 100)))
    (hzR_cd : ContDiffOn ℝ ∞ zR (Set.Ioo (186 / 100) 2))
    (hzL_d : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (138 / 1000), 0 < deriv zL ξ)
    (hzR_d : ∀ ξ ∈ Set.Icc (1862 / 1000 : ℝ) (188 / 100), 0 < deriv zR ξ)
    (hzL_135 : zL (135 / 1000) < h_lo + Δ / 4)
    (hzR_1865 : h_hi - Δ / 4 < zR (1865 / 1000)) :
    ∃ zM : ℝ → ℝ,
      ContDiffOn ℝ ∞ zM (Set.Ioo (115 / 1000) (1885 / 1000)) ∧
      (∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (188 / 100), 0 < deriv zM ξ) ∧
      (∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (125 / 1000), zM ξ = zL ξ) ∧
      (∀ ξ ∈ Set.Icc (1875 / 1000 : ℝ) (188 / 100), zM ξ = zR ξ) ∧
      (∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (188 / 100), zL (12 / 100) ≤ zM ξ ∧ zM ξ ≤ zR (188 / 100)) := by
  let χL : ℝ → ℝ := fun ξ => Real.smoothTransition ((135 / 1000 - ξ) / (7 / 1000))
  let χR : ℝ → ℝ := fun ξ => Real.smoothTransition ((ξ - 1865 / 1000) / (7 / 1000))
  let χM : ℝ → ℝ := fun ξ =>
    Real.smoothTransition ((ξ - 125 / 1000) / (7 / 1000)) *
    Real.smoothTransition ((1875 / 1000 - ξ) / (7 / 1000))
  have hχL_cd : ContDiff ℝ ∞ χL :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχR_cd : ContDiff ℝ ∞ χR :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχM_cd : ContDiff ℝ ∞ χM :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  let gL : ℝ → ℝ := fun ξ => if ξ < 138 / 1000 then χL ξ * deriv zL ξ else 0
  let gR : ℝ → ℝ := fun ξ => if 1862 / 1000 < ξ then χR ξ * deriv zR ξ else 0
  have hdzL_cd : ContDiffOn ℝ ∞ (deriv zL) (Set.Ioo 0 (14 / 100)) :=
    hzL_cd.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)
  have hdzR_cd : ContDiffOn ℝ ∞ (deriv zR) (Set.Ioo (186 / 100) 2) :=
    hzR_cd.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)
  have hgL_cd : ContDiffOn ℝ ∞ gL (Set.Ioo (11 / 100) 2) := fun ξ hξ => by
    by_cases h1 : ξ < 138 / 1000
    · have hev : gL =ᶠ[𝓝 ξ] fun t => χL t * deriv zL t :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun t ht => if_pos ht
      have hdz : ContDiffAt ℝ ∞ (deriv zL) ξ :=
        hdzL_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hξ.1], by linarith⟩)
      exact (hχL_cd.contDiffAt.mul hdz).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · push Not at h1
      have hev : gL =ᶠ[𝓝 ξ] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : (135 / 1000 : ℝ) < ξ)) fun t ht => by
          have ht' : (135 / 1000 : ℝ) < t := ht
          dsimp [gL, χL]; split_ifs with hlt
          · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
              zero_mul]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev |>.contDiffWithinAt
  have hgR_cd : ContDiffOn ℝ ∞ gR (Set.Ioo 0 (189 / 100)) := fun ξ hξ => by
    by_cases h1 : 1862 / 1000 < ξ
    · have hev : gR =ᶠ[𝓝 ξ] fun t => χR t * deriv zR t :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h1) fun t ht => if_pos ht
      have hdz : ContDiffAt ℝ ∞ (deriv zR) ξ :=
        hdzR_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith [hξ.2]⟩)
      exact (hχR_cd.contDiffAt.mul hdz).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · push Not at h1
      have hev : gR =ᶠ[𝓝 ξ] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by linarith : ξ < 1865 / 1000)) fun t ht => by
          have ht' : t < (1865 / 1000 : ℝ) := ht
          dsimp [gR, χR]; split_ifs with hgt
          · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
              zero_mul]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev |>.contDiffWithinAt
  let S₀ : ℝ → ℝ := fun ξ => gL ξ + gR ξ + (Δ / 10) * χM ξ
  have hS₀_cd : ContDiffOn ℝ ∞ S₀ (Set.Ioo (11 / 100) (189 / 100)) :=
    ((hgL_cd.mono fun _ h => ⟨h.1, by linarith [h.2]⟩).add
      (hgR_cd.mono fun _ h => ⟨by linarith [h.1], h.2⟩)).add
      (contDiffOn_const.mul hχM_cd.contDiffOn)
  have hS₀_int : IntervalIntegrable S₀ volume (12 / 100) (188 / 100) :=
    (hS₀_cd.continuousOn.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)).intervalIntegrable
  have hgL_int : ∀ a b : ℝ, 12 / 100 ≤ a → a ≤ b → b ≤ 188 / 100 → IntervalIntegrable gL volume a b := fun a b ha hab hb =>
    (hgL_cd.continuousOn.mono (by rw [Set.uIcc_of_le hab]; exact fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)).intervalIntegrable
  have hgR_int : ∀ a b : ℝ, 12 / 100 ≤ a → a ≤ b → b ≤ 188 / 100 → IntervalIntegrable gR volume a b := fun a b ha hab hb =>
    (hgR_cd.continuousOn.mono (by rw [Set.uIcc_of_le hab]; exact fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)).intervalIntegrable
  have hχM_int : IntervalIntegrable (fun ξ => (Δ / 10) * χM ξ) volume (12 / 100) (188 / 100) :=
    (continuous_const.mul hχM_cd.continuous).intervalIntegrable _ _
  have hJ_pos : 0 < ∫ t in (1 / 2 : ℝ)..(3 / 2), a2IntervalBump (1 / 2) (3 / 2) t :=
    a2IntervalBump_integral_pos (by norm_num)
  have hJ_eq : ∫ t in (12 / 100 : ℝ)..(188 / 100), a2IntervalBump (1 / 2) (3 / 2) t =
      ∫ t in (1 / 2 : ℝ)..(3 / 2), a2IntervalBump (1 / 2) (3 / 2) t := by
    have hint : ∀ a b : ℝ, IntervalIntegrable (a2IntervalBump (1 / 2) (3 / 2)) volume a b := fun a b =>
      (contDiff_a2IntervalBump _ _).continuous.intervalIntegrable a b
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (12 / 100) (1 / 2)) (hint (1 / 2) (3 / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (12 / 100) (3 / 2)) (hint (3 / 2) (188 / 100))
    have hL0 : ∫ t in (12 / 100 : ℝ)..(1 / 2), a2IntervalBump (1 / 2) (3 / 2) t = 0 := by
      have heq : EqOn (a2IntervalBump (1 / 2) (3 / 2)) (fun _ => 0) (uIcc (12 / 100) (1 / 2)) := fun t ht => by
        rw [Set.uIcc_of_le (by norm_num)] at ht; exact a2IntervalBump_zero_of_le (by norm_num) ht.2
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    have hR0 : ∫ t in (3 / 2 : ℝ)..(188 / 100), a2IntervalBump (1 / 2) (3 / 2) t = 0 := by
      have heq : EqOn (a2IntervalBump (1 / 2) (3 / 2)) (fun _ => 0) (uIcc (3 / 2) (188 / 100)) := fun t ht => by
        rw [Set.uIcc_of_le (by norm_num)] at ht; exact a2IntervalBump_zero_of_ge (by norm_num) ht.1
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    linarith
  have hS₀_ub : zL (12 / 100) + ∫ t in (12 / 100 : ℝ)..(188 / 100), S₀ t < zR (188 / 100) := by
    have hsplit : ∫ t in (12 / 100 : ℝ)..(188 / 100), S₀ t =
        (∫ t in (12 / 100 : ℝ)..(188 / 100), gL t) +
        (∫ t in (12 / 100 : ℝ)..(188 / 100), gR t) +
        (∫ t in (12 / 100 : ℝ)..(188 / 100), (Δ / 10) * χM t) := by
      dsimp [S₀]
      rw [intervalIntegral.integral_add ((hgL_int _ _ le_rfl (by norm_num) le_rfl).add
        (hgR_int _ _ le_rfl (by norm_num) le_rfl)) hχM_int,
        intervalIntegral.integral_add (hgL_int _ _ le_rfl (by norm_num) le_rfl)
          (hgR_int _ _ le_rfl (by norm_num) le_rfl)]
    have hIL_ub : ∫ t in (12 / 100 : ℝ)..(188 / 100), gL t ≤ zL (135 / 1000) - zL (12 / 100) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hgL_int (12 / 100) (135 / 1000) le_rfl (by norm_num) (by norm_num))
        (hgL_int (135 / 1000) (188 / 100) (by norm_num) (by norm_num) le_rfl)
      have hzero : ∫ t in (135 / 1000 : ℝ)..(188 / 100), gL t = 0 := by
        have heq : EqOn gL (fun _ => 0) (uIcc (135 / 1000) (188 / 100)) := fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp [gL, χL]; split_ifs with hlt
          · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (by norm_num)),
              zero_mul]
          · rfl
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      have hdz_int : IntervalIntegrable (deriv zL) volume (12 / 100) (135 / 1000) :=
        (hdzL_cd.continuousOn.mono
          (by rw [Set.uIcc_of_le (by norm_num)]; exact fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (12 / 100 : ℝ) ≤ 135 / 1000)
        (hgL_int (12 / 100) (135 / 1000) le_rfl (by norm_num) (by norm_num)) hdz_int fun t ht => by
          dsimp [gL, χL]; rw [if_pos (by linarith [ht.2])]
          have hle1 := Real.smoothTransition.le_one ((135 / 1000 - t) / (7 / 1000))
          have hpos := hzL_d t ⟨ht.1, by linarith [ht.2]⟩
          nlinarith
      have hftc : ∫ t in (12 / 100 : ℝ)..(135 / 1000), deriv zL t = zL (135 / 1000) - zL (12 / 100) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          exact (hzL_cd.differentiableOn (by simp) t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt
            (isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩) |>.hasDerivAt) hdz_int
      linarith
    have hIR_ub : ∫ t in (12 / 100 : ℝ)..(188 / 100), gR t ≤ zR (188 / 100) - zR (1865 / 1000) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hgR_int (12 / 100) (1865 / 1000) le_rfl (by norm_num) (by norm_num))
        (hgR_int (1865 / 1000) (188 / 100) (by norm_num) (by norm_num) le_rfl)
      have hzero : ∫ t in (12 / 100 : ℝ)..(1865 / 1000), gR t = 0 := by
        have heq : EqOn gR (fun _ => 0) (uIcc (12 / 100) (1865 / 1000)) := fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp [gR, χR]; split_ifs with hgt
          · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by norm_num)),
              zero_mul]
          · rfl
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      have hdz_int : IntervalIntegrable (deriv zR) volume (1865 / 1000) (188 / 100) :=
        (hdzR_cd.continuousOn.mono
          (by rw [Set.uIcc_of_le (by norm_num)]; exact fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1865 / 1000 : ℝ) ≤ 188 / 100)
        (hgR_int (1865 / 1000) (188 / 100) (by norm_num) (by norm_num) le_rfl) hdz_int fun t ht => by
          dsimp [gR, χR]; rw [if_pos (by linarith [ht.1])]
          have hle1 := Real.smoothTransition.le_one ((t - 1865 / 1000) / (7 / 1000))
          have hpos := hzR_d t ⟨by linarith [ht.1], ht.2⟩
          nlinarith
      have hftc : ∫ t in (1865 / 1000 : ℝ)..(188 / 100), deriv zR t = zR (188 / 100) - zR (1865 / 1000) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          exact (hzR_cd.differentiableOn (by simp) t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt
            (isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩) |>.hasDerivAt) hdz_int
      linarith
    have hIM_ub : ∫ t in (12 / 100 : ℝ)..(188 / 100), (Δ / 10) * χM t ≤ (176 / 1000 : ℝ) * Δ := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (12 / 100 : ℝ) ≤ 188 / 100)
        hχM_int ((continuous_const (y := Δ / 10)).intervalIntegrable _ _) fun t _ => by
          have h1 := Real.smoothTransition.nonneg ((t - 125 / 1000) / (7 / 1000))
          have h2 := Real.smoothTransition.le_one ((t - 125 / 1000) / (7 / 1000))
          have h3 := Real.smoothTransition.nonneg ((1875 / 1000 - t) / (7 / 1000))
          have h4 := Real.smoothTransition.le_one ((1875 / 1000 - t) / (7 / 1000))
          have hχ1 : χM t ≤ 1 := by dsimp [χM]; nlinarith
          nlinarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    linarith
  let A : ℝ := (zR (188 / 100) - zL (12 / 100) - ∫ t in (12 / 100 : ℝ)..(188 / 100), S₀ t) /
    (∫ t in (1 / 2 : ℝ)..(3 / 2), a2IntervalBump (1 / 2) (3 / 2) t)
  have hA_pos : 0 < A := div_pos (by linarith) hJ_pos
  let S : ℝ → ℝ := fun ξ => S₀ ξ + A * a2IntervalBump (1 / 2) (3 / 2) ξ
  have hS_cd : ContDiffOn ℝ ∞ S (Set.Ioo (11 / 100) (189 / 100)) :=
    hS₀_cd.add (contDiffOn_const.mul (contDiff_a2IntervalBump (1 / 2) (3 / 2)).contDiffOn)
  have hS_pos : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (188 / 100), 0 < S ξ := fun ξ hξ => by
    have hgL_nn : 0 ≤ gL ξ := by
      dsimp [gL]; split_ifs with hlt
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (hzL_d ξ ⟨hξ.1, hlt.le⟩).le
      · exact le_rfl
    have hgR_nn : 0 ≤ gR ξ := by
      dsimp [gR]; split_ifs with hgt
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (hzR_d ξ ⟨hgt.le, hξ.2⟩).le
      · exact le_rfl
    have hχM_nn : 0 ≤ (Δ / 10) * χM ξ :=
      mul_nonneg (by positivity) (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    have hB_nn : 0 ≤ A * a2IntervalBump (1 / 2) (3 / 2) ξ :=
      mul_nonneg hA_pos.le (a2IntervalBump_nonneg _ _ _)
    by_cases hL : ξ ≤ 128 / 1000
    · have h1 : χL ξ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hgL_pos : 0 < gL ξ := by
        dsimp [gL]; rw [if_pos (by linarith), h1, one_mul]; exact hzL_d ξ ⟨hξ.1, by linarith⟩
      dsimp [S, S₀]; linarith
    · by_cases hR : 1872 / 1000 ≤ ξ
      · have h1 : χR ξ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hgR_pos : 0 < gR ξ := by
          dsimp [gR]; rw [if_pos (by linarith), h1, one_mul]; exact hzR_d ξ ⟨by linarith, hξ.2⟩
        dsimp [S, S₀]; linarith
      · push Not at hL hR
        have h1 : 0 < Real.smoothTransition ((ξ - 125 / 1000) / (7 / 1000)) :=
          Real.smoothTransition.pos_of_pos (by linarith)
        have h2 : 0 < Real.smoothTransition ((1875 / 1000 - ξ) / (7 / 1000)) :=
          Real.smoothTransition.pos_of_pos (by linarith)
        have hM_pos : 0 < (Δ / 10) * χM ξ := mul_pos (by positivity) (mul_pos h1 h2)
        dsimp [S, S₀]; linarith
  let zM : ℝ → ℝ := fun ξ => zL (12 / 100) + ∫ t in (12 / 100 : ℝ)..ξ, S t
  let cutS : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - 111 / 1000) / (2 / 1000)) *
    Real.smoothTransition ((1889 / 1000 - t) / (2 / 1000))
  let S_glob : ℝ → ℝ := fun t => if t ∈ Set.Ioo (11 / 100 : ℝ) (189 / 100) then cutS t * S t else 0
  have hcutS_cd : ContDiff ℝ ∞ cutS :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hS_glob_cd : ContDiff ℝ ∞ S_glob := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ Set.Ioo (11 / 100 : ℝ) (189 / 100)
    · have hev : S_glob =ᶠ[𝓝 t] fun u => cutS u * S u :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu => if_pos hu
      exact (hcutS_cd.contDiffAt.mul (hS_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))).congr_of_eventuallyEq hev
    · have hlo_or_hi : t < 111 / 1000 ∨ 1889 / 1000 < t := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
        rcases ht with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases hlo_or_hi with hlo | hhi
      · have hev : S_glob =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlo) fun u hu => by
            have hu' : u < (111 / 1000 : ℝ) := hu
            dsimp [S_glob, cutS]; split_ifs
            · rw [Real.smoothTransition.zero_of_nonpos (x := (u - 111 / 1000) / (2 / 1000))
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), zero_mul, zero_mul]
            · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hev : S_glob =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hhi) fun u hu => by
            have hu' : (1889 / 1000 : ℝ) < u := hu
            dsimp [S_glob, cutS]; split_ifs
            · rw [Real.smoothTransition.zero_of_nonpos (x := (1889 / 1000 - u) / (2 / 1000))
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), mul_zero, zero_mul]
            · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
  have hS_glob_eq : ∀ t ∈ Set.Icc (114 / 1000 : ℝ) (1886 / 1000), S_glob t = S t := fun t ht => by
    dsimp [S_glob, cutS]
    rw [if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Real.smoothTransition.one_of_one_le (x := (t - 111 / 1000) / (2 / 1000)) (by linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (x := (1889 / 1000 - t) / (2 / 1000)) (by linarith [ht.2]),
      mul_one, one_mul]
  have hzM_eq_glob : ∀ ξ ∈ Set.Ioo (115 / 1000 : ℝ) (1885 / 1000),
      zM ξ = zL (12 / 100) + ∫ t in (12 / 100 : ℝ)..ξ, S_glob t := fun ξ hξ => by
    dsimp [zM]; congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rcases le_total (12 / 100 : ℝ) ξ with hle | hge
    · rw [Set.uIcc_of_le hle] at ht
      exact (hS_glob_eq t ⟨by linarith [ht.1], by linarith [ht.2, hξ.2]⟩).symm
    · rw [Set.uIcc_of_ge hge] at ht
      exact (hS_glob_eq t ⟨by linarith [ht.1, hξ.1], by linarith [ht.2]⟩).symm
  have hS_int_on : ∀ a b : ℝ, a ∈ Set.Icc (115 / 1000 : ℝ) (1885 / 1000) →
      b ∈ Set.Icc (115 / 1000 : ℝ) (1885 / 1000) → IntervalIntegrable S volume a b := fun a b ha hb =>
    (hS_cd.continuousOn.mono fun t ht => by
      rcases le_total a b with hab | hba
      · rw [Set.uIcc_of_le hab] at ht; exact ⟨by linarith [ht.1, ha.1], by linarith [ht.2, hb.2]⟩
      · rw [Set.uIcc_of_ge hba] at ht; exact ⟨by linarith [ht.1, hb.1], by linarith [ht.2, ha.2]⟩).intervalIntegrable
  have hzM_hd : ∀ ξ ∈ Set.Ioo (115 / 1000 : ℝ) (1885 / 1000), HasDerivAt zM (S ξ) ξ := fun ξ hξ => by
    have h1 : HasDerivAt (fun u => zL (12 / 100) + ∫ t in (12 / 100 : ℝ)..u, S_glob t) (S_glob ξ) ξ :=
      (intervalIntegral.integral_hasDerivAt_right
        (hS_glob_cd.continuous.intervalIntegrable (μ := volume) (12 / 100) ξ)
        (hS_glob_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 ξ))
        hS_glob_cd.continuous.continuousAt).const_add (zL (12 / 100))
    rw [hS_glob_eq ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩] at h1
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hξ) hzM_eq_glob)
  have hzM_cd : ContDiffOn ℝ ∞ zM (Set.Ioo (115 / 1000) (1885 / 1000)) := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero =>
      exact contDiffOn_zero.mpr (continuousOn_iff_continuous_domRestrict.mpr
        (continuous_iff_continuousAt.mpr fun ⟨ξ, hξ⟩ => (hzM_hd ξ hξ).continuousAt.comp continuous_subtype_val.continuousAt))
    | succ m _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun ξ hξ => (hzM_hd ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      refine ((hS_cd.mono fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩).of_le (by simp)).congr fun ξ hξ => ?_
      exact (hzM_hd ξ hξ).deriv
  have hzM_eq_L : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (125 / 1000), zM ξ = zL ξ := fun ξ hξ => by
    have heq : EqOn S (deriv zL) (uIcc (12 / 100) ξ) := fun t ht => by
      rw [Set.uIcc_of_le hξ.1] at ht
      have h1 : χL t = 1 := Real.smoothTransition.one_of_one_le (by linarith [ht.2, hξ.2])
      have h2 : gR t = 0 := if_neg (by linarith [ht.2, hξ.2])
      have h3 : χM t = 0 := by
        dsimp [χM]; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2, hξ.2]) (by norm_num)), zero_mul]
      have h4 : a2IntervalBump (1 / 2) (3 / 2) t = 0 := a2IntervalBump_zero_of_le (by norm_num) (by linarith [ht.2, hξ.2])
      dsimp [S, S₀, gL]; rw [if_pos (by linarith [ht.2, hξ.2]), h1, h2, h3, h4]; ring
    have hdz_int : IntervalIntegrable (deriv zL) volume (12 / 100) ξ :=
      (hdzL_cd.continuousOn.mono
        (by rw [Set.uIcc_of_le hξ.1]; exact fun _ h => ⟨by linarith [h.1], by linarith [h.2, hξ.2]⟩)).intervalIntegrable
    have hftc : ∫ t in (12 / 100 : ℝ)..ξ, deriv zL t = zL ξ - zL (12 / 100) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le hξ.1] at ht
        exact (hzL_cd.differentiableOn (by simp) t ⟨by linarith [ht.1], by linarith [ht.2, hξ.2]⟩).differentiableAt
          (isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2, hξ.2]⟩) |>.hasDerivAt) hdz_int
    dsimp [zM]; rw [intervalIntegral.integral_congr heq, hftc]; ring
  have hzM_188 : zM (188 / 100) = zR (188 / 100) := by
    dsimp [zM, S]
    rw [intervalIntegral.integral_add hS₀_int
      (((contDiff_a2IntervalBump (1 / 2) (3 / 2)).continuous.intervalIntegrable _ _).const_mul A),
      intervalIntegral.integral_const_mul, hJ_eq]
    dsimp [A]; rw [div_mul_cancel₀ _ hJ_pos.ne']; ring
  have hzM_eq_R : ∀ ξ ∈ Set.Icc (1875 / 1000 : ℝ) (188 / 100), zM ξ = zR ξ := fun ξ hξ => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hS_int_on (12 / 100) ξ ⟨by norm_num, by norm_num⟩ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
      (hS_int_on ξ (188 / 100) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ⟨by norm_num, by norm_num⟩)
    have heq : EqOn S (deriv zR) (uIcc ξ (188 / 100)) := fun t ht => by
      rw [Set.uIcc_of_le hξ.2] at ht
      have h1 : χR t = 1 := Real.smoothTransition.one_of_one_le (by linarith [ht.1, hξ.1])
      have h2 : gL t = 0 := if_neg (by linarith [ht.1, hξ.1])
      have h3 : χM t = 0 := by
        dsimp [χM]
        rw [Real.smoothTransition.zero_of_nonpos (x := (1875 / 1000 - t) / (7 / 1000))
          (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1, hξ.1]) (by norm_num)), mul_zero]
      have h4 : a2IntervalBump (1 / 2) (3 / 2) t = 0 := a2IntervalBump_zero_of_ge (by norm_num) (by linarith [ht.1, hξ.1])
      dsimp [S, S₀, gR]; rw [if_pos (by linarith [ht.1, hξ.1]), h1, h2, h3, h4]; ring
    have hdz_int : IntervalIntegrable (deriv zR) volume ξ (188 / 100) :=
      (hdzR_cd.continuousOn.mono
        (by rw [Set.uIcc_of_le hξ.2]; exact fun _ h => ⟨by linarith [h.1, hξ.1], by linarith [h.2]⟩)).intervalIntegrable
    have hftc : ∫ t in ξ..(188 / 100), deriv zR t = zR (188 / 100) - zR ξ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le hξ.2] at ht
        exact (hzR_cd.differentiableOn (by simp) t ⟨by linarith [ht.1, hξ.1], by linarith [ht.2]⟩).differentiableAt
          (isOpen_Ioo.mem_nhds ⟨by linarith [ht.1, hξ.1], by linarith [ht.2]⟩) |>.hasDerivAt) hdz_int
    change zL (12 / 100) + ∫ t in (12 / 100 : ℝ)..(188 / 100), S t = zR (188 / 100) at hzM_188
    rw [intervalIntegral.integral_congr heq, hftc] at hadd
    dsimp [zM]; linarith
  have hzM_mono : MonotoneOn zM (Set.Icc (12 / 100) (188 / 100)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hzM_cd.continuousOn.mono fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      (fun t ht => by rw [interior_Icc] at ht; exact (hzM_hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hzM_hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv]; exact (hS_pos t ⟨ht.1.le, ht.2.le⟩).le)
  refine ⟨zM, hzM_cd, fun ξ hξ => ?_, hzM_eq_L, hzM_eq_R, fun ξ hξ => ?_⟩
  · rw [(hzM_hd ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).deriv]; exact hS_pos ξ hξ
  · constructor
    · have := hzM_mono (Set.left_mem_Icc.mpr (by norm_num)) hξ hξ.1
      rwa [hzM_eq_L (12 / 100) ⟨le_rfl, by norm_num⟩] at this
    · have := hzM_mono hξ (Set.right_mem_Icc.mpr (by norm_num)) hξ.2
      rwa [hzM_188] at this

private lemma a2_link_eval_left (k : ℕ) (isRight : Bool) {Δ t s : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (123 / 1000))
    (hws : a2ProfW1Out Δ s = t)
    (hh_nn : 0 ≤ a2ProfH Δ (s ^ 2)) :
    let n_odd := 2 * k + 1
    let sgn : ℝ := if isRight then 1 else -1
    a2RefF0 (mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (a2ProfUOut Δ s) 0 0
      (a2SiteShift n_odd + 3 * a2RefDelta / 4 + a2ProfQOut Δ (s ^ 2))) =
      a2RefH' n_odd + a2ProfH Δ (s ^ 2) := by
  intro n_odd sgn
  have hodd_mod : n_odd % 2 ≠ 0 := by dsimp [n_odd]; omega
  have hρ2 : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
  have hsite : |(mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (a2ProfUOut Δ s) 0 0
      (a2SiteShift n_odd + 3 * a2RefDelta / 4 + a2ProfQOut Δ (s ^ 2))) 0 - 2 * (n_odd : ℝ)| < 1 / 2 := by
    simp only [mkEuc5_zero]; dsimp [sgn]; cases isRight <;> simp <;> rw [abs_of_pos ht.1] <;> linarith only [ht.2]
  rw [a2RefF0_eq_at_site hsite]
  have hcoord : a2SiteCoord n_odd (mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (a2ProfUOut Δ s) 0 0
      (a2SiteShift n_odd + 3 * a2RefDelta / 4 + a2ProfQOut Δ (s ^ 2))) =
      mkEuc5 (a2ProfUOut Δ s) (sgn * t) 0 0 (3 * a2RefDelta / 4 + a2ProfQOut Δ (s ^ 2)) := by
    unfold a2SiteCoord; rw [a2SiteRot_odd hodd_mod]
    apply euc5_ext <;> simp; ring
  rw [hcoord]
  have hr_nn : 0 ≤ (s ^ 2 + a2ProfQOut Δ (s ^ 2)) / 2 := by
    have hb0 : 0 ≤ birthRadBump a2RefRho (s ^ 2) := Real.smoothTransition.nonneg _
    have hb1 : birthRadBump a2RefRho (s ^ 2) ≤ 1 := Real.smoothTransition.le_one _
    unfold a2ProfQOut
    by_cases hmid : s ^ 2 ≤ a2RefRho ^ 2 / 2
    · rw [birthRadBump_one_of_le a2RefRho_pos hmid]; linarith only [hh_nn, sq_nonneg s]
    · push Not at hmid
      have hCd_le : a2RefCd ≤ 4 / 10000 := by linarith only [a2RefCd_bounds.2, a2RefDelta_le]
      nlinarith only [hmid, hρ2, hb0, hb1, hh_nn, hCd_le]
  have hw_sq : (sgn * t) ^ 2 = (s ^ 2 + a2ProfQOut Δ (s ^ 2)) / 2 := by
    have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; cases isRight <;> norm_num
    calc (sgn * t) ^ 2 = t ^ 2 := by nlinarith only [hsgn2]
      _ = a2ProfW1Out Δ s ^ 2 := by rw [hws]
      _ = (s ^ 2 + a2ProfQOut Δ (s ^ 2)) / 2 := Real.sq_sqrt hr_nn
  have hu_sq : a2ProfUOut Δ s ^ 2 = (s ^ 2 - a2ProfQOut Δ (s ^ 2)) / 2 := by
    unfold a2ProfUOut a2ProfQOut a2ProfH
    have h1 : (s ^ 2 - (s ^ 2 - a2ProfU0 Δ (s ^ 2) ^ 2 -
        (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd)) / 2 =
        (a2ProfU0 Δ (s ^ 2) ^ 2 + (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd) / 2 := by ring
    rw [h1]
    have hnn : 0 ≤ (a2ProfU0 Δ (s ^ 2) ^ 2 + (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd) / 2 := by
      have hb1 : birthRadBump a2RefRho (s ^ 2) ≤ 1 := Real.smoothTransition.le_one _
      have hCd_nn : 0 ≤ a2RefCd := by linarith only [a2RefCd_bounds.1, a2RefDelta_pos]
      nlinarith only [sq_nonneg (a2ProfU0 Δ (s ^ 2)), hb1, hCd_nn]
    exact Real.sq_sqrt hnn
  have hrp : a2Birth12RPerpSq (mkEuc5 (a2ProfUOut Δ s) (sgn * t) 0 0
      (3 * a2RefDelta / 4 + a2ProfQOut Δ (s ^ 2))) = s ^ 2 := by
    unfold a2Birth12RPerpSq; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three]
    linarith only [hw_sq, hu_sq]
  have hxs : a2Birth12XShift (mkEuc5 (a2ProfUOut Δ s) (sgn * t) 0 0
      (3 * a2RefDelta / 4 + a2ProfQOut Δ (s ^ 2))) / a2RefDelta = 3 / 4 := by
    unfold a2Birth12XShift; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    have : 3 * a2RefDelta / 4 + a2ProfQOut Δ (s ^ 2) + a2ProfUOut Δ s ^ 2 -
        ((sgn * t) ^ 2 + 0 ^ 2 + 0 ^ 2) = 3 * a2RefDelta / 4 := by linarith only [hw_sq, hu_sq]
    rw [this]; field_simp [a2RefDelta_pos.ne']
  unfold a2LocalBirth12Fun
  rw [hrp, hxs]; simp only [mkEuc5_four]
  unfold a2SiteShift a2ProfQOut; rw [a2RefV1_eq]; unfold a2RefCd; ring

private lemma a2_link_eval_right (k : ℕ) (isRight : Bool) {Δ t s : ℝ}
    (hΔ : 0 < Δ) (hΔ_le : Δ ≤ 1 / 10000) (ht : t ∈ Set.Ioo (1877 / 1000 : ℝ) 2)
    (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 5)) (hus : a2ProfUIn Δ s = 2 - t)
    (hh_nn : 0 ≤ a2ProfH Δ (s ^ 2)) (hh_lt : a2ProfH Δ (s ^ 2) < Δ / 4) :
    let n_odd := 2 * k + 1
    let n_even := if isRight then 2 * k + 2 else 2 * k
    let sgn : ℝ := if isRight then 1 else -1
    a2RefF0 (mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (a2ProfW1In Δ s) 0 0
      (a2SiteShift n_even + 3 * a2RefDelta / 4 + a2ProfQIn Δ (s ^ 2))) =
      a2RefH' n_even - a2ProfH Δ (s ^ 2) := by
  intro n_odd n_even sgn
  have heven_mod : n_even % 2 = 0 := by dsimp [n_even]; cases isRight <;> simp <;> omega
  have hneven_eq : 2 * (n_odd : ℝ) + sgn * 2 = 2 * (n_even : ℝ) := by
    dsimp [n_odd, n_even, sgn]; cases isRight <;> simp <;> push_cast <;> ring
  have hρ2 : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
  have hdx : (2 * (n_odd : ℝ) + sgn * t) - 2 * (n_even : ℝ) = -sgn * (2 - t) := by linarith only [hneven_eq]
  have hsite : |(mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (a2ProfW1In Δ s) 0 0
      (a2SiteShift n_even + 3 * a2RefDelta / 4 + a2ProfQIn Δ (s ^ 2))) 0 - 2 * (n_even : ℝ)| < 1 / 2 := by
    simp only [mkEuc5_zero]; rw [hdx, abs_mul, abs_neg]
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases isRight <;> norm_num
    rw [hsgn_abs, one_mul, abs_of_pos (by linarith only [ht.2])]; linarith only [ht.1]
  rw [a2RefF0_eq_at_site hsite]
  have hcoord : a2SiteCoord n_even (mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (a2ProfW1In Δ s) 0 0
      (a2SiteShift n_even + 3 * a2RefDelta / 4 + a2ProfQIn Δ (s ^ 2))) =
      mkEuc5 (-sgn * (2 - t)) (a2ProfW1In Δ s) 0 0 (3 * a2RefDelta / 4 + a2ProfQIn Δ (s ^ 2)) := by
    unfold a2SiteCoord; rw [a2SiteRot_even heven_mod]
    apply euc5_ext <;> simp [hdx]; ring
  rw [hcoord]
  have hr_nn : 0 ≤ (s ^ 2 - a2ProfQIn Δ (s ^ 2)) / 2 := by
    have hb1 : birthRadBump a2RefRho (s ^ 2) ≤ 1 := Real.smoothTransition.le_one _
    have hCd_nn : 0 ≤ a2RefCd := by linarith only [a2RefCd_bounds.1, a2RefDelta_pos]
    unfold a2ProfQIn; nlinarith only [sq_nonneg s, hb1, hCd_nn, hh_nn]
  have hu_sq : (-sgn * (2 - t)) ^ 2 = (s ^ 2 - a2ProfQIn Δ (s ^ 2)) / 2 := by
    have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; cases isRight <;> norm_num
    calc (-sgn * (2 - t)) ^ 2 = (2 - t) ^ 2 := by nlinarith only [hsgn2]
      _ = a2ProfUIn Δ s ^ 2 := by rw [hus]
      _ = (s ^ 2 - a2ProfQIn Δ (s ^ 2)) / 2 := Real.sq_sqrt hr_nn
  have hw_sq : a2ProfW1In Δ s ^ 2 = (s ^ 2 + a2ProfQIn Δ (s ^ 2)) / 2 := by
    unfold a2ProfW1In a2ProfQIn a2ProfH
    have h1 : (s ^ 2 + (-(s ^ 2 - a2ProfU0 Δ (s ^ 2) ^ 2) -
        (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd)) / 2 =
        (a2ProfU0 Δ (s ^ 2) ^ 2 - (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd) / 2 := by ring
    rw [h1]
    have hnn : 0 ≤ (a2ProfU0 Δ (s ^ 2) ^ 2 - (1 - birthRadBump a2RefRho (s ^ 2)) * a2RefCd) / 2 := by
      by_cases hmid : s ^ 2 ≤ a2RefRho ^ 2 / 2
      · rw [birthRadBump_one_of_le a2RefRho_pos hmid, sub_self, zero_mul, sub_zero]; positivity
      · push Not at hmid
        have hu2 : a2ProfU0 Δ (s ^ 2) ^ 2 = s ^ 2 - a2ProfH Δ (s ^ 2) := by unfold a2ProfH; ring
        have hb0 : 0 ≤ birthRadBump a2RefRho (s ^ 2) := Real.smoothTransition.nonneg _
        have hCd_nn : 0 ≤ a2RefCd := by linarith only [a2RefCd_bounds.1, a2RefDelta_pos]
        have hCd_le : a2RefCd ≤ 4 / 10000 := by linarith only [a2RefCd_bounds.2, a2RefDelta_le]
        nlinarith only [hmid, hρ2, hh_lt, hΔ_le, hu2, hb0, hCd_nn, hCd_le]
    exact Real.sq_sqrt hnn
  have hrp : a2Birth12RPerpSq (mkEuc5 (-sgn * (2 - t)) (a2ProfW1In Δ s) 0 0
      (3 * a2RefDelta / 4 + a2ProfQIn Δ (s ^ 2))) = s ^ 2 := by
    unfold a2Birth12RPerpSq; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three]; linarith only [hu_sq, hw_sq]
  have hxs : a2Birth12XShift (mkEuc5 (-sgn * (2 - t)) (a2ProfW1In Δ s) 0 0
      (3 * a2RefDelta / 4 + a2ProfQIn Δ (s ^ 2))) / a2RefDelta = 3 / 4 := by
    unfold a2Birth12XShift; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    have : 3 * a2RefDelta / 4 + a2ProfQIn Δ (s ^ 2) + (-sgn * (2 - t)) ^ 2 -
        (a2ProfW1In Δ s ^ 2 + 0 ^ 2 + 0 ^ 2) = 3 * a2RefDelta / 4 := by linarith only [hu_sq, hw_sq]
    rw [this]; field_simp [a2RefDelta_pos.ne']
  unfold a2LocalBirth12Fun
  rw [hrp, hxs]; simp only [mkEuc5_four]
  unfold a2SiteShift a2ProfQIn; rw [a2RefV1_eq]; unfold a2RefCd; ring

private lemma a2_link_mid_out (k : ℕ) (isRight : Bool) {t : ℝ} (ht : t ∈ Set.Ioo (12 / 100 : ℝ) (188 / 100))
    (n : ℕ) :
    let n_odd := 2 * k + 1
    let sgn : ℝ := if isRight then 1 else -1
    a2RefRho ≤ |(2 * (n_odd : ℝ) + sgn * t) - 2 * (n : ℝ)| := by
  intro n_odd sgn
  dsimp [sgn]; cases isRight
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    have hle_or_ge : n ≤ 2 * k ∨ 2 * k + 1 ≤ n := by omega
    unfold a2RefRho
    rcases hle_or_ge with hle | hge
    · have hn : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hle
      dsimp [n_odd]; push_cast
      rw [abs_of_nonneg (by linarith only [hn, ht.2])]; linarith only [hn, ht.2]
    · have hn : 2 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      dsimp [n_odd]; push_cast
      rw [abs_of_nonpos (by linarith only [hn, ht.1])]; linarith only [hn, ht.1]
  · simp only [↓reduceIte, one_mul]
    have hle_or_ge : n ≤ 2 * k + 1 ∨ 2 * k + 2 ≤ n := by omega
    unfold a2RefRho
    rcases hle_or_ge with hle | hge
    · have hn : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hle
      dsimp [n_odd]; push_cast
      rw [abs_of_nonneg (by linarith only [hn, ht.1])]; linarith only [hn, ht.1]
    · have hn : 2 * (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hge
      dsimp [n_odd]; push_cast
      rw [abs_of_nonpos (by linarith only [hn, ht.2])]; linarith only [hn, ht.2]

private structure A2LinkWings (k : ℕ) (isRight : Bool) where
  s_out : ℝ → ℝ
  s_in : ℝ → ℝ
  zM : ℝ → ℝ
  hΔ : 0 < a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)
  hΔ_le : a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1) ≤ 1 / 10000
  hs_out_mem : ∀ y ∈ Set.Ioo (0 : ℝ) (14 / 100), s_out y ∈ Set.Ioo (0 : ℝ) (1 / 5)
  hws_out : ∀ y ∈ Set.Ioo (0 : ℝ) (14 / 100),
    a2ProfW1Out (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_out y) = y
  hsw_out : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 5),
    s_out (a2ProfW1Out (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) x) = x
  hs_in_mem : ∀ y ∈ Set.Ioo (0 : ℝ) (14 / 100), s_in y ∈ Set.Ioo (0 : ℝ) (1 / 5)
  hus_in : ∀ y ∈ Set.Ioo (0 : ℝ) (14 / 100),
    a2ProfUIn (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_in y) = y
  hsu_in : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 5),
    s_in (a2ProfUIn (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) x) = x
  hyL_cd : ContDiffOn ℝ ∞
    (fun ξ => a2ProfUOut (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_out ξ))
    (Set.Ioo 0 (14 / 100))
  hzL_cd : ContDiffOn ℝ ∞
    (fun ξ => a2SiteShift (2 * k + 1) + 3 * a2RefDelta / 4 +
      a2ProfQOut (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_out ξ ^ 2))
    (Set.Ioo 0 (14 / 100))
  hyR_cd : ContDiffOn ℝ ∞
    (fun ξ => a2ProfW1In (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_in (2 - ξ)))
    (Set.Ioo (186 / 100) 2)
  hzR_cd : ContDiffOn ℝ ∞
    (fun ξ => a2SiteShift (if isRight then 2 * k + 2 else 2 * k) + 3 * a2RefDelta / 4 +
      a2ProfQIn (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_in (2 - ξ) ^ 2))
    (Set.Ioo (186 / 100) 2)
  hzL_ext : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (138 / 1000),
    a2SiteShift (2 * k + 1) + 3 * a2RefDelta / 4 +
      a2ProfQOut (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_out ξ ^ 2) =
      a2RefH' (2 * k + 1) + a2ProfH (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_out ξ ^ 2)
  hzR_ext : ∀ ξ ∈ Set.Icc (1862 / 1000 : ℝ) (188 / 100),
    a2SiteShift (if isRight then 2 * k + 2 else 2 * k) + 3 * a2RefDelta / 4 +
      a2ProfQIn (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_in (2 - ξ) ^ 2) =
      a2RefH' (if isRight then 2 * k + 2 else 2 * k) -
        a2ProfH (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_in (2 - ξ) ^ 2)
  hd_hL_pos : ∀ ξ ∈ Set.Ioo (0 : ℝ) (14 / 100),
    0 < deriv (fun t : ℝ => a2RefH' (2 * k + 1) +
      a2ProfH (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_out t ^ 2)) ξ
  hd_hR_pos : ∀ ξ ∈ Set.Ioo (186 / 100 : ℝ) 2,
    0 < deriv (fun t : ℝ => a2RefH' (if isRight then 2 * k + 2 else 2 * k) -
      a2ProfH (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_in (2 - t) ^ 2)) ξ
  hzM_cd : ContDiffOn ℝ ∞ zM (Set.Ioo (115 / 1000) (1885 / 1000))
  hzM_dpos : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (188 / 100), 0 < deriv zM ξ
  hzM_eq_L : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (125 / 1000),
    zM ξ = a2SiteShift (2 * k + 1) + 3 * a2RefDelta / 4 +
      a2ProfQOut (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_out ξ ^ 2)
  hzM_eq_R : ∀ ξ ∈ Set.Icc (1875 / 1000 : ℝ) (188 / 100),
    zM ξ = a2SiteShift (if isRight then 2 * k + 2 else 2 * k) + 3 * a2RefDelta / 4 +
      a2ProfQIn (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_in (2 - ξ) ^ 2)
  hzM_bds : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (188 / 100),
    a2SiteShift (2 * k + 1) + 3 * a2RefDelta / 4 +
      a2ProfQOut (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_out (12 / 100) ^ 2) ≤ zM ξ ∧
    zM ξ ≤ a2SiteShift (if isRight then 2 * k + 2 else 2 * k) + 3 * a2RefDelta / 4 +
      a2ProfQIn (a2RefH' (if isRight then 2 * k + 2 else 2 * k) - a2RefH' (2 * k + 1)) (s_in (2 - 188 / 100) ^ 2)

private lemma a2_exists_link_wings (k : ℕ) (isRight : Bool) : Nonempty (A2LinkWings k isRight) := by
  let n_odd := 2 * k + 1
  let n_even := if isRight then 2 * k + 2 else 2 * k
  set h_lo : ℝ := a2RefH' n_odd
  set h_hi : ℝ := a2RefH' n_even
  set Δ : ℝ := h_hi - h_lo
  have hΔ_info : 0 < Δ ∧ Δ ≤ a2RefEps := by
    dsimp [Δ, h_hi, h_lo, n_odd, n_even]
    cases isRight
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := a2RefH'_odd_lt_even k; exact ⟨by linarith [h.1], h.2⟩
    · simp only [↓reduceIte]
      have h := a2RefH'_odd_lt_even_succ k; exact ⟨by linarith [h.1], h.2⟩
  have hΔ : 0 < Δ := hΔ_info.1
  have hΔ_le : Δ ≤ 1 / 10000 := hΔ_info.2.trans a2RefEps_le
  obtain ⟨hinner, hderiv, _, hh_end⟩ := a2ProfU0_properties hΔ hΔ_le
  have hh_mono : MonotoneOn (a2ProfH Δ) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (contDiff_a2ProfH hΔ).continuous.continuousOn
      (fun x _ => (contDiff_a2ProfH hΔ).differentiable (by simp) x |>.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hderiv x hx.le).2.1.deriv]; linarith [(hderiv x hx.le).2.2.1])
  obtain ⟨hw1_cont, hw1_cd, huout_cd, hw1_d, hw1_0, hw1_16_lo, _, hw1_20_lo, _,
    huin_cont, huin_cd, hw1in_cd, huin_d, huin_0, huin_16_lo, _, huin_20_lo, _⟩ :=
    a2Prof_exit_entry_data hΔ hΔ_le
  obtain ⟨s_out, hs_out_mem, hws_out, hsw_out, hs_out_d, hs_out_cd⟩ :=
    a2_exists_smooth_inv_Ioo (by norm_num : (0 : ℝ) < 1 / 5) hw1_cont hw1_cd
      (fun s hs => ⟨(hw1_cd.differentiableOn (by simp) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs) |>.hasDerivAt,
        hw1_d s hs⟩) hw1_0 rfl
  obtain ⟨s_in, hs_in_mem, hus_in, hsu_in, hs_in_d, hs_in_cd⟩ :=
    a2_exists_smooth_inv_Ioo (by norm_num : (0 : ℝ) < 1 / 5) huin_cont huin_cd
      (fun s hs => ⟨(huin_cd.differentiableOn (by simp) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs) |>.hasDerivAt,
        huin_d s hs⟩) huin_0 rfl
  have hw1_mono : StrictMonoOn (a2ProfW1Out Δ) (Set.Icc 0 (1 / 5)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 5)) hw1_cont (fun s hs => by rw [interior_Icc] at hs; exact hw1_d s hs)
  have huin_mono : StrictMonoOn (a2ProfUIn Δ) (Set.Icc 0 (1 / 5)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 5)) huin_cont (fun s hs => by rw [interior_Icc] at hs; exact huin_d s hs)
  have hs_out_gt_16 : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (14 / 100), (16 / 100 : ℝ) < s_out ξ := fun ξ hξ => by
    have hmem : ξ ∈ Set.Ioo (0 : ℝ) (a2ProfW1Out Δ (1 / 5)) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    by_contra hle; push Not at hle
    have h1 := hw1_mono.monotoneOn (Set.Ioo_subset_Icc_self (hs_out_mem ξ hmem)) ⟨by norm_num, by norm_num⟩ hle
    rw [hws_out ξ hmem] at h1; linarith [hξ.1]
  have hs_in_gt_16 : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (14 / 100), (16 / 100 : ℝ) < s_in ξ := fun ξ hξ => by
    have hmem : ξ ∈ Set.Ioo (0 : ℝ) (a2ProfUIn Δ (1 / 5)) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    by_contra hle; push Not at hle
    have h1 := huin_mono.monotoneOn (Set.Ioo_subset_Icc_self (hs_in_mem ξ hmem)) ⟨by norm_num, by norm_num⟩ hle
    rw [hus_in ξ hmem] at h1; linarith [hξ.1]
  let yL : ℝ → ℝ := fun ξ => a2ProfUOut Δ (s_out ξ)
  let zL : ℝ → ℝ := fun ξ => a2SiteShift n_odd + 3 * a2RefDelta / 4 + a2ProfQOut Δ (s_out ξ ^ 2)
  let yR : ℝ → ℝ := fun ξ => a2ProfW1In Δ (s_in (2 - ξ))
  let zR : ℝ → ℝ := fun ξ => a2SiteShift n_even + 3 * a2RefDelta / 4 + a2ProfQIn Δ (s_in (2 - ξ) ^ 2)
  have hqout_cd : ContDiff ℝ ∞ (a2ProfQOut Δ) :=
    (contDiff_a2ProfH hΔ).sub ((contDiff_const.sub (contDiff_birthRadBump a2RefRho)).mul contDiff_const)
  have hqin_cd : ContDiff ℝ ∞ (a2ProfQIn Δ) :=
    (contDiff_a2ProfH hΔ).neg.sub ((contDiff_const.sub (contDiff_birthRadBump a2RefRho)).mul contDiff_const)
  have hs_out_sub : Set.Ioo (0 : ℝ) (14 / 100) ⊆ Set.Ioo (0 : ℝ) (a2ProfW1Out Δ (1 / 5)) :=
    fun _ h => ⟨h.1, h.2.trans hw1_20_lo⟩
  have hs_in_sub : Set.Ioo (0 : ℝ) (14 / 100) ⊆ Set.Ioo (0 : ℝ) (a2ProfUIn Δ (1 / 5)) :=
    fun _ h => ⟨h.1, h.2.trans huin_20_lo⟩
  have hyL_cd : ContDiffOn ℝ ∞ yL (Set.Ioo 0 (14 / 100)) :=
    huout_cd.comp (hs_out_cd.mono hs_out_sub) (fun ξ hξ => hs_out_mem ξ (hs_out_sub hξ))
  have hzL_cd : ContDiffOn ℝ ∞ zL (Set.Ioo 0 (14 / 100)) :=
    contDiffOn_const.add (hqout_cd.comp_contDiffOn ((hs_out_cd.mono hs_out_sub).pow 2))
  have hsub2_cd : ContDiffOn ℝ ∞ (fun ξ : ℝ => 2 - ξ) (Set.Ioo (186 / 100) 2) :=
    (contDiff_const.sub contDiff_id).contDiffOn
  have hsub2_maps : Set.MapsTo (fun ξ : ℝ => 2 - ξ) (Set.Ioo (186 / 100) 2) (Set.Ioo 0 (14 / 100)) :=
    fun ξ hξ => ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  have hyR_cd : ContDiffOn ℝ ∞ yR (Set.Ioo (186 / 100) 2) :=
    hw1in_cd.comp ((hs_in_cd.mono hs_in_sub).comp hsub2_cd hsub2_maps)
      (fun ξ hξ => hs_in_mem (2 - ξ) (hs_in_sub (hsub2_maps hξ)))
  have hzR_cd : ContDiffOn ℝ ∞ zR (Set.Ioo (186 / 100) 2) :=
    contDiffOn_const.add (hqin_cd.comp_contDiffOn (((hs_in_cd.mono hs_in_sub).comp hsub2_cd hsub2_maps).pow 2))
  have hρ2 : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
  have hzL_ext : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (138 / 1000),
      zL ξ = h_lo + a2ProfH Δ (s_out ξ ^ 2) := fun ξ hξ => by
    have hs_gt := hs_out_gt_16 ξ ⟨hξ.1, by linarith [hξ.2]⟩
    have hb0 : birthRadBump a2RefRho (s_out ξ ^ 2) = 0 :=
      birthRadBump_zero_of_ge a2RefRho_pos (by rw [hρ2]; nlinarith)
    dsimp [zL, a2ProfQOut]
    rw [hb0, sub_zero, one_mul]
    unfold a2SiteShift; rw [a2RefV1_eq]; dsimp [h_lo]; ring
  have hzR_ext : ∀ ξ ∈ Set.Icc (1862 / 1000 : ℝ) (188 / 100),
      zR ξ = h_hi - a2ProfH Δ (s_in (2 - ξ) ^ 2) := fun ξ hξ => by
    have hs_gt := hs_in_gt_16 (2 - ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    have hb0 : birthRadBump a2RefRho (s_in (2 - ξ) ^ 2) = 0 :=
      birthRadBump_zero_of_ge a2RefRho_pos (by rw [hρ2]; nlinarith)
    dsimp [zR, a2ProfQIn]
    rw [hb0, sub_zero, one_mul]
    unfold a2SiteShift; rw [a2RefV1_eq]; dsimp [h_hi]; ring
  have hd_hL_pos : ∀ ξ ∈ Set.Ioo (0 : ℝ) (14 / 100),
      0 < deriv (fun t : ℝ => h_lo + a2ProfH Δ (s_out t ^ 2)) ξ := fun ξ hξ => by
    have hmem := hs_out_sub hξ
    have hs_mem := hs_out_mem ξ hmem
    have hd_s := hs_out_d ξ hmem
    have hd_sq : HasDerivAt (fun t : ℝ => s_out t ^ 2) (2 * s_out ξ * (1 / deriv (a2ProfW1Out Δ) (s_out ξ))) ξ :=
      (hd_s.pow 2).congr_deriv (by ring)
    have hd_h : HasDerivAt (fun t : ℝ => h_lo + a2ProfH Δ (s_out t ^ 2))
        ((1 - 2 * a2ProfU0 Δ (s_out ξ ^ 2) * a2ProfG Δ (s_out ξ ^ 2)) *
          (2 * s_out ξ * (1 / deriv (a2ProfW1Out Δ) (s_out ξ)))) ξ := by
      simpa only [Function.comp_def] using
        ((hderiv (s_out ξ ^ 2) (sq_nonneg _)).2.1.comp ξ hd_sq).const_add h_lo
    rw [hd_h.deriv]
    have h1 := (hderiv (s_out ξ ^ 2) (sq_nonneg _)).2.2.1
    have h1pos : 0 < 1 - 2 * a2ProfU0 Δ (s_out ξ ^ 2) * a2ProfG Δ (s_out ξ ^ 2) := lt_of_lt_of_le hΔ h1
    have h2 := hw1_d (s_out ξ) hs_mem
    have h3 := hs_mem.1
    positivity
  have hd_hR_pos : ∀ ξ ∈ Set.Ioo (186 / 100 : ℝ) 2,
      0 < deriv (fun t : ℝ => h_hi - a2ProfH Δ (s_in (2 - t) ^ 2)) ξ := fun ξ hξ => by
    have hmem := hs_in_sub (hsub2_maps hξ)
    have hs_mem := hs_in_mem (2 - ξ) hmem
    have hd_sub : HasDerivAt (fun t : ℝ => 2 - t) (-1 : ℝ) ξ := by simpa using (hasDerivAt_id ξ).const_sub 2
    have hd_s : HasDerivAt (fun t : ℝ => s_in (2 - t)) (-(1 / deriv (a2ProfUIn Δ) (s_in (2 - ξ)))) ξ :=
      ((hs_in_d (2 - ξ) hmem).comp ξ hd_sub).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun t : ℝ => s_in (2 - t) ^ 2)
        (-(2 * s_in (2 - ξ) * (1 / deriv (a2ProfUIn Δ) (s_in (2 - ξ))))) ξ :=
      (hd_s.pow 2).congr_deriv (by ring)
    have hd_h : HasDerivAt (fun t : ℝ => h_hi - a2ProfH Δ (s_in (2 - t) ^ 2))
        ((1 - 2 * a2ProfU0 Δ (s_in (2 - ξ) ^ 2) * a2ProfG Δ (s_in (2 - ξ) ^ 2)) *
          (2 * s_in (2 - ξ) * (1 / deriv (a2ProfUIn Δ) (s_in (2 - ξ))))) ξ := by
      simpa only [Function.comp_def] using
        (((hderiv (s_in (2 - ξ) ^ 2) (sq_nonneg _)).2.1.comp ξ hd_sq).const_sub h_hi).congr_deriv (by ring)
    rw [hd_h.deriv]
    have h1 := (hderiv (s_in (2 - ξ) ^ 2) (sq_nonneg _)).2.2.1
    have h1pos : 0 < 1 - 2 * a2ProfU0 Δ (s_in (2 - ξ) ^ 2) * a2ProfG Δ (s_in (2 - ξ) ^ 2) := lt_of_lt_of_le hΔ h1
    have h2 := huin_d (s_in (2 - ξ)) hs_mem
    have h3 := hs_mem.1
    positivity
  have hzL_deriv_pos : ∀ ξ ∈ Set.Icc (12 / 100 : ℝ) (138 / 1000), 0 < deriv zL ξ := fun ξ hξ => by
    have hs_gt := hs_out_gt_16 ξ ⟨hξ.1, by linarith [hξ.2]⟩
    have hopen : IsOpen {t : ℝ | t ∈ Set.Ioo (0 : ℝ) (14 / 100) ∧ (16 / 100 : ℝ) < s_out t} :=
      (hs_out_cd.continuousOn.mono hs_out_sub).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    have hev : zL =ᶠ[𝓝 ξ] fun t => h_lo + a2ProfH Δ (s_out t ^ 2) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, hs_gt⟩) fun t ht => by
        have hb0 : birthRadBump a2RefRho (s_out t ^ 2) = 0 :=
          birthRadBump_zero_of_ge a2RefRho_pos (by rw [hρ2]; nlinarith [ht.2])
        dsimp [zL, a2ProfQOut]; rw [hb0, sub_zero, one_mul]
        unfold a2SiteShift; rw [a2RefV1_eq]; dsimp [h_lo]; ring
    rw [hev.deriv_eq]
    exact hd_hL_pos ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hzR_deriv_pos : ∀ ξ ∈ Set.Icc (1862 / 1000 : ℝ) (188 / 100), 0 < deriv zR ξ := fun ξ hξ => by
    have hs_gt := hs_in_gt_16 (2 - ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    have hopen : IsOpen {t : ℝ | t ∈ Set.Ioo (186 / 100 : ℝ) 2 ∧ (16 / 100 : ℝ) < s_in (2 - t)} := by
      have hcont : ContinuousOn (fun t : ℝ => s_in (2 - t)) (Set.Ioo (186 / 100) 2) :=
        (hs_in_cd.continuousOn.mono hs_in_sub).comp (continuous_const.sub continuous_id).continuousOn hsub2_maps
      exact hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    have hev : zR =ᶠ[𝓝 ξ] fun t => h_hi - a2ProfH Δ (s_in (2 - t) ^ 2) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, hs_gt⟩) fun t ht => by
        have hb0 : birthRadBump a2RefRho (s_in (2 - t) ^ 2) = 0 :=
          birthRadBump_zero_of_ge a2RefRho_pos (by rw [hρ2]; nlinarith [ht.2])
        dsimp [zR, a2ProfQIn]; rw [hb0, sub_zero, one_mul]
        unfold a2SiteShift; rw [a2RefV1_eq]; dsimp [h_hi]; ring
    rw [hev.deriv_eq]
    exact hd_hR_pos ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hzL_135 : zL (135 / 1000) < h_lo + Δ / 4 := by
    rw [hzL_ext (135 / 1000) ⟨by norm_num, by norm_num⟩]
    have hs := hs_out_mem (135 / 1000) ⟨by norm_num, by linarith only [hw1_20_lo]⟩
    have hle := hh_mono (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (by norm_num))
      (by nlinarith only [hs.1, hs.2] : s_out (135 / 1000) ^ 2 ≤ 1 / 25)
    linarith only [hle, hh_end]
  have hzR_1865 : h_hi - Δ / 4 < zR (1865 / 1000) := by
    rw [hzR_ext (1865 / 1000) ⟨by norm_num, by norm_num⟩]
    have hs := hs_in_mem (2 - 1865 / 1000) ⟨by norm_num, by linarith only [huin_20_lo]⟩
    have hle := hh_mono (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (by norm_num))
      (by nlinarith only [hs.1, hs.2] : s_in (2 - 1865 / 1000) ^ 2 ≤ 1 / 25)
    linarith only [hle, hh_end]
  obtain ⟨zM, hzM_cd, hzM_dpos, hzM_eq_L, hzM_eq_R, hzM_bds⟩ :=
    a2_smooth_bridge_z hΔ rfl hzL_cd hzR_cd hzL_deriv_pos hzR_deriv_pos hzL_135 hzR_1865
  exact ⟨⟨s_out, s_in, zM, hΔ, hΔ_le,
    fun y hy => hs_out_mem y (hs_out_sub hy),
    fun y hy => hws_out y (hs_out_sub hy), hsw_out,
    fun y hy => hs_in_mem y (hs_in_sub hy),
    fun y hy => hus_in y (hs_in_sub hy), hsu_in,
    hyL_cd, hzL_cd, hyR_cd, hzR_cd, hzL_ext, hzR_ext, hd_hL_pos, hd_hR_pos,
    hzM_cd, hzM_dpos, hzM_eq_L, hzM_eq_R, hzM_bds⟩⟩

/-- **Complete `C^∞` monotone link profile on `(0, 2)`** bridging an odd site `2k + 1` to an
adjacent even site `2k` (with `sign = -1`) or `2k + 2` (with `sign = +1`). -/
theorem a2_exists_link_profile (k : ℕ) (isRight : Bool) :
    let n_odd := 2 * k + 1
    let n_even := if isRight then 2 * k + 2 else 2 * k
    let sgn : ℝ := if isRight then 1 else -1
    ∃ (a : ℝ) (y₁ z : ℝ → ℝ),
      0 < a ∧ a < 1 / 100 ∧
      ContDiffOn ℝ ∞ y₁ (Set.Ioo 0 2) ∧
      ContDiffOn ℝ ∞ z (Set.Ioo 0 2) ∧
      -- Exact endpoint match near `ξ = 0` (odd site)
      (∀ ξ ∈ Set.Ioc (0 : ℝ) a, y₁ ξ = 0 ∧
        z ξ = a2SiteShift n_odd + 3 * a2RefDelta / 4 + ξ ^ 2) ∧
      -- Exact endpoint match near `ξ = 2` (even site)
      (∀ ξ ∈ Set.Ico (2 - a) (2 : ℝ), y₁ ξ = 0 ∧
        z ξ = a2SiteShift n_even + 3 * a2RefDelta / 4 - (2 - ξ) ^ 2) ∧
      -- Global coordinate bounds
      (∀ ξ ∈ Set.Ioo (0 : ℝ) 2, |y₁ ξ| ≤ 1 / 4 ∧ |z ξ - 1| ≤ 1 / 5) ∧
      -- Strict ascent of `a2RefF0` along the lifted curve `γ(ξ) = (2 * n_odd + sgn * ξ, y₁ ξ, 0, 0, z ξ)`
      (∀ ξ ∈ Set.Ioo (0 : ℝ) 2,
        let γ : ℝ → Euc5 := fun t => mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (y₁ t) 0 0 (z t)
        let γ' : Euc5 := mkEuc5 sgn (deriv y₁ ξ) 0 0 (deriv z ξ)
        HasDerivAt γ γ' ξ ∧ 0 < ⟪a2RefGradF0 (γ ξ), γ'⟫) := by
  intro n_odd n_even sgn
  obtain ⟨W⟩ := a2_exists_link_wings k isRight
  set h_lo : ℝ := a2RefH' n_odd
  set h_hi : ℝ := a2RefH' n_even
  set Δ : ℝ := h_hi - h_lo
  have hΔ : 0 < Δ := W.hΔ
  have hΔ_le : Δ ≤ 1 / 10000 := W.hΔ_le
  set r₀ : ℝ := Δ / 16
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < 1 / 100 := by dsimp [r₀]; linarith only [hΔ_le]
  obtain ⟨hinner, hderiv, _, hh_end⟩ := a2ProfU0_properties hΔ hΔ_le
  have hh_mono : MonotoneOn (a2ProfH Δ) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (contDiff_a2ProfH hΔ).continuous.continuousOn
      (fun x _ => (contDiff_a2ProfH hΔ).differentiable (by simp) x |>.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hderiv x hx.le).2.1.deriv]; linarith [(hderiv x hx.le).2.2.1])
  have hh0 : a2ProfH Δ 0 = 0 := (hinner 0 ⟨le_rfl, by positivity⟩).2
  have hh_nn_all : ∀ p : ℝ, 0 ≤ p → 0 ≤ a2ProfH Δ p := fun p hp =>
    hh0 ▸ hh_mono Set.self_mem_Ici hp hp
  obtain ⟨_, _, _, _, _, _, _, _, hinner_out, _, _, _, _, _, _, _, _, hinner_in⟩ :=
    a2Prof_exit_entry_data hΔ hΔ_le
  have hρ2 : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
  let s_out := W.s_out
  let s_in := W.s_in
  let zM := W.zM
  let yL : ℝ → ℝ := fun ξ => a2ProfUOut Δ (s_out ξ)
  let zL : ℝ → ℝ := fun ξ => a2SiteShift n_odd + 3 * a2RefDelta / 4 + a2ProfQOut Δ (s_out ξ ^ 2)
  let yR : ℝ → ℝ := fun ξ => a2ProfW1In Δ (s_in (2 - ξ))
  let zR : ℝ → ℝ := fun ξ => a2SiteShift n_even + 3 * a2RefDelta / 4 + a2ProfQIn Δ (s_in (2 - ξ) ^ 2)
  have hs_out_mem := W.hs_out_mem
  have hws_out := W.hws_out
  have hsw_out := W.hsw_out
  have hs_in_mem := W.hs_in_mem
  have hus_in := W.hus_in
  have hsu_in := W.hsu_in
  have hyL_cd : ContDiffOn ℝ ∞ yL (Set.Ioo 0 (14 / 100)) := W.hyL_cd
  have hzL_cd : ContDiffOn ℝ ∞ zL (Set.Ioo 0 (14 / 100)) := W.hzL_cd
  have hyR_cd : ContDiffOn ℝ ∞ yR (Set.Ioo (186 / 100) 2) := W.hyR_cd
  have hzR_cd : ContDiffOn ℝ ∞ zR (Set.Ioo (186 / 100) 2) := W.hzR_cd
  have hzL_ext := W.hzL_ext
  have hzR_ext := W.hzR_ext
  have hd_hL_pos := W.hd_hL_pos
  have hd_hR_pos := W.hd_hR_pos
  have hzM_cd := W.hzM_cd
  have hzM_dpos := W.hzM_dpos
  have hzM_eq_L := W.hzM_eq_L
  have hzM_eq_R := W.hzM_eq_R
  have hzM_bds := W.hzM_bds
  let χL : ℝ → ℝ := fun ξ => Real.smoothTransition ((135 / 1000 - ξ) / (7 / 1000))
  let χR : ℝ → ℝ := fun ξ => Real.smoothTransition ((ξ - 1865 / 1000) / (7 / 1000))
  have hχL_cd : ContDiff ℝ ∞ χL :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχR_cd : ContDiff ℝ ∞ χR :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let y₁ : ℝ → ℝ := fun ξ =>
    if ξ < 138 / 1000 then χL ξ * yL ξ
    else if 1862 / 1000 < ξ then χR ξ * yR ξ
    else 0
  let z : ℝ → ℝ := fun ξ =>
    if ξ < 123 / 1000 then zL ξ
    else if 1877 / 1000 < ξ then zR ξ
    else zM ξ
  have hy₁_cd : ContDiffOn ℝ ∞ y₁ (Set.Ioo 0 2) := fun ξ hξ => by
    by_cases h1 : ξ < 138 / 1000
    · have hev : y₁ =ᶠ[𝓝 ξ] fun t => χL t * yL t :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun t ht => if_pos ht
      exact (hχL_cd.contDiffAt.mul (hyL_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨hξ.1, by linarith⟩))).congr_of_eventuallyEq
        hev |>.contDiffWithinAt
    · by_cases h2 : 1862 / 1000 < ξ
      · have hev : y₁ =ᶠ[𝓝 ξ] fun t => χR t * yR t :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun t ht => by
            have ht' : (1862 / 1000 : ℝ) < t := ht
            dsimp [y₁]; rw [if_neg (by linarith only [ht']), if_pos ht']
        exact (hχR_cd.contDiffAt.mul (hyR_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [h2], hξ.2⟩))).congr_of_eventuallyEq
          hev |>.contDiffWithinAt
      · push Not at h1 h2
        have hev : y₁ =ᶠ[𝓝 ξ] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds ⟨(by linarith only [h1] : (135 / 1000 : ℝ) < ξ), (by linarith only [h2] : ξ < 1865 / 1000)⟩)
            fun t ht => by
              dsimp [y₁, χL, χR]; split_ifs with ha hb
              · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.1]) (by norm_num)), zero_mul]
              · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.2]) (by norm_num)), zero_mul]
              · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev |>.contDiffWithinAt
  have hz_cd : ContDiffOn ℝ ∞ z (Set.Ioo 0 2) := fun ξ hξ => by
    by_cases h1 : ξ < 124 / 1000
    · have hev : z =ᶠ[𝓝 ξ] zL :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by linarith only [h1] : ξ < 125 / 1000)) fun t ht => by
          have ht' : t < (125 / 1000 : ℝ) := ht
          dsimp [z]; split_ifs with ha hb
          · rfl
          · linarith only [ht', hb]
          · exact hzM_eq_L t ⟨by linarith only [ha], ht'.le⟩
      exact (hzL_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨hξ.1, by linarith only [h1]⟩)).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · by_cases h2 : 1876 / 1000 < ξ
      · have hev : z =ᶠ[𝓝 ξ] zR :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith only [h2] : (1875 / 1000 : ℝ) < ξ)) fun t ht => by
            have ht' : (1875 / 1000 : ℝ) < t := ht
            dsimp [z]; split_ifs with ha hb
            · linarith only [ht', ha]
            · rfl
            · exact hzM_eq_R t ⟨ht'.le, by linarith only [hb]⟩
        exact (hzR_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [h2], hξ.2⟩)).congr_of_eventuallyEq hev |>.contDiffWithinAt
      · push Not at h1 h2
        have hev : z =ᶠ[𝓝 ξ] zM :=
          Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds ⟨(by linarith only [h1] : (123 / 1000 : ℝ) < ξ), (by linarith only [h2] : ξ < 1877 / 1000)⟩)
            fun t ht => by dsimp [z]; rw [if_neg (by linarith only [ht.1]), if_neg (by linarith only [ht.2])]
        exact (hzM_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [h1], by linarith only [h2]⟩)).congr_of_eventuallyEq hev |>.contDiffWithinAt
  have hend_L : ∀ ξ ∈ Set.Ioc (0 : ℝ) r₀, y₁ ξ = 0 ∧
      z ξ = a2SiteShift n_odd + 3 * a2RefDelta / 4 + ξ ^ 2 := fun ξ hξ => by
    have hξ_tiny : ξ < 1 / 100 := lt_of_le_of_lt hξ.2 hr₀_lt
    have hs_eq : s_out ξ = ξ := by
      have := hsw_out ξ ⟨hξ.1, by linarith only [hξ_tiny]⟩
      rwa [(hinner_out ξ ⟨hξ.1.le, hξ.2⟩).1] at this
    have hχ1 : χL ξ = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hξ_tiny])
    constructor
    · dsimp [y₁]; rw [if_pos (by linarith only [hξ_tiny]), hχ1, one_mul]; dsimp [yL]; rw [hs_eq]
      exact (hinner_out ξ ⟨hξ.1.le, hξ.2⟩).2
    · dsimp [z]; rw [if_pos (by linarith only [hξ_tiny])]; dsimp [zL, a2ProfQOut]; rw [hs_eq]
      have hb1 : birthRadBump a2RefRho (ξ ^ 2) = 1 :=
        birthRadBump_one_of_le a2RefRho_pos (by rw [hρ2]; nlinarith only [hξ.1, hξ_tiny])
      have hξ_le : ξ ≤ Δ / 16 := hξ.2
      rw [hb1, (hinner (ξ ^ 2) ⟨sq_nonneg ξ, by nlinarith only [hξ.1, hξ_le]⟩).2]; ring
  have hend_R : ∀ ξ ∈ Set.Ico (2 - r₀) (2 : ℝ), y₁ ξ = 0 ∧
      z ξ = a2SiteShift n_even + 3 * a2RefDelta / 4 - (2 - ξ) ^ 2 := fun ξ hξ => by
    have h2ξ : 2 - ξ ∈ Set.Ioc (0 : ℝ) r₀ := ⟨by linarith only [hξ.2], by linarith only [hξ.1]⟩
    have h2ξ_tiny : 2 - ξ < 1 / 100 := lt_of_le_of_lt h2ξ.2 hr₀_lt
    have hs_eq : s_in (2 - ξ) = 2 - ξ := by
      have := hsu_in (2 - ξ) ⟨h2ξ.1, by linarith only [h2ξ_tiny]⟩
      rwa [(hinner_in (2 - ξ) ⟨h2ξ.1.le, h2ξ.2⟩).1] at this
    have hχ1 : χR ξ = 1 := Real.smoothTransition.one_of_one_le (by linarith only [h2ξ_tiny])
    constructor
    · dsimp [y₁]; rw [if_neg (by linarith only [h2ξ_tiny]), if_pos (by linarith only [h2ξ_tiny]), hχ1, one_mul]
      dsimp [yR]; rw [hs_eq]; exact (hinner_in (2 - ξ) ⟨h2ξ.1.le, h2ξ.2⟩).2
    · dsimp [z]; rw [if_neg (by linarith only [h2ξ_tiny]), if_pos (by linarith only [h2ξ_tiny])]
      dsimp [zR, a2ProfQIn]; rw [hs_eq]
      have hb1 : birthRadBump a2RefRho ((2 - ξ) ^ 2) = 1 :=
        birthRadBump_one_of_le a2RefRho_pos (by rw [hρ2]; nlinarith only [h2ξ.1, h2ξ_tiny])
      have h2ξ_le : 2 - ξ ≤ Δ / 16 := h2ξ.2
      rw [hb1, (hinner ((2 - ξ) ^ 2) ⟨sq_nonneg _, by nlinarith only [h2ξ.1, h2ξ_le]⟩).2]; ring
  have hbounds : ∀ ξ ∈ Set.Ioo (0 : ℝ) 2, |y₁ ξ| ≤ 1 / 4 ∧ |z ξ - 1| ≤ 1 / 5 := fun ξ hξ => by
    have hCd_le : a2RefCd ≤ 4 / 10000 := by linarith only [a2RefCd_bounds.2, a2RefDelta_le]
    have hCd_nn : 0 ≤ a2RefCd := by linarith only [a2RefCd_bounds.1, a2RefDelta_pos]
    constructor
    · dsimp [y₁]; split_ifs with h1 h2
      · have hs := hs_out_mem ξ ⟨hξ.1, by linarith only [h1]⟩
        have hχ := Real.smoothTransition.nonneg ((135 / 1000 - ξ) / (7 / 1000))
        have hχ1 := Real.smoothTransition.le_one ((135 / 1000 - ξ) / (7 / 1000))
        have hu_nn : 0 ≤ a2ProfUOut Δ (s_out ξ) := Real.sqrt_nonneg _
        have hu_le : a2ProfUOut Δ (s_out ξ) ≤ 1 / 4 := by
          unfold a2ProfUOut; rw [Real.sqrt_le_left (by norm_num)]
          have hu2 : a2ProfU0 Δ (s_out ξ ^ 2) ^ 2 ≤ s_out ξ ^ 2 := by
            have hh_nn := hh_nn_all (s_out ξ ^ 2) (sq_nonneg _)
            unfold a2ProfH at hh_nn; linarith only [hh_nn]
          have hb0 : 0 ≤ birthRadBump a2RefRho (s_out ξ ^ 2) := Real.smoothTransition.nonneg _
          nlinarith only [hs.1, hs.2, hu2, hb0, hCd_nn, hCd_le]
        rw [abs_of_nonneg (mul_nonneg hχ hu_nn)]; nlinarith only [hχ, hχ1, hu_nn, hu_le]
      · have hs := hs_in_mem (2 - ξ) ⟨by linarith only [hξ.2], by linarith only [h2]⟩
        have hχ := Real.smoothTransition.nonneg ((ξ - 1865 / 1000) / (7 / 1000))
        have hχ1 := Real.smoothTransition.le_one ((ξ - 1865 / 1000) / (7 / 1000))
        have hw_nn : 0 ≤ a2ProfW1In Δ (s_in (2 - ξ)) := Real.sqrt_nonneg _
        have hw_le : a2ProfW1In Δ (s_in (2 - ξ)) ≤ 1 / 4 := by
          unfold a2ProfW1In; rw [Real.sqrt_le_left (by norm_num)]
          have hu2 : a2ProfU0 Δ (s_in (2 - ξ) ^ 2) ^ 2 ≤ s_in (2 - ξ) ^ 2 := by
            have hh_nn := hh_nn_all (s_in (2 - ξ) ^ 2) (sq_nonneg _)
            unfold a2ProfH at hh_nn; linarith only [hh_nn]
          have hb1 : birthRadBump a2RefRho (s_in (2 - ξ) ^ 2) ≤ 1 := Real.smoothTransition.le_one _
          nlinarith only [hs.1, hs.2, hu2, hb1, hCd_nn]
        rw [abs_of_nonneg (mul_nonneg hχ hw_nn)]; nlinarith only [hχ, hχ1, hw_nn, hw_le]
      · simp
    · dsimp [z]; split_ifs with h1 h2
      · have hs := hs_out_mem ξ ⟨hξ.1, by linarith only [h1]⟩
        have hh_nn : 0 ≤ a2ProfH Δ (s_out ξ ^ 2) := hh_nn_all _ (sq_nonneg _)
        have hh_le : a2ProfH Δ (s_out ξ ^ 2) ≤ a2ProfH Δ (1 / 25) :=
          hh_mono (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (by norm_num)) (by nlinarith only [hs.1, hs.2])
        have hb0 : 0 ≤ birthRadBump a2RefRho (s_out ξ ^ 2) := Real.smoothTransition.nonneg _
        have hb1 : birthRadBump a2RefRho (s_out ξ ^ 2) ≤ 1 := Real.smoothTransition.le_one _
        have hsh := abs_le.mp (a2SiteShift_close_one n_odd)
        have hδ := a2RefDelta_pos; have hδ_le := a2RefDelta_le
        dsimp [zL, a2ProfQOut]; rw [abs_le]; constructor <;> nlinarith only [hh_nn, hh_le, hh_end, hΔ_le, hb0, hb1, hsh.1, hsh.2, hδ, hδ_le, hCd_nn, hCd_le]
      · have hs := hs_in_mem (2 - ξ) ⟨by linarith only [hξ.2], by linarith only [h2]⟩
        have hh_nn : 0 ≤ a2ProfH Δ (s_in (2 - ξ) ^ 2) := hh_nn_all _ (sq_nonneg _)
        have hh_le : a2ProfH Δ (s_in (2 - ξ) ^ 2) ≤ a2ProfH Δ (1 / 25) :=
          hh_mono (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (by norm_num)) (by nlinarith only [hs.1, hs.2])
        have hb0 : 0 ≤ birthRadBump a2RefRho (s_in (2 - ξ) ^ 2) := Real.smoothTransition.nonneg _
        have hb1 : birthRadBump a2RefRho (s_in (2 - ξ) ^ 2) ≤ 1 := Real.smoothTransition.le_one _
        have hsh := abs_le.mp (a2SiteShift_close_one n_even)
        have hδ := a2RefDelta_pos; have hδ_le := a2RefDelta_le
        dsimp [zR, a2ProfQIn]; rw [abs_le]; constructor <;> nlinarith only [hh_nn, hh_le, hh_end, hΔ_le, hb0, hb1, hsh.1, hsh.2, hδ, hδ_le, hCd_nn, hCd_le]
      · push Not at h1 h2
        obtain ⟨hlo_z, hhi_z⟩ := hzM_bds ξ ⟨by linarith only [h1], by linarith only [h2]⟩
        have hzL_val := hzL_ext (12 / 100) ⟨le_rfl, by norm_num⟩
        have hzR_val := hzR_ext (188 / 100) ⟨by norm_num, le_rfl⟩
        have hHlo := a2RefH'_bounds n_odd; have hHhi := a2RefH'_bounds n_even
        have hε_le := a2RefEps_le
        have hhh_lo : 0 ≤ a2ProfH Δ (s_out (12 / 100) ^ 2) := hh_nn_all _ (sq_nonneg _)
        have hhh_hi : 0 ≤ a2ProfH Δ (s_in (2 - 188 / 100) ^ 2) := hh_nn_all _ (sq_nonneg _)
        rw [abs_le]; constructor <;> linarith only [hlo_z, hhi_z, hzL_val, hzR_val, hHlo.1, hHlo.2, hHhi.1, hHhi.2, hε_le, hhh_lo, hhh_hi]
  have hascent : ∀ ξ ∈ Set.Ioo (0 : ℝ) 2,
      let γ : ℝ → Euc5 := fun t => mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (y₁ t) 0 0 (z t)
      let γ' : Euc5 := mkEuc5 sgn (deriv y₁ ξ) 0 0 (deriv z ξ)
      HasDerivAt γ γ' ξ ∧ 0 < ⟪a2RefGradF0 (γ ξ), γ'⟫ := by
    intro ξ hξ γ γ'
    have hy₁_d : HasDerivAt y₁ (deriv y₁ ξ) ξ :=
      ((hy₁_cd.differentiableOn (by simp) ξ hξ).differentiableAt (isOpen_Ioo.mem_nhds hξ)).hasDerivAt
    have hz_d : HasDerivAt z (deriv z ξ) ξ :=
      ((hz_cd.differentiableOn (by simp) ξ hξ).differentiableAt (isOpen_Ioo.mem_nhds hξ)).hasDerivAt
    have hγ_d : HasDerivAt γ γ' ξ := by
      let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
        (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
      have hpi : HasDerivAt (fun t : ℝ => ![2 * (n_odd : ℝ) + sgn * t, y₁ t, 0, 0, z t])
          ![sgn, deriv y₁ ξ, 0, 0, deriv z ξ] ξ := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa using ((hasDerivAt_id ξ).const_mul sgn).const_add (2 * (n_odd : ℝ))
        · exact hy₁_d
        · exact hasDerivAt_const ξ (0 : ℝ)
        · exact hasDerivAt_const ξ (0 : ℝ)
        · exact hz_d
      exact toEuc.hasFDerivAt.comp_hasDerivAt ξ hpi
    refine ⟨hγ_d, ?_⟩
    have hcomp_d : HasDerivAt (a2RefF0 ∘ γ) (⟪a2RefGradF0 (γ ξ), γ'⟫) ξ := by
      have h1 := (hasFDerivAt_a2RefF0 (γ ξ)).comp_hasDerivAt ξ hγ_d
      simpa [innerSL_apply_apply] using h1
    rw [← hcomp_d.deriv]
    by_cases hL : ξ < 123 / 1000
    · have hev : (a2RefF0 ∘ γ) =ᶠ[𝓝 ξ] fun t => h_lo + a2ProfH Δ (s_out t ^ 2) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hξ.1, hL⟩) fun t ht => by
          have ht_in : t ∈ Set.Ioo (0 : ℝ) (14 / 100) := ⟨ht.1, by linarith only [ht.2]⟩
          have hχ1 : χL t = 1 := Real.smoothTransition.one_of_one_le (by linarith only [ht.2])
          have hy_eq : y₁ t = a2ProfUOut Δ (s_out t) := by
            dsimp [y₁]; rw [if_pos (by linarith only [ht.2]), hχ1, one_mul]
          have hz_eq : z t = zL t := if_pos ht.2
          change a2RefF0 (mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (y₁ t) 0 0 (z t)) = _
          rw [hy_eq, hz_eq]
          exact a2_link_eval_left k isRight ht (hws_out t ht_in) (hh_nn_all _ (sq_nonneg _))
      rw [hev.deriv_eq]
      exact hd_hL_pos ξ ⟨hξ.1, by linarith only [hL]⟩
    · by_cases hR : 1877 / 1000 < ξ
      · have hev : (a2RefF0 ∘ γ) =ᶠ[𝓝 ξ] fun t => h_hi - a2ProfH Δ (s_in (2 - t) ^ 2) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hR, hξ.2⟩) fun t ht => by
            have ht_in : 2 - t ∈ Set.Ioo (0 : ℝ) (14 / 100) := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
            have hs := hs_in_mem (2 - t) ht_in
            have hχ1 : χR t = 1 := Real.smoothTransition.one_of_one_le (by linarith only [ht.1])
            have hy_eq : y₁ t = a2ProfW1In Δ (s_in (2 - t)) := by
              dsimp [y₁]; rw [if_neg (by linarith only [ht.1]), if_pos (by linarith only [ht.1]), hχ1, one_mul]
            have hz_eq : z t = zR t := by dsimp [z]; rw [if_neg (by linarith only [ht.1]), if_pos ht.1]
            have hh_lt : a2ProfH Δ (s_in (2 - t) ^ 2) < Δ / 4 :=
              lt_of_le_of_lt (hh_mono (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (by norm_num))
                (by nlinarith only [hs.1, hs.2])) hh_end
            change a2RefF0 (mkEuc5 (2 * (n_odd : ℝ) + sgn * t) (y₁ t) 0 0 (z t)) = _
            rw [hy_eq, hz_eq]
            exact a2_link_eval_right k isRight hΔ hΔ_le ht hs (hus_in (2 - t) ht_in) (hh_nn_all _ (sq_nonneg _)) hh_lt
        rw [hev.deriv_eq]
        exact hd_hR_pos ξ ⟨by linarith only [hR], hξ.2⟩
      · push Not at hL hR
        have hev : (a2RefF0 ∘ γ) =ᶠ[𝓝 ξ] zM :=
          Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds ⟨(by linarith only [hL] : (12 / 100 : ℝ) < ξ), (by linarith only [hR] : ξ < 188 / 100)⟩)
            fun t ht => by
              have hout : ∀ n : ℕ, a2RefRho ≤ |(γ t) 0 - 2 * (n : ℝ)| := fun n => by
                simpa only [γ, mkEuc5_zero] using a2_link_mid_out k isRight ht n
              change a2RefF0 (γ t) = zM t
              rw [a2RefF0_eq_z4_of_out (Or.inl hout)]
              change z t = zM t
              dsimp [z]; split_ifs with ha hb
              · exact (hzM_eq_L t ⟨ht.1.le, by linarith only [ha]⟩).symm
              · exact (hzM_eq_R t ⟨by linarith only [hb], ht.2.le⟩).symm
              · rfl
        rw [hev.deriv_eq]
        exact hzM_dpos ξ ⟨by linarith only [hL], by linarith only [hR]⟩
  exact ⟨r₀, y₁, z, hr₀, hr₀_lt, hy₁_cd, hz_cd, hend_L, hend_R, hbounds, hascent⟩

end A2LinkProfile

#print axioms exists_smoothTransition_deriv_bound
#print axioms a2_exists_smooth_inv_Ioo
#print axioms a2_exists_smooth_inv_univ
#print axioms a2RefF0_critical_iff
#print axioms a2RefVBirth_inner_nonneg
#print axioms a2_exists_link_profile

end Poincare4DModern.Outer
