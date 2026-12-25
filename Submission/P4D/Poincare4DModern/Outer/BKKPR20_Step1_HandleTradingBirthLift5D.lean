import Submission.P4D.Port436
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingLocalModels5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 — Smooth 5D Manifold Lift of Local `(2, 3)` Morse Birth

This module lifts the Euclidean `(2, 3)` birth model `localBirth23Fun` from
`BKKPR20_Step1_HandleTradingLocalModels5D` to ANY smooth Hausdorff 5-manifold `M` and any locally
finite pairwise-disjoint family of regular neighborhoods, together with an explicit `SO(2)`-symmetric
gradient-like vector field `birthGradVF` whose attaching circle for the born index-2 critical point
at the completely unmodified bottom level `c_below` is an **EXACT FLAT ROUND EUCLIDEAN CIRCLE**!

## Main Results
1. `birthGradVF`: `C^∞` globally Lipschitz vector field on `ℝ⁵` agreeing identically with
   `e₂ = (0, 0, 1, 0, 0)` outside `{birthRPerpSq ≤ ρ², |y 2| ≤ ρ² + 2δ}`, strictly gradient-like
   for `localBirth23Fun ρ δ` everywhere away from `{p₂, p₃}`, `SO(2)`-equivariant in `(y₀, y₁)`.
2. `exists_birthGradVF_bottom_round_circle`: at the completely unmodified bottom level
   `c_below = -(ρ² + 7δ)`, the points flowing forward under `birthGradVF` to `p₂` are **EXACTLY**
   the round circle `{(r_bot cos θ, r_bot sin θ, c_below, 0, 0) | θ ∈ ℝ}` for `r_bot ∈ (0, ρ)`.
3. `exists_regular_flowbox_chart_5d`: around any regular point `p₀` with `0 < X.lieDeriv F p₀`,
   constructs a maximal-atlas flowbox chart `e_box` straightening BOTH `F` (`F (e_box.symm y) =
   F p₀ + y 2`) AND `X` (`chartVec e_box X.toFun y = X.lieDeriv F (e_box.symm y) • e₂`).
4. `exists_local_23_birth_in_regular_open_5d` & `exists_simultaneous_23_birth_5d`: single and
   simultaneous locally finite `(2, 3)` Morse births updating `(F, X) ↦ (F_born, X_born)` compactly
   inside disjoint regular neighborhoods `W i`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

private lemma contDiff_mkEuc5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f0 f1 f2 f3 f4 : E → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2)
    (h3 : ContDiff ℝ ∞ f3) (h4 : ContDiff ℝ ∞ f4) :
    ContDiff ℝ ∞ (fun x => mkEuc5 (f0 x) (f1 x) (f2 x) (f3 x) (f4 x)) := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiff ℝ ∞ (fun x => ![f0 x, f1 x, f2 x, f3 x, f4 x]) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact toEuc.contDiff.comp hpi

private lemma hasDerivAt_mkEuc5 {f0 f1 f2 f3 f4 : ℝ → ℝ} {d0 d1 d2 d3 d4 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t)
    (h3 : HasDerivAt f3 d3 t) (h4 : HasDerivAt f4 d4 t) :
    HasDerivAt (fun s => mkEuc5 (f0 s) (f1 s) (f2 s) (f3 s) (f4 s))
      (mkEuc5 d0 d1 d2 d3 d4) t := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasDerivAt (fun s => ![f0 s, f1 s, f2 s, f3 s, f4 s]) ![d0, d1, d2, d3, d4] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact toEuc.hasFDerivAt.comp_hasDerivAt t hpi

private lemma deriv_smoothTransition_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    deriv Real.smoothTransition u = 0 := by
  have hdiff : DifferentiableAt ℝ Real.smoothTransition u :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by decide) u
  have hlim : Tendsto (fun t : ℝ => (Real.smoothTransition (u + t) - Real.smoothTransition u) / t)
      (𝓝[<] 0) (𝓝 (deriv Real.smoothTransition u)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono (s := Set.Iio (0 : ℝ)) (t := {0}ᶜ) (0 : ℝ) fun t ht => (Set.mem_Iio.mp ht).ne)
    refine h1.congr' (Filter.Eventually.of_forall fun t => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hzero : Tendsto (fun t : ℝ => (Real.smoothTransition (u + t) - Real.smoothTransition u) / t)
      (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [Real.smoothTransition.zero_of_nonpos hu,
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self, zero_div]
  exact tendsto_nhds_unique hlim hzero

private lemma deriv_birthRadBump_zero_of_ge {ρ s : ℝ} (hρ : 0 < ρ) (hs : ρ ^ 2 ≤ s) :
    deriv (birthRadBump ρ) s = 0 := by
  have hd_in : HasDerivAt (fun t : ℝ => (ρ ^ 2 - t) / (ρ ^ 2 / 2)) (-(2 / ρ ^ 2)) s := by
    have h1 : HasDerivAt (fun t : ℝ => ρ ^ 2 - t) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (ρ ^ 2)
    have h2 := h1.div_const (ρ ^ 2 / 2)
    have hval : (-1 : ℝ) / (ρ ^ 2 / 2) = -(2 / ρ ^ 2) := by field_simp [hρ.ne']
    rwa [hval] at h2
  have hd_tr : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((ρ ^ 2 - s) / (ρ ^ 2 / 2))) ((ρ ^ 2 - s) / (ρ ^ 2 / 2)) :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by decide) _).hasDerivAt
  have hd := hd_tr.comp s hd_in
  change deriv (Real.smoothTransition ∘ fun t : ℝ => (ρ ^ 2 - t) / (ρ ^ 2 / 2)) s = 0
  rw [hd.deriv, deriv_smoothTransition_zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]

private lemma exists_polar_angle {a b r : ℝ} (hr : 0 < r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ∃ θ : ℝ, a = r * Real.cos θ ∧ b = r * Real.sin θ := by
  have hle1 : -1 ≤ a / r := by
    rw [le_div_iff₀ hr]; nlinarith [sq_nonneg b]
  have hge1 : a / r ≤ 1 := by
    rw [div_le_iff₀ hr]; nlinarith [sq_nonneg b]
  have hcos_arc : Real.cos (Real.arccos (a / r)) = a / r := Real.cos_arccos hle1 hge1
  have hsin_arc : Real.sin (Real.arccos (a / r)) = |b| / r := by
    rw [Real.sin_arccos]
    have h1 : 1 - (a / r) ^ 2 = (b / r) ^ 2 := by field_simp [hr.ne']; linarith
    rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos (a / r), ?_, ?_⟩
    · rw [hcos_arc, mul_div_cancel₀ _ hr.ne']
    · rw [hsin_arc, abs_of_nonneg hb, mul_div_cancel₀ _ hr.ne']
  · refine ⟨-Real.arccos (a / r), ?_, ?_⟩
    · rw [Real.cos_neg, hcos_arc, mul_div_cancel₀ _ hr.ne']
    · rw [Real.sin_neg, hsin_arc, abs_of_neg (lt_of_not_ge hb)]
      field_simp [hr.ne']

/-- 1D autonomous repelling-equilibrium exclusion: if `w : ℝ → ℝ` solves `w'(t) = g'(w(t))` on
`[T, ∞)` with `w(t) → c` as `t → ∞`, `w(t) > a` on `[T, ∞)`, `g' < 0` on `(a, c)` and `g' > 0`
on `(c, ∞)`, then `w(T) = c`! -/
private lemma eq_of_repelling_ode_tendsto {w g' : ℝ → ℝ} {T a c : ℝ}
    (hw_d : ∀ t : ℝ, T ≤ t → HasDerivAt w (g' (w t)) t)
    (hw_gt : ∀ t : ℝ, T ≤ t → a < w t)
    (hg_neg : ∀ s : ℝ, a < s → s < c → g' s < 0)
    (hg_pos : ∀ s : ℝ, c < s → 0 < g' s)
    (hw_lim : Tendsto w atTop (𝓝 c)) :
    w T = c := by
  have hw_contOn : ContinuousOn w (Set.Ici T) := fun t ht =>
    (hw_d t ht).continuousAt.continuousWithinAt
  rcases lt_trichotomy (w T) c with hlt | heq | hgt
  · exfalso
    have hstay : ∀ t : ℝ, T ≤ t → w t ≤ w T := by
      intro t ht
      by_contra hbig; push Not at hbig
      let m : ℝ := (w T + min (w t) c) / 2
      have hm_gt : w T < m := by dsimp [m]; linarith [lt_min hbig hlt]
      have hm_lt : m < c := by dsimp [m]; linarith [min_le_right (w t) c]
      have hm_le_t : m ≤ w t := by dsimp [m]; linarith [min_le_left (w t) c, lt_min hbig hlt]
      let S : Set ℝ := {u ∈ Set.Icc T t | m ≤ w u}
      have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hm_le_t⟩
      have hS_cl : IsClosed S :=
        (hw_contOn.mono (fun u hu => (by exact hu.1))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset hS_cl (fun u hu => hu.1)
      obtain ⟨s₀, hs₀_S, hs₀_min⟩ := hS_cpt.exists_isMinOn hS_ne continuous_id.continuousOn
      have hs₀_gt : T < s₀ := lt_of_le_of_ne hs₀_S.1.1 fun h => by
        rw [← h] at hs₀_S; linarith [hs₀_S.2]
      have hmvt := exists_hasDerivAt_eq_slope w (fun u => g' (w u)) hs₀_gt
        (hw_contOn.mono fun u hu => hu.1)
        (fun u hu => hw_d u hu.1.le)
      rcases hmvt with ⟨ξ, hξ, hslope⟩
      have hξ_lt_m : w ξ < m := by
        by_contra hge; push Not at hge
        have hξ_S : ξ ∈ S := ⟨⟨hξ.1.le, hξ.2.le.trans hs₀_S.1.2⟩, hge⟩
        have hle_s₀ : s₀ ≤ ξ := hs₀_min hξ_S
        linarith [hξ.2]
      have hneg : g' (w ξ) < 0 := hg_neg (w ξ) (hw_gt ξ hξ.1.le) (lt_trans hξ_lt_m hm_lt)
      have hpos : 0 < (w s₀ - w T) / (s₀ - T) := div_pos (by linarith [hs₀_S.2]) (by linarith)
      linarith
    have hlim_le : c ≤ w T := le_of_tendsto hw_lim (Filter.eventually_ge_atTop T |>.mono hstay)
    linarith
  · exact heq
  · exfalso
    have hstay : ∀ t : ℝ, T ≤ t → w T ≤ w t := by
      intro t ht
      by_contra hsm; push Not at hsm
      let m : ℝ := (max (w t) c + w T) / 2
      have hm_lt : m < w T := by dsimp [m]; linarith [max_lt hsm hgt]
      have hm_gt : c < m := by dsimp [m]; linarith [le_max_right (w t) c]
      have hm_ge_t : w t ≤ m := by dsimp [m]; linarith [le_max_left (w t) c, max_lt hsm hgt]
      let S : Set ℝ := {u ∈ Set.Icc T t | w u ≤ m}
      have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hm_ge_t⟩
      have hS_cl : IsClosed S :=
        (hw_contOn.mono (fun u hu => (by exact hu.1))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset hS_cl (fun u hu => hu.1)
      obtain ⟨s₀, hs₀_S, hs₀_min⟩ := hS_cpt.exists_isMinOn hS_ne continuous_id.continuousOn
      have hs₀_gt : T < s₀ := lt_of_le_of_ne hs₀_S.1.1 fun h => by
        rw [← h] at hs₀_S; linarith [hs₀_S.2]
      have hmvt := exists_hasDerivAt_eq_slope w (fun u => g' (w u)) hs₀_gt
        (hw_contOn.mono fun u hu => hu.1)
        (fun u hu => hw_d u hu.1.le)
      rcases hmvt with ⟨ξ, hξ, hslope⟩
      have hξ_gt_m : m < w ξ := by
        by_contra hle; push Not at hle
        have hξ_S : ξ ∈ S := ⟨⟨hξ.1.le, hξ.2.le.trans hs₀_S.1.2⟩, hle⟩
        have hle_s₀ : s₀ ≤ ξ := hs₀_min hξ_S
        linarith [hξ.2]
      have hpos : 0 < g' (w ξ) := hg_pos (w ξ) (lt_trans hm_gt hξ_gt_m)
      have hneg : (w s₀ - w T) / (s₀ - T) < 0 := div_neg_of_neg_of_pos (by linarith [hs₀_S.2]) (by linarith)
      linarith
    have hlim_ge : w T ≤ c := ge_of_tendsto hw_lim (Filter.eventually_ge_atTop T |>.mono hstay)
    linarith

/-! ## Section 1 — Explicit `SO(2)`-Symmetric Gradient-Like Vector Field `birthGradVF` -/

section BirthGradVF

/-- Inner cutoff equal to `1` on `{r_⊥² ≤ ρ²/4, |y₂| ≤ ρ²/2 + 2δ}` and `0` outside
`{r_⊥² < 3ρ²/8, |y₂| < ρ² + 2δ}`. -/
def birthInnerCut (ρ δ : ℝ) (y : Euc5) : ℝ :=
  Real.smoothTransition ((3 * ρ ^ 2 / 8 - birthRPerpSq y) / (ρ ^ 2 / 8)) *
    (Real.smoothTransition (2 * (ρ ^ 2 + 2 * δ + y 2) / ρ ^ 2) *
     Real.smoothTransition (2 * (ρ ^ 2 + 2 * δ - y 2) / ρ ^ 2))

lemma contDiff_birthInnerCut (ρ δ : ℝ) : ContDiff ℝ ∞ (birthInnerCut ρ δ) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hrp : ContDiff ℝ ∞ birthRPerpSq :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have h1 : ContDiff ℝ ∞ (fun y : Euc5 => Real.smoothTransition ((3 * ρ ^ 2 / 8 - birthRPerpSq y) / (ρ ^ 2 / 8))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hrp).div_const _)
  have h2 : ContDiff ℝ ∞ (fun y : Euc5 => Real.smoothTransition (2 * (ρ ^ 2 + 2 * δ + y 2) / ρ ^ 2)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.add (hc 2))).div_const _)
  have h3 : ContDiff ℝ ∞ (fun y : Euc5 => Real.smoothTransition (2 * (ρ ^ 2 + 2 * δ - y 2) / ρ ^ 2)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub (hc 2))).div_const _)
  exact h1.mul (h2.mul h3)

lemma birthInnerCut_mem_Icc (ρ δ : ℝ) (y : Euc5) :
    birthInnerCut ρ δ y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold birthInnerCut
  have h1 := Real.smoothTransition.nonneg ((3 * ρ ^ 2 / 8 - birthRPerpSq y) / (ρ ^ 2 / 8))
  have h2 := Real.smoothTransition.nonneg (2 * (ρ ^ 2 + 2 * δ + y 2) / ρ ^ 2)
  have h3 := Real.smoothTransition.nonneg (2 * (ρ ^ 2 + 2 * δ - y 2) / ρ ^ 2)
  have h1' := Real.smoothTransition.le_one ((3 * ρ ^ 2 / 8 - birthRPerpSq y) / (ρ ^ 2 / 8))
  have h2' := Real.smoothTransition.le_one (2 * (ρ ^ 2 + 2 * δ + y 2) / ρ ^ 2)
  have h3' := Real.smoothTransition.le_one (2 * (ρ ^ 2 + 2 * δ - y 2) / ρ ^ 2)
  constructor
  · exact mul_nonneg h1 (mul_nonneg h2 h3)
  · have h23 : Real.smoothTransition (2 * (ρ ^ 2 + 2 * δ + y 2) / ρ ^ 2) *
        Real.smoothTransition (2 * (ρ ^ 2 + 2 * δ - y 2) / ρ ^ 2) ≤ 1 := by nlinarith
    nlinarith [mul_nonneg h2 h3]

lemma birthInnerCut_one_of_mem {ρ δ : ℝ} (hρ : 0 < ρ) {y : Euc5}
    (hr : birthRPerpSq y ≤ ρ ^ 2 / 4) (h2 : |y 2| ≤ ρ ^ 2 / 2 + 2 * δ) :
    birthInnerCut ρ δ y = 1 := by
  have habs := abs_le.mp h2
  unfold birthInnerCut
  have hA : (1 : ℝ) ≤ (3 * ρ ^ 2 / 8 - birthRPerpSq y) / (ρ ^ 2 / 8) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hB : (1 : ℝ) ≤ 2 * (ρ ^ 2 + 2 * δ + y 2) / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith [habs.1]
  have hC : (1 : ℝ) ≤ 2 * (ρ ^ 2 + 2 * δ - y 2) / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith [habs.2]
  rw [Real.smoothTransition.one_of_one_le hA, Real.smoothTransition.one_of_one_le hB,
    Real.smoothTransition.one_of_one_le hC, mul_one, mul_one]

lemma birthInnerCut_zero_of_out {ρ δ : ℝ} (hρ : 0 < ρ) {y : Euc5}
    (hy : 3 * ρ ^ 2 / 8 ≤ birthRPerpSq y ∨ ρ ^ 2 + 2 * δ ≤ |y 2|) :
    birthInnerCut ρ δ y = 0 := by
  unfold birthInnerCut
  rcases hy with hr | h2
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
      zero_mul]
  · rcases le_or_gt 0 (y 2) with hpos | hneg
    · rw [abs_of_nonneg hpos] at h2
      rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (ρ ^ 2 + 2 * δ - y 2) / ρ ^ 2)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero, mul_zero]
    · rw [abs_of_neg hneg] at h2
      rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (ρ ^ 2 + 2 * δ + y 2) / ρ ^ 2)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul, mul_zero]

/-- Exact decoupled inner gradient-like vector field on `{birthRPerpSq < ρ²/2}` whose integral
curves satisfy `y₀' = -2 y₀`, `y₁' = -2 y₁`, `w' = 1 + birthDerivShift (w / δ)`, `y₃' = 2 y₃`,
`y₄' = 2 y₄`! -/
def birthInnerVF (δ : ℝ) (y : Euc5) : Euc5 :=
  mkEuc5 (-2 * y 0) (-2 * y 1)
    (1 + birthDerivShift (birthXShift y / δ) + 4 * birthRPerpSq y) (2 * y 3) (2 * y 4)

lemma contDiff_birthInnerVF (δ : ℝ) : ContDiff ℝ ∞ (birthInnerVF δ) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hrp : ContDiff ℝ ∞ birthRPerpSq :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have hxs : ContDiff ℝ ∞ birthXShift :=
    ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
  exact contDiff_mkEuc5
    (contDiff_const.mul (hc 0))
    (contDiff_const.mul (hc 1))
    ((contDiff_const.add (contDiff_birthDerivShift.comp (hxs.div_const δ))).add (contDiff_const.mul hrp))
    (contDiff_const.mul (hc 3))
    (contDiff_const.mul (hc 4))

lemma contDiff_gradLocalBirth23Fun (ρ δ : ℝ) : ContDiff ℝ ∞ (gradLocalBirth23Fun ρ δ) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hrp : ContDiff ℝ ∞ birthRPerpSq :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have hxs : ContDiff ℝ ∞ birthXShift :=
    ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
  have hb : ContDiff ℝ ∞ (fun y => birthRadBump ρ (birthRPerpSq y)) :=
    (contDiff_birthRadBump ρ).comp hrp
  have hb' : ContDiff ℝ ∞ (fun y => deriv (birthRadBump ρ) (birthRPerpSq y)) :=
    (contDiffOn_univ.mp ((contDiff_birthRadBump ρ).contDiffOn.deriv_of_isOpen isOpen_univ (m := ∞) (by simp))).comp hrp
  have hd : ContDiff ℝ ∞ (fun y => δ * birthDelta (birthXShift y / δ)) :=
    contDiff_const.mul (contDiff_birthDelta.comp (hxs.div_const δ))
  have hd' : ContDiff ℝ ∞ (fun y => birthDerivShift (birthXShift y / δ)) :=
    contDiff_birthDerivShift.comp (hxs.div_const δ)
  exact contDiff_mkEuc5
    ((contDiff_const.mul ((hb'.mul hd).add (hb.mul hd'))).mul (hc 0))
    ((contDiff_const.mul ((hb'.mul hd).add (hb.mul hd'))).mul (hc 1))
    (contDiff_const.add (hb.mul hd'))
    ((contDiff_const.mul ((hb'.mul hd).sub (hb.mul hd'))).mul (hc 3))
    ((contDiff_const.mul ((hb'.mul hd).sub (hb.mul hd'))).mul (hc 4))

/-- Blended `SO(2)`-symmetric gradient-like vector field for `localBirth23Fun ρ δ` agreeing
identically with `e₂ = mkEuc5 0 0 1 0 0` outside `{r_⊥² ≤ ρ², |y₂| ≤ ρ² + 2δ}`. -/
def birthGradVF (ρ δ : ℝ) (y : Euc5) : Euc5 :=
  birthInnerCut ρ δ y • birthInnerVF δ y + (1 - birthInnerCut ρ δ y) • gradLocalBirth23Fun ρ δ y

lemma contDiff_birthGradVF (ρ δ : ℝ) : ContDiff ℝ ∞ (birthGradVF ρ δ) :=
  ((contDiff_birthInnerCut ρ δ).smul (contDiff_birthInnerVF δ)).add
    ((contDiff_const.sub (contDiff_birthInnerCut ρ δ)).smul (contDiff_gradLocalBirth23Fun ρ δ))

lemma gradLocalBirth23Fun_eq_e2_of_out {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {y : Euc5}
    (hy : ρ ^ 2 ≤ birthRPerpSq y ∨ ρ ^ 2 + 2 * δ ≤ |y 2|) :
    gradLocalBirth23Fun ρ δ y = mkEuc5 0 0 1 0 0 := by
  rcases hy with hr | h2
  · have hb : birthRadBump ρ (birthRPerpSq y) = 0 := birthRadBump_zero_of_ge hρ hr
    have hb' : deriv (birthRadBump ρ) (birthRPerpSq y) = 0 := deriv_birthRadBump_zero_of_ge hρ hr
    apply euc5_ext <;> simp [gradLocalBirth23Fun, hb, hb']
  · by_cases hr : ρ ^ 2 ≤ birthRPerpSq y
    · have hb : birthRadBump ρ (birthRPerpSq y) = 0 := birthRadBump_zero_of_ge hρ hr
      have hb' : deriv (birthRadBump ρ) (birthRPerpSq y) = 0 := deriv_birthRadBump_zero_of_ge hρ hr
      apply euc5_ext <;> simp [gradLocalBirth23Fun, hb, hb']
    · push Not at hr
      have h01 : y 0 ^ 2 + y 1 ^ 2 < ρ ^ 2 := by
        unfold birthRPerpSq at hr; linarith [sq_nonneg (y 3), sq_nonneg (y 4)]
      have h34 : y 3 ^ 2 + y 4 ^ 2 < ρ ^ 2 := by
        unfold birthRPerpSq at hr; linarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have hnn01 : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
      have hnn34 : 0 ≤ y 3 ^ 2 + y 4 ^ 2 := by positivity
      have hdd : birthDelta (birthXShift y / δ) = 0 ∧ birthDerivShift (birthXShift y / δ) = 0 := by
        rcases le_or_gt 0 (y 2) with h2pos | h2neg
        · rw [abs_of_nonneg h2pos] at h2
          have hdiv : 2 ≤ birthXShift y / δ := (le_div_iff₀ hδ).mpr (by unfold birthXShift; linarith)
          exact ⟨birthDelta_zero_of_two_le hdiv, birthDerivShift_zero_of_two_le hdiv⟩
        · rw [abs_of_neg h2neg] at h2
          have hdiv : birthXShift y / δ ≤ -1 := (div_le_iff₀ hδ).mpr (by unfold birthXShift; linarith)
          exact ⟨birthDelta_zero_of_le_neg_one hdiv, birthDerivShift_zero_of_le_neg_one hdiv⟩
      apply euc5_ext <;> simp [gradLocalBirth23Fun, hdd.1, hdd.2]

lemma birthGradVF_eq_e2_of_out {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {y : Euc5}
    (hy : ρ ^ 2 ≤ birthRPerpSq y ∨ ρ ^ 2 + 2 * δ ≤ |y 2|) :
    birthGradVF ρ δ y = mkEuc5 0 0 1 0 0 := by
  have hcut : birthInnerCut ρ δ y = 0 := birthInnerCut_zero_of_out hρ (by
    rcases hy with hr | h2
    · left; linarith [sq_nonneg ρ]
    · right; exact h2)
  rw [birthGradVF, hcut, zero_smul, zero_add, sub_zero, one_smul]
  exact gradLocalBirth23Fun_eq_e2_of_out hρ hδ hy

lemma birthGradVF_eq_e2_of_norm_ge {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {y : Euc5}
    (hy : ρ + ρ ^ 2 + 2 * δ ≤ ‖y‖) : birthGradVF ρ δ y = mkEuc5 0 0 1 0 0 := by
  apply birthGradVF_eq_e2_of_out hρ hδ
  by_contra hnot; push Not at hnot
  have hsq : ‖y‖ ^ 2 = birthRPerpSq y + y 2 ^ 2 := by rw [norm_sq_euc5]; unfold birthRPerpSq; ring
  have h2sq : y 2 ^ 2 < (ρ ^ 2 + 2 * δ) ^ 2 := by have := abs_lt.mp hnot.2; nlinarith
  have hnorm_sq : ‖y‖ ^ 2 < (ρ + (ρ ^ 2 + 2 * δ)) ^ 2 := by
    nlinarith [hnot.1, h2sq, mul_pos hρ (by positivity : 0 < ρ ^ 2 + 2 * δ)]
  have hle : (ρ + ρ ^ 2 + 2 * δ) ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  linarith

/-- Global Lipschitz constant of `birthGradVF ρ δ` (since `birthGradVF - e₂` is compactly supported!). -/
lemma exists_lipschitzWith_birthGradVF {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ K : ℝ≥0, LipschitzWith K (birthGradVF ρ δ) := by
  let diff : Euc5 → Euc5 := fun y => birthGradVF ρ δ y - mkEuc5 0 0 1 0 0
  have hdiff_cd : ContDiff ℝ 1 diff := ((contDiff_birthGradVF ρ δ).sub contDiff_const).of_le (by simp)
  have hdiff_van : ∀ y ∉ Metric.closedBall (0 : Euc5) (ρ + ρ ^ 2 + 2 * δ), diff y = 0 := fun y hy => by
    have hge : ρ + ρ ^ 2 + 2 * δ ≤ ‖y‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
    simp [diff, birthGradVF_eq_e2_of_norm_ge hρ hδ hge]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiff_vanish_outside hdiff_cd
    (isCompact_closedBall (0 : Euc5) (ρ + ρ ^ 2 + 2 * δ)) hdiff_van
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h := hK.dist_le_mul x y
  simpa [diff, dist_eq_norm] using h

/-- Exact directional derivative of `localBirth23Fun ρ δ` along `birthGradVF ρ δ` is nonnegative
everywhere and strictly positive off `{p₂, p₃}`! -/
theorem fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M) (hsmall : 8 * M * δ < ρ ^ 2) (y : Euc5) :
    0 ≤ fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y) ∧
    (0 < fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y) ↔
      y ≠ localBirth23_p2 δ ∧ y ≠ localBirth23_p3 δ) := by
  rw [(hasFDerivAt_localBirth23Fun ρ hδ y).fderiv, innerSL_apply_apply]
  have hμ := birthInnerCut_mem_Icc ρ δ y
  have hcrit := localBirth23Fun_critical_iff hρ hδ hM hsmall y
  rw [(hasFDerivAt_localBirth23Fun ρ hδ y).fderiv] at hcrit
  have hgrad_zero : gradLocalBirth23Fun ρ δ y = 0 ↔ y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ := by
    rw [← hcrit]
    constructor
    · intro h; rw [h, map_zero]
    · intro h
      have := congrArg (fun L => L (gradLocalBirth23Fun ρ δ y)) h
      simpa [innerSL_apply_apply] using this
  have hgg_nn : 0 ≤ inner ℝ (gradLocalBirth23Fun ρ δ y) (gradLocalBirth23Fun ρ δ y) :=
    real_inner_self_nonneg
  have hgg_pos : 0 < inner ℝ (gradLocalBirth23Fun ρ δ y) (gradLocalBirth23Fun ρ δ y) ↔
      y ≠ localBirth23_p2 δ ∧ y ≠ localBirth23_p3 δ := by
    rw [real_inner_self_pos, ne_eq, hgrad_zero, not_or]
  by_cases hμ0 : birthInnerCut ρ δ y = 0
  · rw [birthGradVF, hμ0, zero_smul, zero_add, sub_zero, one_smul]
    exact ⟨hgg_nn, hgg_pos⟩
  · have hμ_pos : 0 < birthInnerCut ρ δ y := lt_of_le_of_ne hμ.1 (Ne.symm hμ0)
    have hrp_lt : birthRPerpSq y < 3 * ρ ^ 2 / 8 := by
      by_contra hge; push Not at hge
      exact hμ0 (birthInnerCut_zero_of_out hρ (Or.inl hge))
    have hb1 : birthRadBump ρ (birthRPerpSq y) = 1 :=
      birthRadBump_one_of_le hρ (by linarith [sq_nonneg ρ])
    have hb'0 : deriv (birthRadBump ρ) (birthRPerpSq y) = 0 := by
      have hev : birthRadBump ρ =ᶠ[𝓝 (birthRPerpSq y)] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by linarith [sq_nonneg ρ] : birthRPerpSq y < ρ ^ 2 / 2))
          fun t ht => birthRadBump_one_of_le hρ (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const]
    have hgi : inner ℝ (gradLocalBirth23Fun ρ δ y) (birthInnerVF δ y) =
        (1 + birthDerivShift (birthXShift y / δ)) ^ 2 + 4 * birthRPerpSq y := by
      rw [inner_euc5]
      dsimp only [gradLocalBirth23Fun, birthInnerVF]
      rw [hb1, hb'0]
      simp only [birthRPerpSq, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
      ring
    have hgi_nn : 0 ≤ inner ℝ (gradLocalBirth23Fun ρ δ y) (birthInnerVF δ y) := by
      rw [hgi]; unfold birthRPerpSq; positivity
    have hgi_zero : (1 + birthDerivShift (birthXShift y / δ)) ^ 2 + 4 * birthRPerpSq y = 0 ↔
        y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ := by
      constructor
      · intro h0
        have hrp_nn : 0 ≤ birthRPerpSq y := by unfold birthRPerpSq; positivity
        have h1 : 1 + birthDerivShift (birthXShift y / δ) = 0 := by
          have hsq : (1 + birthDerivShift (birthXShift y / δ)) ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp hsq
        have h2 : birthRPerpSq y = 0 := by nlinarith [sq_nonneg (1 + birthDerivShift (birthXShift y / δ))]
        have hy0 : y 0 = 0 := by unfold birthRPerpSq at h2; nlinarith [sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (y 4)]
        have hy1 : y 1 = 0 := by unfold birthRPerpSq at h2; nlinarith [sq_nonneg (y 0), sq_nonneg (y 3), sq_nonneg (y 4)]
        have hy3 : y 3 = 0 := by unfold birthRPerpSq at h2; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 4)]
        have hy4 : y 4 = 0 := by unfold birthRPerpSq at h2; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 3)]
        have hxs : birthXShift y = y 2 := by simp [birthXShift, hy0, hy1, hy3, hy4]
        rw [hxs] at h1
        rcases (one_add_birthDerivShift_eq_zero_iff (y 2 / δ)).mp h1 with hneg | hpos
        · right
          have hy2 : y 2 = -(3 * δ / 4) := by have := (div_eq_iff hδ.ne').mp hneg; linarith
          exact euc5_ext hy0 hy1 hy2 hy3 hy4
        · left
          have hy2 : y 2 = 3 * δ / 4 := by have := (div_eq_iff hδ.ne').mp hpos; linarith
          exact euc5_ext hy0 hy1 hy2 hy3 hy4
      · rintro (rfl | rfl)
        · have hrp0 : birthRPerpSq (localBirth23_p2 δ) = 0 := by simp [birthRPerpSq, localBirth23_p2]
          have hxs : birthXShift (localBirth23_p2 δ) / δ = 3 / 4 := by
            simp [birthXShift, localBirth23_p2]; field_simp [hδ.ne']
          rw [hrp0, hxs, (one_add_birthDerivShift_eq_zero_iff _).mpr (Or.inr rfl)]; norm_num
        · have hrp0 : birthRPerpSq (localBirth23_p3 δ) = 0 := by simp [birthRPerpSq, localBirth23_p3]
          have hxs : birthXShift (localBirth23_p3 δ) / δ = -(3 / 4) := by
            simp [birthXShift, localBirth23_p3]; field_simp [hδ.ne']
          rw [hrp0, hxs, (one_add_birthDerivShift_eq_zero_iff _).mpr (Or.inl rfl)]; norm_num
    have hgi_pos : 0 < inner ℝ (gradLocalBirth23Fun ρ δ y) (birthInnerVF δ y) ↔
        y ≠ localBirth23_p2 δ ∧ y ≠ localBirth23_p3 δ := by
      rw [hgi, lt_iff_le_and_ne]
      have hnn : 0 ≤ (1 + birthDerivShift (birthXShift y / δ)) ^ 2 + 4 * birthRPerpSq y := by
        unfold birthRPerpSq; positivity
      rw [and_iff_right hnn, ne_comm, ne_eq, hgi_zero, not_or]
    have hlin : inner ℝ (gradLocalBirth23Fun ρ δ y) (birthGradVF ρ δ y) =
        birthInnerCut ρ δ y * inner ℝ (gradLocalBirth23Fun ρ δ y) (birthInnerVF δ y) +
        (1 - birthInnerCut ρ δ y) * inner ℝ (gradLocalBirth23Fun ρ δ y) (gradLocalBirth23Fun ρ δ y) := by
      rw [birthGradVF, inner_add_right, inner_smul_right, inner_smul_right]
    rw [hlin]
    refine ⟨add_nonneg (mul_nonneg hμ.1 hgi_nn) (mul_nonneg (by linarith [hμ.2]) hgg_nn), ?_⟩
    constructor
    · intro hpos
      by_contra hnot
      have hcrit' : y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ := by
        by_contra hnor; push Not at hnor; exact hnot hnor
      have hnot_ne : ¬ (y ≠ localBirth23_p2 δ ∧ y ≠ localBirth23_p3 δ) := fun ⟨h2, h3⟩ => hcrit'.elim h2 h3
      have h1 : inner ℝ (gradLocalBirth23Fun ρ δ y) (birthInnerVF δ y) = 0 := by
        have hnp : ¬ (0 < inner ℝ (gradLocalBirth23Fun ρ δ y) (birthInnerVF δ y)) := hgi_pos.not.mpr hnot_ne
        linarith
      have h2 : inner ℝ (gradLocalBirth23Fun ρ δ y) (gradLocalBirth23Fun ρ δ y) = 0 := by
        have hnp : ¬ (0 < inner ℝ (gradLocalBirth23Fun ρ δ y) (gradLocalBirth23Fun ρ δ y)) := hgg_pos.not.mpr hnot_ne
        linarith
      rw [h1, h2] at hpos; linarith
    · intro hne
      have h1 : 0 < inner ℝ (gradLocalBirth23Fun ρ δ y) (birthInnerVF δ y) := hgi_pos.mpr hne
      have h2 : 0 ≤ (1 - birthInnerCut ρ δ y) * inner ℝ (gradLocalBirth23Fun ρ δ y) (gradLocalBirth23Fun ρ δ y) :=
        mul_nonneg (by linarith [hμ.2]) hgg_nn
      nlinarith

/-- `SO(2)` rotation in the `(y₀, y₁)` plane. -/
def rot01 (θ : ℝ) (y : Euc5) : Euc5 :=
  mkEuc5 (Real.cos θ * y 0 - Real.sin θ * y 1)
    (Real.sin θ * y 0 + Real.cos θ * y 1) (y 2) (y 3) (y 4)

/-- Reflection `(y₀, y₁) ↦ (y₀, -y₁)` in `ℝ⁵`. -/
def refl1 (y : Euc5) : Euc5 :=
  mkEuc5 (y 0) (-y 1) (y 2) (y 3) (y 4)

/-- Reflection `(y₃, y₄) ↦ (-y₃, -y₄)` in `ℝ⁵`. -/
def refl34 (y : Euc5) : Euc5 :=
  mkEuc5 (y 0) (y 1) (y 2) (-y 3) (-y 4)

lemma norm_rot01 (θ : ℝ) (y : Euc5) : ‖rot01 θ y‖ = ‖y‖ := by
  have hsq : ‖rot01 θ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc5]
    simp only [rot01, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [norm_nonneg (rot01 θ y), norm_nonneg y]

lemma norm_refl1 (y : Euc5) : ‖refl1 y‖ = ‖y‖ := by
  have hsq : ‖refl1 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc5]
    simp only [refl1, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; ring
  nlinarith [norm_nonneg (refl1 y), norm_nonneg y]

lemma norm_refl34 (y : Euc5) : ‖refl34 y‖ = ‖y‖ := by
  have hsq : ‖refl34 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc5]
    simp only [refl34, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; ring
  nlinarith [norm_nonneg (refl34 y), norm_nonneg y]

lemma birthRPerpSq_rot01 (θ : ℝ) (y : Euc5) : birthRPerpSq (rot01 θ y) = birthRPerpSq y := by
  simp only [birthRPerpSq, rot01, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma birthXShift_rot01 (θ : ℝ) (y : Euc5) : birthXShift (rot01 θ y) = birthXShift y := by
  simp only [birthXShift, rot01, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma localBirth23Fun_rot01 (ρ δ θ : ℝ) (y : Euc5) :
    localBirth23Fun ρ δ (rot01 θ y) = localBirth23Fun ρ δ y := by
  unfold localBirth23Fun
  rw [birthRPerpSq_rot01, birthXShift_rot01]; rfl

/-- `rot01` is linear. Stated for arbitrary vectors, so that the kernel never unfolds explicit coordinates. -/
private lemma rot01_comb (θ : ℝ) (a b : ℝ) (u v : Euc5) :
    a • rot01 θ u + b • rot01 θ v = rot01 θ (a • u + b • v) := by
  apply euc5_ext <;> simp [rot01] <;> ring

/-- `refl1` is linear. Stated for arbitrary vectors, so that the kernel never unfolds explicit coordinates. -/
private lemma refl1_comb (a b : ℝ) (u v : Euc5) :
    a • refl1 u + b • refl1 v = refl1 (a • u + b • v) := by
  apply euc5_ext <;> simp [refl1] <;> ring

/-- `refl34` is linear. Stated for arbitrary vectors, so that the kernel never unfolds explicit coordinates. -/
private lemma refl34_comb (a b : ℝ) (u v : Euc5) :
    a • refl34 u + b • refl34 v = refl34 (a • u + b • v) := by
  apply euc5_ext <;> simp [refl34] <;> ring

/-- `rot01` commutes with this shape of vector field. Stated for arbitrary coefficients, so that the kernel never
unfolds the explicit formulas. -/
private lemma rot01_form (θ : ℝ) (a c d : ℝ) (y : Euc5) :
    mkEuc5 (a * rot01 θ y 0) (a * rot01 θ y 1) c (d * rot01 θ y 3) (d * rot01 θ y 4) =
      rot01 θ (mkEuc5 (a * y 0) (a * y 1) c (d * y 3) (d * y 4)) := by
  apply euc5_ext <;> simp [rot01] <;> ring

lemma birthGradVF_rot01 (ρ δ θ : ℝ) (y : Euc5) :
    birthGradVF ρ δ (rot01 θ y) = rot01 θ (birthGradVF ρ δ y) := by
  have hcut : birthInnerCut ρ δ (rot01 θ y) = birthInnerCut ρ δ y := by
    unfold birthInnerCut; rw [birthRPerpSq_rot01]; rfl
  have hinner : birthInnerVF δ (rot01 θ y) = rot01 θ (birthInnerVF δ y) := by
    unfold birthInnerVF; rw [birthXShift_rot01, birthRPerpSq_rot01]
    exact rot01_form _ _ _ _ _
  have hgrad : gradLocalBirth23Fun ρ δ (rot01 θ y) = rot01 θ (gradLocalBirth23Fun ρ δ y) := by
    unfold gradLocalBirth23Fun; rw [birthRPerpSq_rot01, birthXShift_rot01]
    exact rot01_form _ _ _ _ _
  unfold birthGradVF
  rw [hcut, hinner, hgrad]
  exact rot01_comb _ _ _ _ _

/-- `refl1` commutes with this shape of vector field. Stated for arbitrary coefficients, so that the kernel never
unfolds the explicit formulas. -/
private lemma refl1_form (a c d : ℝ) (y : Euc5) :
    mkEuc5 (a * refl1 y 0) (a * refl1 y 1) c (d * refl1 y 3) (d * refl1 y 4) =
      refl1 (mkEuc5 (a * y 0) (a * y 1) c (d * y 3) (d * y 4)) := by
  apply euc5_ext <;> simp [refl1] <;> ring

lemma birthGradVF_refl1 (ρ δ : ℝ) (y : Euc5) :
    birthGradVF ρ δ (refl1 y) = refl1 (birthGradVF ρ δ y) := by
  have hrp : birthRPerpSq (refl1 y) = birthRPerpSq y := by simp [birthRPerpSq, refl1]
  have hxs : birthXShift (refl1 y) = birthXShift y := by simp [birthXShift, refl1]
  have hcut : birthInnerCut ρ δ (refl1 y) = birthInnerCut ρ δ y := by
    unfold birthInnerCut; rw [hrp]; rfl
  have hinner : birthInnerVF δ (refl1 y) = refl1 (birthInnerVF δ y) := by
    unfold birthInnerVF; rw [hxs, hrp]
    exact refl1_form _ _ _ _
  have hgrad : gradLocalBirth23Fun ρ δ (refl1 y) = refl1 (gradLocalBirth23Fun ρ δ y) := by
    unfold gradLocalBirth23Fun; rw [hrp, hxs]
    exact refl1_form _ _ _ _
  unfold birthGradVF
  rw [hcut, hinner, hgrad]
  exact refl1_comb _ _ _ _

/-- `refl34` commutes with this shape of vector field. Stated for arbitrary coefficients, so that the kernel never
unfolds the explicit formulas. -/
private lemma refl34_form (a c d : ℝ) (y : Euc5) :
    mkEuc5 (a * refl34 y 0) (a * refl34 y 1) c (d * refl34 y 3) (d * refl34 y 4) =
      refl34 (mkEuc5 (a * y 0) (a * y 1) c (d * y 3) (d * y 4)) := by
  apply euc5_ext <;> simp [refl34] <;> ring

lemma birthGradVF_refl34 (ρ δ : ℝ) (y : Euc5) :
    birthGradVF ρ δ (refl34 y) = refl34 (birthGradVF ρ δ y) := by
  have hrp : birthRPerpSq (refl34 y) = birthRPerpSq y := by simp [birthRPerpSq, refl34]
  have hxs : birthXShift (refl34 y) = birthXShift y := by simp [birthXShift, refl34]
  have hcut : birthInnerCut ρ δ (refl34 y) = birthInnerCut ρ δ y := by
    unfold birthInnerCut; rw [hrp]; rfl
  have hinner : birthInnerVF δ (refl34 y) = refl34 (birthInnerVF δ y) := by
    unfold birthInnerVF; rw [hxs, hrp]
    exact refl34_form _ _ _ _
  have hgrad : gradLocalBirth23Fun ρ δ (refl34 y) = refl34 (gradLocalBirth23Fun ρ δ y) := by
    unfold gradLocalBirth23Fun; rw [hrp, hxs]
    exact refl34_form _ _ _ _
  unfold birthGradVF
  rw [hcut, hinner, hgrad]
  exact refl34_comb _ _ _ _

/-- Sign of `1 + birthDerivShift s` on `(-3/4, 3/4)` (`< 0`) and on `(3/4, ∞)` (`> 0`). -/
private lemma one_add_birthDerivShift_neg_of_Ioo {s : ℝ} (h1 : -(3 / 4 : ℝ) < s) (h2 : s < 3 / 4) :
    1 + birthDerivShift s < 0 := by
  have hout : birthBumpOut s = 0 := birthBumpOut_zero_of_le_one (by linarith)
  rw [birthDerivShift, hout, mul_zero, add_zero]
  by_cases hle : s ≤ -(1 / 2 : ℝ)
  · rw [birthBumpIn_eq_left (by linarith)]
    have hlt : Real.smoothTransition (1 / 2) < Real.smoothTransition (2 * (1 + s)) :=
      DiffTop.strictMonoOn_smoothTransition ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [smoothTransition_half] at hlt; linarith
  · by_cases hge : (1 / 2 : ℝ) ≤ s
    · rw [birthBumpIn_eq_right (by linarith)]
      have hlt : Real.smoothTransition (1 / 2) < Real.smoothTransition (2 * (1 - s)) :=
        DiffTop.strictMonoOn_smoothTransition ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [smoothTransition_half] at hlt; linarith
    · rw [birthBumpIn_one_of_mem_Icc ⟨le_of_not_ge hle, le_of_not_ge hge⟩]; norm_num

private lemma one_add_birthDerivShift_pos_of_gt {s : ℝ} (h : (3 / 4 : ℝ) < s) :
    0 < 1 + birthDerivShift s := by
  by_contra hle; push Not at hle
  have hne : ∀ u : ℝ, (3 / 4 : ℝ) < u → 1 + birthDerivShift u ≠ 0 := fun u hu h0 => by
    rcases (one_add_birthDerivShift_eq_zero_iff u).mp h0 with rfl | rfl <;> linarith
  have hcont : Continuous (fun u : ℝ => 1 + birthDerivShift u) :=
    continuous_const.add contDiff_birthDerivShift.continuous
  have h2_val : 1 + birthDerivShift 2 = 1 := by rw [birthDerivShift_zero_of_two_le le_rfl]; norm_num
  rcases le_or_gt s 2 with hs2 | hs2
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hs2 hcont.continuousOn ⟨hle, by linarith⟩
    exact hne u (lt_of_lt_of_le h hu.1) hu0
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs2.le hcont.continuousOn ⟨hle, by linarith⟩
    exact hne u (by linarith [hu.1]) hu0

/-- Value ordering & bounds for the two born critical points `p₂, p₃`. -/
lemma localBirth23Fun_crit_bounds {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    -(11 * δ / 4) ≤ localBirth23Fun ρ δ (localBirth23_p2 δ) ∧
    localBirth23Fun ρ δ (localBirth23_p2 δ) < localBirth23Fun ρ δ (localBirth23_p3 δ) ∧
    localBirth23Fun ρ δ (localBirth23_p3 δ) ≤ 3 * δ / 4 := by
  have hp2 : localBirth23Fun ρ δ (localBirth23_p2 δ) = 3 * δ / 4 + δ * birthDelta (3 / 4) := by
    unfold localBirth23Fun
    have hrp : birthRPerpSq (localBirth23_p2 δ) = 0 := by simp [birthRPerpSq, localBirth23_p2]
    have hxs : birthXShift (localBirth23_p2 δ) / δ = 3 / 4 := by
      simp [birthXShift, localBirth23_p2]; field_simp [hδ.ne']
    rw [hrp, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs]; rfl
  have hp3 : localBirth23Fun ρ δ (localBirth23_p3 δ) = -(3 * δ / 4) + δ * birthDelta (-(3 / 4)) := by
    unfold localBirth23Fun
    have hrp : birthRPerpSq (localBirth23_p3 δ) = 0 := by simp [birthRPerpSq, localBirth23_p3]
    have hxs : birthXShift (localBirth23_p3 δ) / δ = -(3 / 4) := by
      simp [birthXShift, localBirth23_p3]; field_simp [hδ.ne']
    rw [hrp, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs]; rfl
  have hint : ∀ a b : ℝ, IntervalIntegrable birthDerivShift volume a b := fun a b =>
    contDiff_birthDerivShift.continuous.intervalIntegrable a b
  have hge_p2 : -(7 / 2 : ℝ) ≤ birthDelta (3 / 4) := by
    unfold birthDelta
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 3 / 4)
      ((continuous_const (y := (-2 : ℝ))).intervalIntegrable _ _) (hint (-1) (3 / 4))
      (fun t ht => by
        rw [birthDerivShift, birthBumpOut_zero_of_le_one (by linarith [ht.2]), mul_zero, add_zero]
        linarith [birthBumpIn_le_one t])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hle_p3 : birthDelta (-(3 / 4)) ≤ 0 := by
    unfold birthDelta
    have hnn : 0 ≤ ∫ t in (-1 : ℝ)..(-(3 / 4)), -birthDerivShift t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht => by
        rw [birthDerivShift, birthBumpOut_zero_of_le_one (by linarith [ht.2]), mul_zero, add_zero]
        linarith [birthBumpIn_nonneg t]
    rw [intervalIntegral.integral_neg] at hnn; linarith
  have hdiff : birthDelta (3 / 4) - birthDelta (-(3 / 4)) ≤ -(2 : ℝ) := by
    have hadd : birthDelta (-(3 / 4)) + ∫ t in (-(3 / 4) : ℝ)..(3 / 4), birthDerivShift t =
        birthDelta (3 / 4) :=
      intervalIntegral.integral_add_adjacent_intervals (hint (-1) (-(3 / 4))) (hint (-(3 / 4)) (3 / 4))
    have h1 : ∫ t in (-(3 / 4) : ℝ)..(-(1 / 2)), birthDerivShift t ≤ 0 := by
      have hnn : 0 ≤ ∫ t in (-(3 / 4) : ℝ)..(-(1 / 2)), -birthDerivShift t :=
        intervalIntegral.integral_nonneg (by norm_num) fun t ht => by
          rw [birthDerivShift, birthBumpOut_zero_of_le_one (by linarith [ht.2]), mul_zero, add_zero]
          linarith [birthBumpIn_nonneg t]
      rw [intervalIntegral.integral_neg] at hnn; linarith
    have h2 : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), birthDerivShift t = -2 := by
      have heq : EqOn birthDerivShift (fun _ => (-2 : ℝ)) (Set.uIcc (-(1 / 2) : ℝ) (1 / 2)) := fun t ht => by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        rw [birthDerivShift, birthBumpIn_one_of_mem_Icc ht,
          birthBumpOut_zero_of_le_one (by linarith [ht.2])]; ring
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]; norm_num
    have h3 : ∫ t in (1 / 2 : ℝ)..(3 / 4), birthDerivShift t ≤ 0 := by
      have hnn : 0 ≤ ∫ t in (1 / 2 : ℝ)..(3 / 4), -birthDerivShift t :=
        intervalIntegral.integral_nonneg (by norm_num) fun t ht => by
          rw [birthDerivShift, birthBumpOut_zero_of_le_one (by linarith [ht.2]), mul_zero, add_zero]
          linarith [birthBumpIn_nonneg t]
      rw [intervalIntegral.integral_neg] at hnn; linarith
    have hsum1 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-(3 / 4)) (-(1 / 2))) (hint (-(1 / 2)) (1 / 2))
    have hsum2 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-(3 / 4)) (1 / 2)) (hint (1 / 2) (3 / 4))
    linarith
  rw [hp2, hp3]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma abs_localBirth23Fun_sub_proj2_le {ρ δ : ℝ} (hδ : 0 < δ) (y : Euc5) :
    |localBirth23Fun ρ δ y - y 2| ≤ 4 * δ := by
  unfold localBirth23Fun
  rw [show y 2 + birthRadBump ρ (birthRPerpSq y) * (δ * birthDelta (birthXShift y / δ)) - y 2 =
    birthRadBump ρ (birthRPerpSq y) * (δ * birthDelta (birthXShift y / δ)) by ring,
    abs_mul, abs_mul, abs_of_pos hδ]
  have hb_nn : 0 ≤ birthRadBump ρ (birthRPerpSq y) := Real.smoothTransition.nonneg _
  have hb_le : birthRadBump ρ (birthRPerpSq y) ≤ 1 := Real.smoothTransition.le_one _
  rw [abs_of_nonneg hb_nn]
  calc birthRadBump ρ (birthRPerpSq y) * (δ * |birthDelta (birthXShift y / δ)|)
      ≤ 1 * (δ * 4) := mul_le_mul hb_le (mul_le_mul_of_nonneg_left (abs_birthDelta_le_four _) hδ.le)
        (by positivity) zero_le_one
    _ = 4 * δ := by ring

private def birthRadCut (R : ℝ) (y : Euc5) : ℝ :=
  Real.smoothTransition (((R + 1) ^ 2 - ‖y‖ ^ 2) / ((R + 1) ^ 2 - R ^ 2))

private lemma contDiff_birthRadCut (R : ℝ) : ContDiff ℝ ∞ (birthRadCut R) := by
  have hnsq : ContDiff ℝ ∞ (fun y : Euc5 => ‖y‖ ^ 2) := by
    have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
    have heq : (fun y : Euc5 => ‖y‖ ^ 2) = fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 :=
      funext norm_sq_euc5
    rw [heq]
    exact (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq).div_const _)

private lemma birthRadCut_one {R : ℝ} (hR : 0 < R) {y : Euc5} (hy : ‖y‖ ≤ R) :
    birthRadCut R y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith)]; nlinarith [norm_nonneg y]

private lemma birthRadCut_zero {R : ℝ} (hR : 0 < R) {y : Euc5} (hy : R + 1 ≤ ‖y‖) :
    birthRadCut R y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg y]) (by nlinarith)

private def birthCompactVF (ρ δ R : ℝ) (hR : 0 < R) : SmoothCompactVF 5 where
  V := fun y => birthRadCut R y • birthGradVF ρ δ y
  supp := Metric.closedBall (0 : Euc5) (R + 1)
  isCompact_supp := isCompact_closedBall 0 (R + 1)
  contDiff_V := (contDiff_birthRadCut R).smul (contDiff_birthGradVF ρ δ)
  vanish_outside := fun y hy => by
    have hge : R + 1 ≤ ‖y‖ := by simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
    rw [birthRadCut_zero hR hge, zero_smul]

private lemma birthCompactVF_flow_rot01 (ρ δ R : ℝ) (hR : 0 < R) (t θ : ℝ) (y : Euc5) :
    (birthCompactVF ρ δ R hR).flow t (rot01 θ y) = rot01 θ ((birthCompactVF ρ δ R hR).flow t y) := by
  let rotCLM : Euc5 →L[ℝ] Euc5 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := rot01 θ
         map_add' := fun u v => by apply euc5_ext <;> simp [rot01] <;> ring
         map_smul' := fun r v => by apply euc5_ext <;> simp [rot01] <;> ring } : Euc5 →ₗ[ℝ] Euc5)
  have hWb_rot : ∀ z, (birthCompactVF ρ δ R hR).V (rot01 θ z) = rot01 θ ((birthCompactVF ρ δ R hR).V z) := fun z => by
    have hb : birthRadCut R (rot01 θ z) = birthRadCut R z := by simp only [birthRadCut, norm_rot01]
    change birthRadCut R (rot01 θ z) • birthGradVF ρ δ (rot01 θ z) = rot01 θ (birthRadCut R z • birthGradVF ρ δ z)
    rw [hb, birthGradVF_rot01]
    apply euc5_ext <;> simp [rot01] <;> ring
  have hfun : (fun τ => rot01 θ ((birthCompactVF ρ δ R hR).flow τ y)) =
      fun τ => (birthCompactVF ρ δ R hR).flow τ (rot01 θ y) :=
    (birthCompactVF ρ δ R hR).flow_unique (by simp [(birthCompactVF ρ δ R hR).flow_zero]) fun s => by
      have h1 := rotCLM.hasFDerivAt.comp_hasDerivAt s ((birthCompactVF ρ δ R hR).flow_hasDerivAt s y)
      change HasDerivAt (fun τ => rot01 θ ((birthCompactVF ρ δ R hR).flow τ y))
        (rot01 θ ((birthCompactVF ρ δ R hR).V ((birthCompactVF ρ δ R hR).flow s y))) s at h1
      rwa [← hWb_rot] at h1
  exact (congrFun hfun t).symm

private lemma birthCompactVF_flow_refl1 (ρ δ R : ℝ) (hR : 0 < R) (t : ℝ) (y : Euc5) :
    (birthCompactVF ρ δ R hR).flow t (refl1 y) = refl1 ((birthCompactVF ρ δ R hR).flow t y) := by
  let reflCLM : Euc5 →L[ℝ] Euc5 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := refl1
         map_add' := fun u v => by apply euc5_ext <;> simp [refl1]; ring
         map_smul' := fun r v => by apply euc5_ext <;> simp [refl1] } : Euc5 →ₗ[ℝ] Euc5)
  have hWb_refl : ∀ z, (birthCompactVF ρ δ R hR).V (refl1 z) = refl1 ((birthCompactVF ρ δ R hR).V z) := fun z => by
    have hb : birthRadCut R (refl1 z) = birthRadCut R z := by simp only [birthRadCut, norm_refl1]
    change birthRadCut R (refl1 z) • birthGradVF ρ δ (refl1 z) = refl1 (birthRadCut R z • birthGradVF ρ δ z)
    rw [hb, birthGradVF_refl1]
    apply euc5_ext <;> simp [refl1]
  have hfun : (fun τ => refl1 ((birthCompactVF ρ δ R hR).flow τ y)) =
      fun τ => (birthCompactVF ρ δ R hR).flow τ (refl1 y) :=
    (birthCompactVF ρ δ R hR).flow_unique (by simp [(birthCompactVF ρ δ R hR).flow_zero]) fun s => by
      have h1 := reflCLM.hasFDerivAt.comp_hasDerivAt s ((birthCompactVF ρ δ R hR).flow_hasDerivAt s y)
      change HasDerivAt (fun τ => refl1 ((birthCompactVF ρ δ R hR).flow τ y))
        (refl1 ((birthCompactVF ρ δ R hR).V ((birthCompactVF ρ δ R hR).flow s y))) s at h1
      rwa [← hWb_refl] at h1
  exact (congrFun hfun t).symm

private lemma birthCompactVF_flow_refl34 (ρ δ R : ℝ) (hR : 0 < R) (t : ℝ) (y : Euc5) :
    (birthCompactVF ρ δ R hR).flow t (refl34 y) = refl34 ((birthCompactVF ρ δ R hR).flow t y) := by
  let r34CLM : Euc5 →L[ℝ] Euc5 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := refl34
         map_add' := fun u v => by apply euc5_ext <;> simp [refl34] <;> ring
         map_smul' := fun r v => by apply euc5_ext <;> simp [refl34] } : Euc5 →ₗ[ℝ] Euc5)
  have hWb_r34 : ∀ z, (birthCompactVF ρ δ R hR).V (refl34 z) = refl34 ((birthCompactVF ρ δ R hR).V z) := fun z => by
    have hb : birthRadCut R (refl34 z) = birthRadCut R z := by simp only [birthRadCut, norm_refl34]
    change birthRadCut R (refl34 z) • birthGradVF ρ δ (refl34 z) = refl34 (birthRadCut R z • birthGradVF ρ δ z)
    rw [hb, birthGradVF_refl34]
    apply euc5_ext <;> simp [refl34]
  have hfun : (fun τ => refl34 ((birthCompactVF ρ δ R hR).flow τ y)) =
      fun τ => (birthCompactVF ρ δ R hR).flow τ (refl34 y) :=
    (birthCompactVF ρ δ R hR).flow_unique (by simp [(birthCompactVF ρ δ R hR).flow_zero]) fun s => by
      have h1 := r34CLM.hasFDerivAt.comp_hasDerivAt s ((birthCompactVF ρ δ R hR).flow_hasDerivAt s y)
      change HasDerivAt (fun τ => refl34 ((birthCompactVF ρ δ R hR).flow τ y))
        (refl34 ((birthCompactVF ρ δ R hR).V ((birthCompactVF ρ δ R hR).flow s y))) s at h1
      rwa [← hWb_r34] at h1
  exact (congrFun hfun t).symm

set_option maxHeartbeats 800000 in
/-- **Exact Bottom Attaching Circle Theorem for `birthGradVF ρ δ`**:
At the completely unmodified bottom level `c_below := -(ρ² + 7δ)` (where `localBirth23Fun = y 2`
and `birthGradVF = e₂` identically on a neighborhood of `{y 2 = c_below}`!), there exists an
explicit radius `r_bot ∈ (0, ρ)` such that:
1. For EVERY `θ : ℝ`, there is a forward integral curve `γ` of `birthGradVF ρ δ` on `[0, ∞)`
   starting at `mkEuc5 (r_bot * cos θ) (r_bot * sin θ) c_below 0 0`, staying inside
   `{birthRPerpSq < ρ², |y 2| ≤ ρ² + 11δ}` for all `t ≥ 0`, and converging to `localBirth23_p2 δ`!
2. Conversely, ANY integral curve `α : ℝ → Euc5` of `birthGradVF ρ δ` on `[0, ∞)` with
   `localBirth23Fun ρ δ (α 0) = c_below` and `Tendsto α atTop (𝓝 (localBirth23_p2 δ))` satisfies
   `α 0 2 = c_below`, `α 0 3 = 0`, `α 0 4 = 0`, and `α 0 0 ^ 2 + α 0 1 ^ 2 = r_bot ^ 2`! -/
theorem exists_birthGradVF_bottom_round_circle {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (hsmall : 8 * M * δ < ρ ^ 2) (hδρ : 40 * δ < ρ ^ 2) :
    let c_below : ℝ := -(ρ ^ 2 + 7 * δ)
    ∃ r_bot : ℝ, 0 < r_bot ∧ r_bot < ρ ∧
      (∀ θ : ℝ, ∃ γ : ℝ → Euc5,
        γ 0 = mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) c_below 0 0 ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (birthGradVF ρ δ (γ t)) t) ∧
        (∀ t : ℝ, 0 ≤ t → birthRPerpSq (γ t) < ρ ^ 2 ∧ |γ t 2| ≤ ρ ^ 2 + 11 * δ) ∧
        Tendsto γ atTop (𝓝 (localBirth23_p2 δ))) ∧
      (∀ α : ℝ → Euc5,
        (∀ t : ℝ, 0 ≤ t → HasDerivAt α (birthGradVF ρ δ (α t)) t) →
        localBirth23Fun ρ δ (α 0) = c_below →
        Tendsto α atTop (𝓝 (localBirth23_p2 δ)) →
        α 0 2 = c_below ∧ α 0 3 = 0 ∧ α 0 4 = 0 ∧ α 0 0 ^ 2 + α 0 1 ^ 2 = r_bot ^ 2) := by
  intro c_below
  let c_p2 : ℝ := localBirth23Fun ρ δ (localBirth23_p2 δ)
  have hcb := localBirth23Fun_crit_bounds hρ hδ
  let ε_mid : ℝ := c_p2 - (-4 * δ)
  have hε_pos : 0 < ε_mid := by dsimp [ε_mid, c_p2]; linarith [hcb.1]
  have hε_le : ε_mid ≤ 19 * δ / 4 := by dsimp [ε_mid, c_p2]; linarith [hcb.2.1, hcb.2.2]
  have hε_small : ε_mid < ρ ^ 2 / 8 := by linarith
  obtain ⟨K_bg, hK_bg⟩ := exists_lipschitzWith_birthGradVF hρ hδ
  let R_big : ℝ := 2 * (ρ + ρ ^ 2 + 12 * δ) + 2
  have hRbig_pos : 0 < R_big := by dsimp [R_big]; positivity
  let W_b : SmoothCompactVF 5 := birthCompactVF ρ δ R_big hRbig_pos
  have hWb_eq : ∀ y : Euc5, ‖y‖ ≤ R_big → W_b.V y = birthGradVF ρ δ y := fun y hy => by
    change birthRadCut R_big y • birthGradVF ρ δ y = birthGradVF ρ δ y
    rw [birthRadCut_one hRbig_pos hy, one_smul]
  have hflow_rot : ∀ t θ y, W_b.flow t (rot01 θ y) = rot01 θ (W_b.flow t y) :=
    birthCompactVF_flow_rot01 ρ δ R_big hRbig_pos
  have hflow_refl : ∀ t y, W_b.flow t (refl1 y) = refl1 (W_b.flow t y) :=
    birthCompactVF_flow_refl1 ρ δ R_big hRbig_pos
  have hflow_refl34 : ∀ t y, W_b.flow t (refl34 y) = refl34 (W_b.flow t y) :=
    birthCompactVF_flow_refl34 ρ δ R_big hRbig_pos
  -- Exact analytic forward curve from `z_mid`!
  let z_mid : Euc5 := mkEuc5 (Real.sqrt ε_mid) 0 (3 * δ / 4 - ε_mid) 0 0
  let γ_fwd : ℝ → Euc5 := fun t =>
    mkEuc5 (Real.sqrt ε_mid * Real.exp (-2 * t)) 0 (3 * δ / 4 - ε_mid * Real.exp (-4 * t)) 0 0
  have hγ_fwd_in : ∀ t : ℝ, 0 ≤ t →
      birthRPerpSq (γ_fwd t) ≤ ρ ^ 2 / 4 ∧ |γ_fwd t 2| ≤ ρ ^ 2 / 2 + 2 * δ ∧ ‖γ_fwd t‖ ≤ R_big := by
    intro t ht
    have hexp4_le : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hrp : birthRPerpSq (γ_fwd t) = ε_mid * Real.exp (-4 * t) := by
      simp only [birthRPerpSq, γ_fwd, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four]
      rw [mul_pow, Real.sq_sqrt hε_pos.le, ← Real.exp_nat_mul]; ring_nf
    have hrp_le : birthRPerpSq (γ_fwd t) ≤ ρ ^ 2 / 4 := by
      rw [hrp]; nlinarith [Real.exp_pos (-4 * t)]
    have hy2_le : |γ_fwd t 2| ≤ ρ ^ 2 / 2 + 2 * δ := by
      simp only [γ_fwd, mkEuc5_two]
      rw [abs_le]; constructor <;> nlinarith [Real.exp_pos (-4 * t)]
    have hnorm : ‖γ_fwd t‖ ≤ R_big := by
      have hsq : ‖γ_fwd t‖ ^ 2 = birthRPerpSq (γ_fwd t) + γ_fwd t 2 ^ 2 := by
        rw [norm_sq_euc5]; unfold birthRPerpSq; ring
      have h2sq : γ_fwd t 2 ^ 2 ≤ (ρ ^ 2 / 2 + 2 * δ) ^ 2 := by
        have := abs_le.mp hy2_le; nlinarith
      nlinarith [norm_nonneg (γ_fwd t), sq_nonneg ρ, hRbig_pos]
    exact ⟨hrp_le, hy2_le, hnorm⟩
  have hγ_fwd_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ_fwd (W_b.V (γ_fwd t)) t := fun t ht => by
    have hin := hγ_fwd_in t ht
    rw [hWb_eq _ hin.2.2, birthGradVF, birthInnerCut_one_of_mem hρ hin.1 hin.2.1,
      one_smul, sub_self, zero_smul, add_zero]
    have hxs : birthXShift (γ_fwd t) / δ = 3 / 4 := by
      simp only [birthXShift, γ_fwd, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
      rw [mul_pow, Real.sq_sqrt hε_pos.le, ← Real.exp_nat_mul]
      have h4 : (2 : ℕ) * (-2 * t) = -4 * t := by ring
      rw [h4]; field_simp [hδ.ne']; ring
    have hd'_neg : 1 + birthDerivShift (birthXShift (γ_fwd t) / δ) = 0 := by
      rw [hxs]; exact (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)
    have hrp : birthRPerpSq (γ_fwd t) = ε_mid * Real.exp (-4 * t) := by
      simp only [birthRPerpSq, γ_fwd, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four]
      rw [mul_pow, Real.sq_sqrt hε_pos.le, ← Real.exp_nat_mul]; ring_nf
    have hd0 : HasDerivAt (fun s : ℝ => Real.sqrt ε_mid * Real.exp (-2 * s))
        (-2 * (Real.sqrt ε_mid * Real.exp (-2 * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
        simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      have h2 := ((Real.hasDerivAt_exp (-2 * t)).comp t h1).const_mul (Real.sqrt ε_mid)
      have hval : Real.sqrt ε_mid * (Real.exp (-2 * t) * -2) = -2 * (Real.sqrt ε_mid * Real.exp (-2 * t)) := by ring
      rwa [hval] at h2
    have hd2 : HasDerivAt (fun s : ℝ => 3 * δ / 4 - ε_mid * Real.exp (-4 * s))
        (4 * (ε_mid * Real.exp (-4 * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => -4 * s) (-4) t := by
        simpa using (hasDerivAt_id' t).const_mul (-4 : ℝ)
      have h2 := (((Real.hasDerivAt_exp (-4 * t)).comp t h1).const_mul ε_mid).const_sub (3 * δ / 4)
      have hval : -(ε_mid * (Real.exp (-4 * t) * -4)) = 4 * (ε_mid * Real.exp (-4 * t)) := by ring
      rwa [hval] at h2
    have htot := hasDerivAt_mkEuc5 hd0 (hasDerivAt_const t 0) hd2
      (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    have hveq : mkEuc5 (-2 * (Real.sqrt ε_mid * Real.exp (-2 * t))) 0
        (4 * (ε_mid * Real.exp (-4 * t))) 0 0 = birthInnerVF δ (γ_fwd t) := by
      dsimp only [birthInnerVF]
      rw [hd'_neg, hrp]
      apply euc5_ext <;> simp [γ_fwd]
    rwa [hveq] at htot
  have hflow_fwd : ∀ t : ℝ, 0 ≤ t → W_b.flow t z_mid = γ_fwd t := fun t ht =>
    ODE_solution_unique_of_mem_Icc_right
      (v := fun _ z => W_b.V z) (s := fun _ => Set.univ) (K := W_b.lipConst)
      (fun _ _ => W_b.lipschitzWith.lipschitzOnWith)
      (fun s _ => (W_b.flow_hasDerivAt s z_mid).continuousAt.continuousWithinAt)
      (fun s _ => (W_b.flow_hasDerivAt s z_mid).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      (fun s hs => (hγ_fwd_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hγ_fwd_deriv s hs.1).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      (by simp [W_b.flow_zero, γ_fwd, z_mid]) ⟨ht, le_rfl⟩
  have hflow_tendsto : Tendsto (fun t => W_b.flow t z_mid) atTop (𝓝 (localBirth23_p2 δ)) := by
    have hγ_lim : Tendsto γ_fwd atTop (𝓝 (localBirth23_p2 δ)) := by
      have hexp2 : Tendsto (fun t : ℝ => Real.sqrt ε_mid * Real.exp (-2 * t)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id))
      have hexp4 : Tendsto (fun t : ℝ => 3 * δ / 4 - ε_mid * Real.exp (-4 * t)) atTop (𝓝 (3 * δ / 4)) := by
        have h2 : Tendsto (fun t : ℝ => ε_mid * Real.exp (-4 * t)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul
            (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0) tendsto_id))
        simpa using tendsto_const_nhds.sub h2
      let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
        (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
      have hpi : Tendsto (fun t : ℝ =>
          ![Real.sqrt ε_mid * Real.exp (-2 * t), 0, 3 * δ / 4 - ε_mid * Real.exp (-4 * t), 0, 0])
          atTop (𝓝 ![0, 0, 3 * δ / 4, 0, 0]) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · exact hexp2
        · exact tendsto_const_nhds
        · exact hexp4
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
      exact toEuc.continuous.continuousAt.tendsto.comp hpi
    refine hγ_lim.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht => (hflow_fwd t ht).symm)
  -- Symmetries along `t ↦ W_b.flow t z_mid`!
  have h1_zero : ∀ t : ℝ, W_b.flow t z_mid 1 = 0 := fun t => by
    have hrefl_z : refl1 z_mid = z_mid := by apply euc5_ext <;> simp [refl1, z_mid]
    have h := hflow_refl t z_mid
    rw [hrefl_z] at h
    have h1 := congrArg (fun y : Euc5 => y 1) h
    simp only [refl1, mkEuc5_one] at h1; linarith
  have h34_zero : ∀ t : ℝ, W_b.flow t z_mid 3 = 0 ∧ W_b.flow t z_mid 4 = 0 := fun t => by
    have hfix : refl34 z_mid = z_mid := by apply euc5_ext <;> simp [refl34, z_mid]
    have h := hflow_refl34 t z_mid
    rw [hfix] at h
    have h3 := congrArg (fun y : Euc5 => y 3) h
    have h4 := congrArg (fun y : Euc5 => y 4) h
    simp only [refl34, mkEuc5_three, mkEuc5_four] at h3 h4
    exact ⟨by linarith, by linarith⟩
  have h0_pos : ∀ t : ℝ, 0 < W_b.flow t z_mid 0 := fun t => by
    have hne : ∀ s : ℝ, W_b.flow s z_mid 0 ≠ 0 := fun s hs0 => by
      have hfix : rot01 Real.pi (W_b.flow s z_mid) = W_b.flow s z_mid := by
        apply euc5_ext <;> simp [rot01, hs0, h1_zero s]
      have hback := hflow_rot (-s) Real.pi (W_b.flow s z_mid)
      rw [hfix, W_b.flow_add, neg_add_cancel, W_b.flow_zero] at hback
      have h0 := congrArg (fun y : Euc5 => y 0) hback
      simp only [rot01, Real.cos_pi, Real.sin_pi, z_mid, mkEuc5_zero, mkEuc5_one] at h0
      linarith [Real.sqrt_pos.mpr hε_pos]
    have hcont : Continuous (fun s => W_b.flow s z_mid 0) :=
      (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous.comp
        (W_b.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
    by_contra hle; push Not at hle
    have h0' : 0 < W_b.flow 0 z_mid 0 := by simp [W_b.flow_zero, z_mid, Real.sqrt_pos.mpr hε_pos]
    have hmem : (0 : ℝ) ∈ Set.Icc (W_b.flow t z_mid 0) (W_b.flow 0 z_mid 0) := ⟨hle, h0'.le⟩
    rcases le_or_gt t 0 with ht0 | ht0
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hcont.continuousOn hmem; exact hne s hs
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0.le hcont.continuousOn hmem; exact hne s hs
  have hrp_lt_rho : ∀ t : ℝ, birthRPerpSq (W_b.flow t z_mid) < ρ ^ 2 := fun t => by
    have hne : ∀ s : ℝ, birthRPerpSq (W_b.flow s z_mid) ≠ ρ ^ 2 := fun s hs => by
      let w₀ := W_b.flow s z_mid
      let W_e2 : SmoothCompactVF 5 :=
        { V := fun y => birthRadCut R_big y • mkEuc5 0 0 1 0 0
          supp := Metric.closedBall (0 : Euc5) (R_big + 1)
          isCompact_supp := isCompact_closedBall 0 (R_big + 1)
          contDiff_V := (contDiff_birthRadCut R_big).smul contDiff_const
          vanish_outside := fun y hy => by
            have hge : R_big + 1 ≤ ‖y‖ := by simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
            rw [birthRadCut_zero hRbig_pos hge, zero_smul] }
      have hconst_perp : ∀ r : ℝ, birthRPerpSq (W_e2.flow r w₀) = birthRPerpSq w₀ := fun r => by
        have hd : ∀ u : ℝ, HasDerivAt (fun x => birthRPerpSq (W_e2.flow x w₀)) 0 u := fun u => by
          have hc : ∀ i : Fin 5, HasDerivAt (fun x => W_e2.flow x w₀ i) (W_e2.V (W_e2.flow u w₀) i) u :=
            fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u (W_e2.flow_hasDerivAt u w₀)
          have hsq : ∀ i : Fin 5, i ≠ 2 → HasDerivAt (fun x => W_e2.flow x w₀ i ^ 2) 0 u := fun i hi => by
            have h2 := (hc i).pow 2
            have hzi : W_e2.V (W_e2.flow u w₀) i = 0 := by fin_cases i <;> simp [W_e2] at hi ⊢
            rw [hzi, mul_zero] at h2; exact h2
          have htot := (((hsq 0 (by decide)).add (hsq 1 (by decide))).add
            (hsq 3 (by decide))).add (hsq 4 (by decide))
          rw [zero_add, zero_add, zero_add] at htot; exact htot
        have h0 := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
          (fun u => (hd u).deriv) r 0
        simpa [W_e2.flow_zero] using h0
      have hfun : (fun r => W_e2.flow r w₀) = fun r => W_b.flow r w₀ :=
        W_b.flow_unique (W_e2.flow_zero w₀) fun r => by
          have h1 := W_e2.flow_hasDerivAt r w₀
          have hge : ρ ^ 2 ≤ birthRPerpSq (W_e2.flow r w₀) := by rw [hconst_perp r, hs]
          have hveq : W_e2.V (W_e2.flow r w₀) = W_b.V (W_e2.flow r w₀) := by
            change birthRadCut R_big _ • mkEuc5 0 0 1 0 0 = birthRadCut R_big _ • birthGradVF ρ δ _
            rw [birthGradVF_eq_e2_of_out hρ hδ (Or.inl hge)]
          rwa [hveq] at h1
      have h0 : birthRPerpSq (W_b.flow (-s) w₀) = ρ ^ 2 := by
        rw [← congrFun hfun (-s), hconst_perp (-s), hs]
      rw [show w₀ = W_b.flow s z_mid from rfl, W_b.flow_add, neg_add_cancel, W_b.flow_zero] at h0
      have hz_rp : birthRPerpSq z_mid = ε_mid := by
        simp [birthRPerpSq, z_mid, Real.sq_sqrt hε_pos.le]
      linarith
    have hcont : Continuous (fun s => birthRPerpSq (W_b.flow s z_mid)) := by
      have hc : ∀ i : Fin 5, Continuous (fun s => W_b.flow s z_mid i) := fun i =>
        (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.comp
          (W_b.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
      exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
    by_contra hge; push Not at hge
    have h0_lt : birthRPerpSq (W_b.flow 0 z_mid) < ρ ^ 2 := by
      simp [W_b.flow_zero, birthRPerpSq, z_mid, Real.sq_sqrt hε_pos.le]; linarith
    have hmem : ρ ^ 2 ∈ Set.Icc (birthRPerpSq (W_b.flow 0 z_mid)) (birthRPerpSq (W_b.flow t z_mid)) :=
      ⟨h0_lt.le, hge⟩
    rcases le_or_gt 0 t with ht0 | ht0
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hcont.continuousOn hmem; exact hne s hs
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0.le hcont.continuousOn hmem; exact hne s hs
  have hf_zmid : localBirth23Fun ρ δ z_mid = -4 * δ := by
    unfold localBirth23Fun
    have hrp : birthRPerpSq z_mid = ε_mid := by simp [birthRPerpSq, z_mid, Real.sq_sqrt hε_pos.le]
    have hxs : birthXShift z_mid = 3 * δ / 4 := by
      simp [birthXShift, z_mid, Real.sq_sqrt hε_pos.le]
    rw [hrp, birthRadBump_one_of_le hρ (by linarith), one_mul, hxs]
    have hp2 : c_p2 = 3 * δ / 4 + δ * birthDelta (3 / 4) := by
      unfold c_p2 localBirth23Fun
      have hr0 : birthRPerpSq (localBirth23_p2 δ) = 0 := by simp [birthRPerpSq, localBirth23_p2]
      have hx0 : birthXShift (localBirth23_p2 δ) / δ = 3 / 4 := by
        simp [birthXShift, localBirth23_p2]; field_simp [hδ.ne']
      rw [hr0, birthRadBump_one_of_le hρ (by positivity), one_mul, hx0]; rfl
    rw [show (3 * δ / 4) / δ = 3 / 4 by field_simp [hδ.ne']]; simp only [z_mid, mkEuc5_two]; dsimp [ε_mid]; linarith
  have hslab_y2_norm : ∀ y : Euc5, birthRPerpSq y ≤ ρ ^ 2 →
      c_below ≤ localBirth23Fun ρ δ y → localBirth23Fun ρ δ y ≤ 3 * δ / 4 →
      |y 2| ≤ ρ ^ 2 + 11 * δ ∧ ‖y‖ ≤ R_big := fun y hr hlo hhi => by
    have hbd := abs_localBirth23Fun_sub_proj2_le (ρ := ρ) hδ y
    have hy2 : |y 2| ≤ ρ ^ 2 + 11 * δ := by
      have := abs_le.mp hbd; rw [abs_le]; constructor <;> linarith
    have hsq : ‖y‖ ^ 2 = birthRPerpSq y + y 2 ^ 2 := by rw [norm_sq_euc5]; unfold birthRPerpSq; ring
    have h2sq : y 2 ^ 2 ≤ (ρ ^ 2 + 11 * δ) ^ 2 := by have := abs_le.mp hy2; nlinarith
    exact ⟨hy2, by nlinarith [norm_nonneg y, hRbig_pos, sq_nonneg ρ]⟩
  -- Find `T_bot < 0` with `localBirth23Fun ρ δ (W_b.flow T_bot z_mid) = c_below`!
  let K_tr : Set Euc5 := {y : Euc5 | birthRPerpSq y ≤ ρ ^ 2 ∧
    c_below ≤ localBirth23Fun ρ δ y ∧ localBirth23Fun ρ δ y ≤ -4 * δ}
  have hK_cpt : IsCompact K_tr := by
    have hK_cl : IsClosed K_tr := by
      have hrp_c : Continuous birthRPerpSq := by
        have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
        exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
      have hf_c : Continuous (localBirth23Fun ρ δ) := (contDiff_localBirth23Fun ρ δ).continuous
      exact (isClosed_le hrp_c continuous_const).inter
        ((isClosed_le continuous_const hf_c).inter (isClosed_le hf_c continuous_const))
    have hK_sub : K_tr ⊆ Metric.closedBall (0 : Euc5) R_big := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hslab_y2_norm y hy.1 hy.2.1 (by linarith [hy.2.2])).2
    exact (isCompact_closedBall (0 : Euc5) R_big).of_isClosed_subset hK_cl hK_sub
  have hspeed_cont : Continuous (fun y : Euc5 => fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y)) := by
    have heq : (fun y : Euc5 => fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y)) =
        fun y => inner ℝ (gradLocalBirth23Fun ρ δ y) (birthGradVF ρ δ y) :=
      funext fun y => by rw [(hasFDerivAt_localBirth23Fun ρ hδ y).fderiv, innerSL_apply_apply]
    rw [heq]
    exact (contDiff_gradLocalBirth23Fun ρ δ).continuous.inner (contDiff_birthGradVF ρ δ).continuous
  obtain ⟨y_min, hy_min_K, hy_min_le⟩ := hK_cpt.exists_isMinOn
    ⟨z_mid, by simpa [W_b.flow_zero] using (hrp_lt_rho 0).le, by rw [hf_zmid]; linarith, by rw [hf_zmid]⟩
    hspeed_cont.continuousOn
  let m₀ : ℝ := fderiv ℝ (localBirth23Fun ρ δ) y_min (birthGradVF ρ δ y_min)
  have hm₀_pos : 0 < m₀ := by
    rw [(fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall y_min).2]
    exact ⟨fun h => by rw [h] at hy_min_K; linarith [hy_min_K.2.2, hcb.1],
           fun h => by rw [h] at hy_min_K; linarith [hy_min_K.2.2, hcb.1, hcb.2.1]⟩
  have hf_deriv_flow : ∀ y t, HasDerivAt (fun s => localBirth23Fun ρ δ (W_b.flow s y))
      (birthRadCut R_big (W_b.flow t y) *
        fderiv ℝ (localBirth23Fun ρ δ) (W_b.flow t y) (birthGradVF ρ δ (W_b.flow t y))) t := by
    intro y t
    have h1 := ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (W_b.flow_hasDerivAt t y)
    have hval : fderiv ℝ (localBirth23Fun ρ δ) (W_b.flow t y) (W_b.V (W_b.flow t y)) =
        birthRadCut R_big (W_b.flow t y) *
          fderiv ℝ (localBirth23Fun ρ δ) (W_b.flow t y) (birthGradVF ρ δ (W_b.flow t y)) := by
      change fderiv ℝ (localBirth23Fun ρ δ) (W_b.flow t y)
        (birthRadCut R_big (W_b.flow t y) • birthGradVF ρ δ (W_b.flow t y)) = _
      rw [map_smul, smul_eq_mul]
    rw [hval] at h1
    exact h1
  have hf_mono_flow : ∀ y, Monotone (fun s => localBirth23Fun ρ δ (W_b.flow s y)) := fun y =>
    monotone_of_deriv_nonneg (fun t => (hf_deriv_flow y t).differentiableAt) fun t => by
      rw [(hf_deriv_flow y t).deriv]
      exact mul_nonneg (Real.smoothTransition.nonneg _)
        (fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall _).1
  let T_lo : ℝ := -((-4 * δ - c_below) / m₀ + 1)
  have hTlo_neg : T_lo < 0 := by dsimp [T_lo]; have : 0 < (-4 * δ - c_below) / m₀ := div_pos (by linarith) hm₀_pos; linarith
  have hf_Tlo : localBirth23Fun ρ δ (W_b.flow T_lo z_mid) ≤ c_below := by
    by_contra hgt; push Not at hgt
    have hmvt := exists_hasDerivAt_eq_slope (fun τ => localBirth23Fun ρ δ (W_b.flow τ z_mid))
      (fun τ => deriv (fun u => localBirth23Fun ρ δ (W_b.flow u z_mid)) τ) hTlo_neg
      (fun s _ => (hf_deriv_flow z_mid s).continuousAt.continuousWithinAt)
      (fun s _ => (hf_deriv_flow z_mid s).differentiableAt.hasDerivAt)
    rcases hmvt with ⟨c, hc, hslope⟩
    have hK_c : W_b.flow c z_mid ∈ K_tr := ⟨(hrp_lt_rho c).le,
      le_trans hgt.le (hf_mono_flow z_mid hc.1.le),
      by simpa [W_b.flow_zero, hf_zmid] using hf_mono_flow z_mid hc.2.le⟩
    have hc_ge : m₀ ≤ deriv (fun u => localBirth23Fun ρ δ (W_b.flow u z_mid)) c := by
      rw [(hf_deriv_flow z_mid c).deriv,
        birthRadCut_one hRbig_pos (hslab_y2_norm _ hK_c.1 hK_c.2.1 (by linarith [hK_c.2.2])).2, one_mul]
      exact hy_min_le hK_c
    rw [W_b.flow_zero, hf_zmid, zero_sub] at hslope
    have h1 : m₀ ≤ (-4 * δ - localBirth23Fun ρ δ (W_b.flow T_lo z_mid)) / (-T_lo) := by linarith
    have hdiff_ge : m₀ * (-T_lo) ≤ -4 * δ - localBirth23Fun ρ δ (W_b.flow T_lo z_mid) :=
      (le_div_iff₀ (by linarith)).mp h1
    have hmul : m₀ * (-T_lo) = (-4 * δ - c_below) + m₀ := by dsimp [T_lo]; field_simp [hm₀_pos.ne']
    linarith
  have hf_cont_mid : Continuous (fun s => localBirth23Fun ρ δ (W_b.flow s z_mid)) :=
    (contDiff_localBirth23Fun ρ δ).continuous.comp
      (W_b.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨T_bot, hTbot_Icc, hTbot_eq⟩ := intermediate_value_Icc hTlo_neg.le hf_cont_mid.continuousOn
    ⟨hf_Tlo, by rw [W_b.flow_zero, hf_zmid]; linarith⟩
  have hTbot_neg : T_bot < 0 := lt_of_le_of_ne hTbot_Icc.2 fun h => by
    dsimp only at hTbot_eq
    rw [h, W_b.flow_zero, hf_zmid] at hTbot_eq; linarith
  let z_bot : Euc5 := W_b.flow T_bot z_mid
  let r_bot : ℝ := z_bot 0
  have hrbot_pos : 0 < r_bot := h0_pos T_bot
  have hrbot_lt : r_bot < ρ := by
    have hrp := hrp_lt_rho T_bot
    have hsq : r_bot ^ 2 < ρ ^ 2 := by
      dsimp [r_bot, z_bot]; unfold birthRPerpSq at hrp
      nlinarith [sq_nonneg (W_b.flow T_bot z_mid 1), sq_nonneg (W_b.flow T_bot z_mid 3),
        sq_nonneg (W_b.flow T_bot z_mid 4)]
    nlinarith
  have hproj2_of_cbelow : ∀ y : Euc5, localBirth23Fun ρ δ y = c_below → y 2 = c_below := fun y hy => by
    have hbd := abs_localBirth23Fun_sub_proj2_le (ρ := ρ) hδ y
    have hle_out : ρ ^ 2 + 2 * δ ≤ |y 2| := by
      have := abs_le.mp hbd; rw [hy] at this
      rw [abs_of_neg (by linarith)]; linarith
    have heq := localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inr hle_out)
    linarith
  have hzbot_mk : z_bot = mkEuc5 r_bot 0 c_below 0 0 :=
    euc5_ext rfl (h1_zero T_bot) (hproj2_of_cbelow z_bot hTbot_eq) (h34_zero T_bot).1 (h34_zero T_bot).2
  have hf_mid_le_cp2 : ∀ s : ℝ, localBirth23Fun ρ δ (W_b.flow s z_mid) ≤ c_p2 := fun s =>
    ge_of_tendsto ((contDiff_localBirth23Fun ρ δ).continuous.continuousAt.tendsto.comp hflow_tendsto)
      (Filter.eventually_ge_atTop s |>.mono fun u hu => hf_mono_flow z_mid hu)
  have hf_mid_strict : StrictMonoOn (fun s => localBirth23Fun ρ δ (W_b.flow s z_mid)) (Set.Ici T_bot) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici T_bot) hf_cont_mid.continuousOn fun s hs => ?_
    rw [(hf_deriv_flow z_mid s).deriv]
    have hlo : c_below ≤ localBirth23Fun ρ δ (W_b.flow s z_mid) := by
      rw [← hTbot_eq]; exact hf_mono_flow z_mid (interior_subset hs)
    have hhi : localBirth23Fun ρ δ (W_b.flow s z_mid) ≤ 3 * δ / 4 :=
      le_trans (hf_mid_le_cp2 s) (by linarith [hcb.2.1, hcb.2.2])
    have hnorm := (hslab_y2_norm _ (hrp_lt_rho s).le hlo hhi).2
    rw [birthRadCut_one hRbig_pos hnorm, one_mul]
    rw [(fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall _).2]
    exact ⟨fun h => by have := h0_pos s; rw [h] at this; simp [localBirth23_p2] at this,
           fun h => by have := h0_pos s; rw [h] at this; simp [localBirth23_p3] at this⟩
  refine ⟨r_bot, hrbot_pos, hrbot_lt, ?_, ?_⟩
  · -- Direction 1: Forward integral curve from `rot01 θ z_bot`!
    intro θ
    refine ⟨fun t => W_b.flow t (rot01 θ z_bot), ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [W_b.flow_zero, hzbot_mk]; apply euc5_ext <;> simp [rot01] <;> ring
    · intro t ht
      have h1 := W_b.flow_hasDerivAt t (rot01 θ z_bot)
      have hrot : W_b.flow t (rot01 θ z_bot) = rot01 θ (W_b.flow (t + T_bot) z_mid) := by
        rw [hflow_rot, show z_bot = W_b.flow T_bot z_mid from rfl, W_b.flow_add]
      have hlo : c_below ≤ localBirth23Fun ρ δ (W_b.flow (t + T_bot) z_mid) := by
        rw [← hTbot_eq]; exact hf_mono_flow z_mid (by linarith)
      have hhi : localBirth23Fun ρ δ (W_b.flow (t + T_bot) z_mid) ≤ 3 * δ / 4 :=
        le_trans (hf_mid_le_cp2 _) (by linarith [hcb.2.1, hcb.2.2])
      have hnorm : ‖W_b.flow t (rot01 θ z_bot)‖ ≤ R_big := by
        rw [hrot, norm_rot01]
        exact (hslab_y2_norm _ (hrp_lt_rho _).le hlo hhi).2
      rwa [hWb_eq _ hnorm] at h1
    · intro t ht
      dsimp only
      have hrot : W_b.flow t (rot01 θ z_bot) = rot01 θ (W_b.flow (t + T_bot) z_mid) := by
        rw [hflow_rot, show z_bot = W_b.flow T_bot z_mid from rfl, W_b.flow_add]
      rw [hrot, birthRPerpSq_rot01]
      have hlo : c_below ≤ localBirth23Fun ρ δ (W_b.flow (t + T_bot) z_mid) := by
        rw [← hTbot_eq]; exact hf_mono_flow z_mid (by linarith)
      have hhi : localBirth23Fun ρ δ (W_b.flow (t + T_bot) z_mid) ≤ 3 * δ / 4 :=
        le_trans (hf_mid_le_cp2 _) (by linarith [hcb.2.1, hcb.2.2])
      exact ⟨hrp_lt_rho _, by simpa [rot01] using (hslab_y2_norm _ (hrp_lt_rho _).le hlo hhi).1⟩
    · have hrot_fun : (fun t => W_b.flow t (rot01 θ z_bot)) =
          fun t => rot01 θ (W_b.flow (t + T_bot) z_mid) := funext fun t => by
        rw [hflow_rot, show z_bot = W_b.flow T_bot z_mid from rfl, W_b.flow_add]
      rw [hrot_fun]
      have hrot_p2 : rot01 θ (localBirth23_p2 δ) = localBirth23_p2 δ := by
        apply euc5_ext <;> simp [rot01, localBirth23_p2]
      have hrot_cont : Continuous (rot01 θ) := by
        have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
        exact (contDiff_mkEuc5
          ((contDiff_const.mul (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).contDiff).sub
            (contDiff_const.mul (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ).contDiff))
          ((contDiff_const.mul (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).contDiff).add
            (contDiff_const.mul (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ).contDiff))
          (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ).contDiff
          (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ).contDiff
          (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ).contDiff).continuous
      rw [← hrot_p2]
      exact hrot_cont.continuousAt.tendsto.comp
        (hflow_tendsto.comp (tendsto_atTop_add_const_right atTop T_bot tendsto_id))
  · -- Direction 2: Converse uniqueness of the bottom attaching circle!
    intro α hα_d hα_0 hα_lim
    -- First: `f(α t)` is nondecreasing and `∈ [c_below, c_p2]` on `[0, ∞)`!
    have hfα_d : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => localBirth23Fun ρ δ (α s))
        (fderiv ℝ (localBirth23Fun ρ δ) (α t) (birthGradVF ρ δ (α t))) t := fun t ht =>
      ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hα_d t ht)
    have hfα_mono : MonotoneOn (fun s => localBirth23Fun ρ δ (α s)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hfα_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hfα_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hfα_d t (interior_subset ht)).deriv]
          exact (fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall _).1)
    have hfα_lim : Tendsto (fun s => localBirth23Fun ρ δ (α s)) atTop (𝓝 c_p2) :=
      (contDiff_localBirth23Fun ρ δ).continuous.continuousAt.tendsto.comp hα_lim
    have hfα_bounds : ∀ t : ℝ, 0 ≤ t → c_below ≤ localBirth23Fun ρ δ (α t) ∧
        localBirth23Fun ρ δ (α t) ≤ c_p2 := fun t ht =>
      ⟨hα_0 ▸ hfα_mono (le_rfl : (0 : ℝ) ≤ 0) ht ht,
       ge_of_tendsto hfα_lim (Filter.eventually_ge_atTop t |>.mono fun s hs => hfα_mono ht (le_trans ht hs) hs)⟩
    -- Second: `birthRPerpSq (α t) < ρ²` for ALL `t ≥ 0` (by global Lipschitz uniqueness of `birthGradVF`!)
    have hα_rp_lt : ∀ t : ℝ, 0 ≤ t → birthRPerpSq (α t) < ρ ^ 2 := fun t ht => by
      by_contra hge; push Not at hge
      let line : ℝ → Euc5 := fun s => α t + (s - t) • mkEuc5 0 0 1 0 0
      have hline_rp : ∀ s : ℝ, birthRPerpSq (line s) = birthRPerpSq (α t) := fun s => by
        simp [line, birthRPerpSq]
      have hline_d : ∀ s : ℝ, HasDerivAt line (birthGradVF ρ δ (line s)) s := fun s => by
        have h1 : HasDerivAt line (mkEuc5 0 0 1 0 0) s := by
          have := (((hasDerivAt_id' s).sub_const t).smul_const (mkEuc5 0 0 1 0 0)).const_add (α t)
          simpa [line] using this
        have hveq : birthGradVF ρ δ (line s) = mkEuc5 0 0 1 0 0 :=
          birthGradVF_eq_e2_of_out hρ hδ (Or.inl (by rw [hline_rp s]; exact hge))
        rwa [← hveq] at h1
      have hα_eq_line : ∀ s : ℝ, t ≤ s → α s = line s := fun s hs =>
        ODE_solution_unique_of_mem_Icc_right
          (v := fun _ z => birthGradVF ρ δ z) (s := fun _ => Set.univ) (K := K_bg)
          (fun _ _ => hK_bg.lipschitzOnWith)
          (fun u hu => (hα_d u (le_trans ht hu.1)).continuousAt.continuousWithinAt)
          (fun u hu => (hα_d u (le_trans ht hu.1)).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
          (fun u _ => (hline_d u).continuousAt.continuousWithinAt)
          (fun u _ => (hline_d u).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
          (by simp [line]) ⟨hs, le_rfl⟩
      have hlim_rp : Tendsto (fun s => birthRPerpSq (α s)) atTop (𝓝 0) := by
        have hrp_c : Continuous birthRPerpSq := by
          have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
          exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
        have hp2_rp : birthRPerpSq (localBirth23_p2 δ) = 0 := by simp [birthRPerpSq, localBirth23_p2]
        rw [← hp2_rp]; exact hrp_c.continuousAt.tendsto.comp hα_lim
      have hge_lim : ρ ^ 2 ≤ (0 : ℝ) := ge_of_tendsto hlim_rp
        (Filter.eventually_ge_atTop t |>.mono fun s hs => by rw [hα_eq_line s hs, hline_rp s]; exact hge)
      linarith [sq_pos_of_pos hρ]
    -- Therefore `‖α t‖ ≤ R_big` for ALL `t ≥ 0`, so `α` solves `W_b` on `[0, ∞)`!
    have hα_Wb : ∀ t : ℝ, 0 ≤ t → HasDerivAt α (W_b.V (α t)) t := fun t ht => by
      have hbd := hfα_bounds t ht
      have hnorm := (hslab_y2_norm _ (hα_rp_lt t ht).le hbd.1 (le_trans hbd.2 (by linarith [hcb.2.1, hcb.2.2]))).2
      rw [hWb_eq _ hnorm]; exact hα_d t ht
    -- Enter inner box `U_in` (including `f > -4δ`) for `t ≥ T₂`!
    let U_in : Set Euc5 := {y : Euc5 | birthRPerpSq y < ρ ^ 2 / 4 ∧ |y 2| < ρ ^ 2 / 2 + 2 * δ ∧
      -(3 * δ / 4) < birthXShift y ∧ -4 * δ < localBirth23Fun ρ δ y}
    have hU_open : IsOpen U_in := by
      have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
      have hrp_c : Continuous birthRPerpSq := ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
      have hxs_c : Continuous birthXShift := ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
      exact (isOpen_lt hrp_c continuous_const).inter
        ((isOpen_lt (continuous_abs.comp (hc 2)) continuous_const).inter
          ((isOpen_lt continuous_const hxs_c).inter (isOpen_lt continuous_const (contDiff_localBirth23Fun ρ δ).continuous)))
    have hp2_U : localBirth23_p2 δ ∈ U_in := ⟨by simp [birthRPerpSq, localBirth23_p2]; positivity,
      by simp only [localBirth23_p2, mkEuc5_two, abs_of_pos (by positivity : 0 < 3 * δ / 4)]; linarith,
      by simp only [birthXShift, localBirth23_p2, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; linarith,
      by linarith [hcb.1]⟩
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hα_lim.eventually (hU_open.mem_nhds hp2_U))
    let T₂ : ℝ := max T₁ 0
    have hT₂_nn : 0 ≤ T₂ := le_max_right _ _
    have hα_in : ∀ t : ℝ, T₂ ≤ t → α t ∈ U_in := fun t ht => hT₁ t (le_trans (le_max_left _ _) ht)
    have hα_inner : ∀ t : ℝ, T₂ ≤ t → HasDerivAt α (birthInnerVF δ (α t)) t := fun t ht => by
      have hU := hα_in t ht
      have hd := hα_d t (le_trans hT₂_nn ht)
      rwa [birthGradVF, birthInnerCut_one_of_mem hρ hU.1.le hU.2.1.le, one_smul, sub_self, zero_smul, add_zero] at hd
    -- `α T₂ 3 = 0`, `α T₂ 4 = 0`, `birthXShift (α T₂) = 3δ/4`!
    have h34_T₂ : α T₂ 3 = 0 ∧ α T₂ 4 = 0 := by
      have hcoord : ∀ (i : Fin 5), (i = 3 ∨ i = 4) → α T₂ i = 0 := fun i hi => by
        have hd : ∀ t : ℝ, T₂ ≤ t → HasDerivAt (fun s => α s i * Real.exp (-2 * s)) 0 t := fun t ht => by
          have hci : HasDerivAt (fun s => α s i) (birthInnerVF δ (α t) i) t :=
            (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hα_inner t ht)
          have hvi : birthInnerVF δ (α t) i = 2 * α t i := by rcases hi with rfl | rfl <;> simp [birthInnerVF]
          rw [hvi] at hci
          have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
            have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
            have h2 := (Real.hasDerivAt_exp (-2 * t)).comp t h1
            have hval : Real.exp (-2 * t) * -2 = -2 * Real.exp (-2 * t) := by ring
            rwa [hval] at h2
          have hmul := hci.mul hexp
          have hval : 2 * α t i * Real.exp (-2 * t) + α t i * (-2 * Real.exp (-2 * t)) = 0 := by ring
          rwa [hval] at hmul
        have hconst : ∀ t : ℝ, T₂ ≤ t → α t i * Real.exp (-2 * t) = α T₂ i * Real.exp (-2 * T₂) := fun t ht =>
          Convex.is_const_of_fderivWithin_eq_zero (convex_Ici T₂)
            (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hd s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici T₂ s hs)]; ext; simp)
            ht (le_rfl : T₂ ≤ T₂)
        have hlim_i : Tendsto (fun t => α t i) atTop (𝓝 0) := by
          have h0 : localBirth23_p2 δ i = 0 := by rcases hi with rfl | rfl <;> simp [localBirth23_p2]
          rw [← h0]; exact (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hα_lim
        by_contra hne
        have hlim_prod : Tendsto (fun t => α t i * Real.exp (-2 * t)) atTop (𝓝 0) := by
          simpa using hlim_i.mul
            (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id))
        have hlim_c : Tendsto (fun t => α t i * Real.exp (-2 * t)) atTop (𝓝 (α T₂ i * Real.exp (-2 * T₂))) :=
          tendsto_const_nhds.congr' (Filter.eventually_ge_atTop T₂ |>.mono fun t ht => (hconst t ht).symm)
        exact hne ((mul_eq_zero.mp (tendsto_nhds_unique hlim_c hlim_prod)).resolve_right (Real.exp_pos _).ne')
      exact ⟨hcoord 3 (Or.inl rfl), hcoord 4 (Or.inr rfl)⟩
    have hxs_T₂ : birthXShift (α T₂) = 3 * δ / 4 := by
      refine eq_of_repelling_ode_tendsto (w := fun s => birthXShift (α s))
        (g' := fun s => 1 + birthDerivShift (s / δ)) (T := T₂) (a := -(3 * δ / 4)) (c := 3 * δ / 4)
        (fun t ht => ?_) (fun t ht => (hα_in t ht).2.2.1)
        (fun s h1 h2 => one_add_birthDerivShift_neg_of_Ioo
          ((lt_div_iff₀ hδ).mpr (by linarith)) ((div_lt_iff₀ hδ).mpr (by linarith)))
        (fun s h1 => one_add_birthDerivShift_pos_of_gt ((lt_div_iff₀ hδ).mpr (by linarith))) ?_
      · have hc : ∀ i : Fin 5, HasDerivAt (fun s => α s i) (birthInnerVF δ (α t) i) t := fun i =>
          (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hα_inner t ht)
        have htot := ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
        have hval : birthInnerVF δ (α t) 2 +
            ((((2 : ℕ) : ℝ) * α t 0 ^ (2 - 1)) * birthInnerVF δ (α t) 0 + (((2 : ℕ) : ℝ) * α t 1 ^ (2 - 1)) * birthInnerVF δ (α t) 1) -
            ((((2 : ℕ) : ℝ) * α t 3 ^ (2 - 1)) * birthInnerVF δ (α t) 3 + (((2 : ℕ) : ℝ) * α t 4 ^ (2 - 1)) * birthInnerVF δ (α t) 4) =
            1 + birthDerivShift (birthXShift (α t) / δ) := by
          simp only [birthInnerVF, birthRPerpSq, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four,
            Nat.cast_ofNat]; ring
        rwa [hval] at htot
      · have hxs_c : Continuous birthXShift := by
          have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
          exact ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
        have hp2_xs : birthXShift (localBirth23_p2 δ) = 3 * δ / 4 := by simp [birthXShift, localBirth23_p2]
        rw [← hp2_xs]; exact hxs_c.continuousAt.tendsto.comp hα_lim
    -- Backtrack `α` via `W_b.flow` from `T₂` to `0`!
    have hα0_eq : α 0 = W_b.flow (-T₂) (α T₂) := by
      have hT₂_eq : α T₂ = W_b.flow T₂ (α 0) :=
        ODE_solution_unique_of_mem_Icc_right
          (v := fun _ z => W_b.V z) (s := fun _ => Set.univ) (K := W_b.lipConst)
          (fun _ _ => W_b.lipschitzWith.lipschitzOnWith)
          (fun u hu => (hα_Wb u hu.1).continuousAt.continuousWithinAt)
          (fun u hu => (hα_Wb u hu.1).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
          (fun u _ => (W_b.flow_hasDerivAt u (α 0)).continuousAt.continuousWithinAt)
          (fun u _ => (W_b.flow_hasDerivAt u (α 0)).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
          (by simp [W_b.flow_zero]) ⟨hT₂_nn, le_rfl⟩
      rw [hT₂_eq, W_b.flow_neg_cancel]
    let rT2_sq : ℝ := α T₂ 0 ^ 2 + α T₂ 1 ^ 2
    have hrT2_pos : 0 < rT2_sq := by
      by_contra hle; push Not at hle
      have h0 : α T₂ 0 = 0 := by dsimp [rT2_sq] at hle; nlinarith [sq_nonneg (α T₂ 1)]
      have h1 : α T₂ 1 = 0 := by dsimp [rT2_sq] at hle; nlinarith [sq_nonneg (α T₂ 0)]
      have h2 : α T₂ 2 = 3 * δ / 4 := by
        have := hxs_T₂; simp [birthXShift, h0, h1, h34_T₂.1, h34_T₂.2] at this; exact this
      have heq_p2 : α T₂ = localBirth23_p2 δ := euc5_ext h0 h1 h2 h34_T₂.1 h34_T₂.2
      have hp2_zero : W_b.V (localBirth23_p2 δ) = 0 := by
        have hin : birthRPerpSq (localBirth23_p2 δ) ≤ ρ ^ 2 / 4 ∧ |localBirth23_p2 δ 2| ≤ ρ ^ 2 / 2 + 2 * δ :=
          ⟨by simp [birthRPerpSq, localBirth23_p2]; positivity,
           by simp only [localBirth23_p2, mkEuc5_two, abs_of_pos (by positivity : 0 < 3 * δ / 4)]; linarith⟩
        have hxs0 : birthXShift (localBirth23_p2 δ) / δ = 3 / 4 := by
          simp [birthXShift, localBirth23_p2]; field_simp [hδ.ne']
        have hbg0 : birthGradVF ρ δ (localBirth23_p2 δ) = 0 := by
          rw [birthGradVF, birthInnerCut_one_of_mem hρ hin.1 hin.2, one_smul, sub_self, zero_smul, add_zero]
          have hrp0 : birthRPerpSq (localBirth23_p2 δ) = 0 := by simp [birthRPerpSq, localBirth23_p2]
          have hdz : 1 + birthDerivShift (3 / 4) = 0 :=
            (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)
          apply euc5_ext
          · simp [birthInnerVF, localBirth23_p2]
          · simp [birthInnerVF, localBirth23_p2]
          · simp only [birthInnerVF, mkEuc5_two, hxs0, hrp0, mul_zero, add_zero]; exact hdz
          · simp [birthInnerVF, localBirth23_p2]
          · simp [birthInnerVF, localBirth23_p2]
        change birthRadCut R_big _ • birthGradVF ρ δ (localBirth23_p2 δ) = 0
        rw [hbg0, smul_zero]
      have hconst_p2 : ∀ s : ℝ, W_b.flow s (localBirth23_p2 δ) = localBirth23_p2 δ := fun s =>
        (congrFun (W_b.flow_unique rfl fun τ => by rw [hp2_zero]; exact hasDerivAt_const τ _) s).symm
      rw [heq_p2, hconst_p2] at hα0_eq
      rw [hα0_eq] at hα_0; linarith [hcb.1]
    have hrT2_lt_ε : rT2_sq < ε_mid := by
      have hU := hα_in T₂ le_rfl
      have hfT : localBirth23Fun ρ δ (α T₂) = c_p2 - rT2_sq := by
        unfold localBirth23Fun
        rw [birthRadBump_one_of_le hρ (by linarith [hU.1, sq_nonneg ρ]), one_mul]
        have hy2 : α T₂ 2 = 3 * δ / 4 - rT2_sq := by
          have := hxs_T₂; dsimp [rT2_sq, birthXShift] at this ⊢; rw [h34_T₂.1, h34_T₂.2] at this; linarith
        have hp2 : c_p2 = 3 * δ / 4 + δ * birthDelta (3 / 4) := by
          unfold c_p2 localBirth23Fun
          have hr0 : birthRPerpSq (localBirth23_p2 δ) = 0 := by simp [birthRPerpSq, localBirth23_p2]
          have hx0 : birthXShift (localBirth23_p2 δ) / δ = 3 / 4 := by
            simp [birthXShift, localBirth23_p2]; field_simp [hδ.ne']
          rw [hr0, birthRadBump_one_of_le hρ (by positivity), one_mul, hx0]; rfl
        rw [hy2, hxs_T₂, show (3 * δ / 4) / δ = 3 / 4 by field_simp [hδ.ne'], hp2]; ring
      dsimp [ε_mid]; linarith [hU.2.2.2]
    obtain ⟨θ, hcos, hsin⟩ := exists_polar_angle (a := α T₂ 0) (b := α T₂ 1)
      (r := Real.sqrt rT2_sq) (Real.sqrt_pos.mpr hrT2_pos) (by rw [Real.sq_sqrt hrT2_pos.le])
    let t₀ : ℝ := -(1 / 4) * Real.log (rT2_sq / ε_mid)
    have ht₀_pos : 0 < t₀ := by
      have hlog_neg : Real.log (rT2_sq / ε_mid) < 0 :=
        Real.log_neg (div_pos hrT2_pos hε_pos) ((div_lt_one hε_pos).mpr hrT2_lt_ε)
      dsimp [t₀]; linarith
    have hexp4 : Real.exp (-4 * t₀) = rT2_sq / ε_mid := by
      have harg : -4 * t₀ = Real.log (rT2_sq / ε_mid) := by dsimp [t₀]; ring
      rw [harg, Real.exp_log (div_pos hrT2_pos hε_pos)]
    have hexp2 : Real.exp (-2 * t₀) = Real.sqrt rT2_sq / Real.sqrt ε_mid := by
      have hsq : (Real.exp (-2 * t₀)) ^ 2 = (Real.sqrt rT2_sq / Real.sqrt ε_mid) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (-2 * t₀) = -4 * t₀ by ring, hexp4,
          div_pow, Real.sq_sqrt hrT2_pos.le, Real.sq_sqrt hε_pos.le]
      have hnn1 : 0 ≤ Real.exp (-2 * t₀) := (Real.exp_pos _).le
      have hnn2 : 0 ≤ Real.sqrt rT2_sq / Real.sqrt ε_mid := by positivity
      nlinarith
    have hαT2_eq : α T₂ = rot01 θ (W_b.flow t₀ z_mid) := by
      rw [hflow_fwd t₀ ht₀_pos.le]
      have hy2 : α T₂ 2 = 3 * δ / 4 - rT2_sq := by
        have := hxs_T₂; dsimp [rT2_sq, birthXShift] at this ⊢; rw [h34_T₂.1, h34_T₂.2] at this; linarith
      apply euc5_ext
      · simp only [rot01, γ_fwd, mkEuc5_zero, mkEuc5_one, hexp2, mul_zero, sub_zero]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hε_pos).ne', mul_comm]; exact hcos
      · simp only [rot01, γ_fwd, mkEuc5_zero, mkEuc5_one, hexp2, mul_zero, add_zero]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hε_pos).ne', mul_comm]; exact hsin
      · simp only [rot01, γ_fwd, mkEuc5_two, hexp4]
        rw [mul_div_cancel₀ _ hε_pos.ne']; exact hy2
      · simp [rot01, γ_fwd, h34_T₂.1]
      · simp [rot01, γ_fwd, h34_T₂.2]
    have hα0_rot : α 0 = rot01 θ (W_b.flow (t₀ - T₂) z_mid) := by
      rw [hα0_eq, hαT2_eq, hflow_rot, W_b.flow_add, show -T₂ + t₀ = t₀ - T₂ by ring]
    have hf_s_eq : localBirth23Fun ρ δ (W_b.flow (t₀ - T₂) z_mid) = c_below := by
      rw [← localBirth23Fun_rot01 ρ δ θ, ← hα0_rot, hα_0]
    have hs_eq : t₀ - T₂ = T_bot := by
      rcases lt_trichotomy (t₀ - T₂) T_bot with hlt | heq | hgt
      · exfalso
        -- On `[t₀ - T₂, T_bot]`, `f` is constant `= c_below`, contradicting `deriv > 0` at midpoint!
        let mid_s : ℝ := (t₀ - T₂ + T_bot) / 2
        have hconst_mid : ∀ u ∈ Set.Ioo (t₀ - T₂) T_bot, localBirth23Fun ρ δ (W_b.flow u z_mid) = c_below :=
          fun u hu => le_antisymm (by rw [← hTbot_eq]; exact hf_mono_flow z_mid hu.2.le)
            (by rw [← hf_s_eq]; exact hf_mono_flow z_mid hu.1.le)
        have hderiv0 : deriv (fun u => localBirth23Fun ρ δ (W_b.flow u z_mid)) mid_s = 0 := by
          have hev : (fun u => localBirth23Fun ρ δ (W_b.flow u z_mid)) =ᶠ[𝓝 mid_s] fun _ => c_below :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by dsimp [mid_s]; linarith, by dsimp [mid_s]; linarith⟩)
              hconst_mid
          rw [hev.deriv_eq, deriv_const]
        have hf_mid : localBirth23Fun ρ δ (W_b.flow mid_s z_mid) = c_below :=
          hconst_mid mid_s ⟨by dsimp [mid_s]; linarith, by dsimp [mid_s]; linarith⟩
        have hnorm_mid := (hslab_y2_norm _ (hrp_lt_rho mid_s).le hf_mid.ge (by rw [hf_mid]; linarith)).2
        have hderiv_pos : 0 < deriv (fun u => localBirth23Fun ρ δ (W_b.flow u z_mid)) mid_s := by
          rw [(hf_deriv_flow z_mid mid_s).deriv, birthRadCut_one hRbig_pos hnorm_mid, one_mul]
          rw [(fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall _).2]
          exact ⟨fun h => by have := h0_pos mid_s; rw [h] at this; simp [localBirth23_p2] at this,
                 fun h => by have := h0_pos mid_s; rw [h] at this; simp [localBirth23_p3] at this⟩
        linarith
      · exact heq
      · exfalso
        have := hf_mid_strict (le_rfl : T_bot ≤ T_bot) hgt.le hgt
        linarith [hf_s_eq, hTbot_eq]
    rw [hs_eq] at hα0_rot
    have hα0_mk : α 0 = mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) c_below 0 0 := by
      rw [hα0_rot]; change rot01 θ z_bot = _; rw [hzbot_mk]
      apply euc5_ext <;> simp [rot01] <;> ring
    rw [hα0_mk]
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [mkEuc5_zero, mkEuc5_one]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith

end BirthGradVF

end Poincare4DModern.Outer
