import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelOneConnectedAndCollar5D
import Submission.P4D.Poincare4DModern.DiffTop.GradientFlowAndTrajectoryTubes5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseSurgery

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 (Part A) — Wall-Trapped Regular Cobordism Product Theorem & Smooth Level Diffeomorphisms

This module establishes the general wall-trapped regular cobordism flow infrastructure on ANY
smooth Hausdorff 5-manifold `X` (specializing immediately to `CappedInterior U` and to `Euc 5`),
using ONLY Lean's standard logical foundations (`propext`, `Classical.choice`, `Quot.sound`):

1. **Part 1 — General 5-Manifold Wall-Window Trapping (`HasAlternatingWallSignsOn`,
   `selfTrappingWindowOn_backward_avoiding`, `selfTrappingWindowOn_forward_avoiding`)**:
   - Generalizes `WallTrappedSelfIndex5D.HasAlternatingWallSigns` and
     `WallTrappedMorseSmaleUnconditional5D.selfTrappingWindow_backward_avoiding` /
     `MiddleLevelOneConnectedAndCollar5D.selfTrappingWindow_forward_avoiding` from `CappedInterior U`
     to an arbitrary smooth Hausdorff 5-manifold `X`.
   - Provides a direct bridge `hasAlternatingWallSignsOn_of_cappedInterior` from
     `WallTrappedSelfIndex5D.HasAlternatingWallSigns`.

2. **Part 2 — Wall-Trapped Regular Cobordism Product Theorem (`WallTrappedRegularStripData5D` &
   `product_of_wallTrapped_regular_strip_5d`)**:
   - Given a smooth Hausdorff 5-manifold `X`, `C^∞` functions `F, r_sm : X → ℝ`, strictly increasing
     unbounded wall cuts `slabCut : ℕ → ℝ` with radii `δ_wall : ℕ → ℝ`, a `C^∞` wall-trapped
     gradient-like vector field `X_vf` (`HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_vf`),
     and a regular closed strip `[a, b]` (`a < b`, compact sublevel slabs `{r_sm ≤ slabCut k ∧ F ∈ [a, b]}`,
     `0 < X_vf.lieDeriv F` throughout `F⁻¹([a, b])`):
     - constructs the globally pasted unit-speed level-shifting flow `Φ : ℝ → X → X` on `F⁻¹([a, b])`
       with local `C^∞` realizations `Φ_N`, exact level shift `F (Φ t x) = F x + t`, exact group law,
       one-sided trapping `r_sm x < slabCut (2*N+2) → r_sm (Φ t x) < slabCut (2*N+3)`, and
       two-sided 3-slab trapping `slabCut m < r_sm x < slabCut (m+1) → slabCut (m-1) < r_sm (Φ t x) < slabCut (m+2)`
       (for `1 ≤ m`);
     - constructs the explicit strip homeomorphism
       `e : {x : X // F x ∈ Set.Icc a b} ≃ₜ {x : X // F x = a} × unitInterval`
       satisfying `e ⟨x, _⟩ = (⟨x, _⟩, 0)` on `{F = a}`, `(e w).2 = 1 ↔ F w.1 = b`, and
       `((e w).2 : ℝ) = (F w.1 - a) / (b - a)`;
     - proves `C^∞` level-to-level diffeomorphism `levelHomeo : {x : X // F x = a} ≃ₜ {x : X // F x = b}`
       (both `ContMDiff ∞` with respect to `regularLevelChartedSpace`!) AND `C^∞` interior
       diffeomorphism on `F⁻¹(Set.Ioo a b)`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — General 5-Manifold Alternating Wall Signs & Self-Trapping Windows -/

section GeneralWallTrapping5D

/-- Open wall window on an arbitrary space `X`: `(-∞, slabCut hi)` or `(slabCut j, slabCut hi)`. -/
def openWallWindowOn {X : Type*} (r_sm : X → ℝ) (slabCut : ℕ → ℝ)
    (lo : Option ℕ) (hi : ℕ) : Set X :=
  match lo with
  | none => {x | r_sm x < slabCut hi}
  | some j => {x | slabCut j < r_sm x ∧ r_sm x < slabCut hi}

/-- Closed wall window on an arbitrary space `X`: `(-∞, slabCut hi]` or `[slabCut j, slabCut hi]`. -/
def closedWallWindowOn {X : Type*} (r_sm : X → ℝ) (slabCut : ℕ → ℝ)
    (lo : Option ℕ) (hi : ℕ) : Set X :=
  match lo with
  | none => {x | r_sm x ≤ slabCut hi}
  | some j => {x | slabCut j ≤ r_sm x ∧ r_sm x ≤ slabCut hi}

lemma openWallWindowOn_subset_closed {X : Type*} (r_sm : X → ℝ) (slabCut : ℕ → ℝ)
    (lo : Option ℕ) (hi : ℕ) :
    openWallWindowOn r_sm slabCut lo hi ⊆ closedWallWindowOn r_sm slabCut lo hi := by
  cases lo with
  | none => exact fun _ hx => le_of_lt (show r_sm _ < slabCut hi from hx)
  | some _ => exact fun _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩

lemma isOpen_openWallWindowOn {X : Type*} [TopologicalSpace X]
    {r_sm : X → ℝ} (hr_cont : Continuous r_sm) (slabCut : ℕ → ℝ) (lo : Option ℕ) (hi : ℕ) :
    IsOpen (openWallWindowOn r_sm slabCut lo hi) := by
  cases lo with
  | none => exact isOpen_lt hr_cont continuous_const
  | some _ => exact (isOpen_lt continuous_const hr_cont).inter (isOpen_lt hr_cont continuous_const)

/-- Strict alternating wall-collar signs for a smooth vector field `X_vf` on an arbitrary smooth
5-manifold `X` relative to `(r_sm, slabCut, δ_wall)` with polarity `s : Bool` (`s = true`: even
walls push right `> 0`, odd walls push left `< 0`; `s = false`: reversed). -/
def HasAlternatingWallSignsOn {X : Type*} [TopologicalSpace X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (r_sm : X → ℝ) (slabCut δ_wall : ℕ → ℝ) (s : Bool)
    (X_vf : SmoothVectorField 5 X) : Prop :=
  (∀ (k : ℕ) (x : X), |r_sm x - slabCut (2 * k)| ≤ δ_wall (2 * k) →
    if s then 0 < X_vf.lieDeriv r_sm x else X_vf.lieDeriv r_sm x < 0) ∧
  (∀ (k : ℕ) (x : X), |r_sm x - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
    if s then X_vf.lieDeriv r_sm x < 0 else 0 < X_vf.lieDeriv r_sm x)

lemma HasAlternatingWallSignsOn.neg {X : Type*} [TopologicalSpace X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {s : Bool} {X_vf : SmoothVectorField 5 X}
    (hX : HasAlternatingWallSignsOn r_sm slabCut δ_wall s X_vf) :
    HasAlternatingWallSignsOn r_sm slabCut δ_wall (!s) X_vf.neg := by
  have hneg : ∀ x, X_vf.neg.lieDeriv r_sm x = -X_vf.lieDeriv r_sm x := fun x => by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  constructor
  · intro k x hx
    have h1 := hX.1 k x hx
    rw [hneg x]
    cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith
  · intro k x hx
    have h1 := hX.2 k x hx
    rw [hneg x]
    cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith

/-- Direct conversion from `WallTrappedSelfIndex5D.HasAlternatingWallSigns` on `CappedInterior U`
to `HasAlternatingWallSignsOn`. -/
lemma hasAlternatingWallSignsOn_of_cappedInterior
    {P : Type} [MetricSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ} {s : Bool}
    {X_vf : SmoothVectorField 5 (CappedInterior U)}
    (hX : HasAlternatingWallSigns r_sm slabCut δ_wall s X_vf) :
    HasAlternatingWallSignsOn (r_sm ∘ Subtype.val) slabCut δ_wall s X_vf :=
  hX

/-- General 5-manifold backward self-trapping theorem on an open wall window avoiding an obstacle
set `Obs`. -/
theorem selfTrappingWindowOn_backward_avoiding
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {r_sm : X → ℝ} (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_norm : SmoothVectorField 5 X} {Φ_norm : ℝ → X → X}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ_norm))
    (hΦ_deriv : ∀ (h : X → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {W Obs : Set X} (hW_open : IsOpen W)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {lo : Option ℕ} {hi : ℕ}
    (hwall_hi : ∀ w ∈ W, |r_sm w - slabCut hi| ≤ δ_wall hi → 0 < X_norm.lieDeriv r_sm w)
    (hwall_lo : ∀ l : ℕ, lo = some l → ∀ w ∈ W, |r_sm w - slabCut l| ≤ δ_wall l →
      X_norm.lieDeriv r_sm w < 0)
    {a_lo b_hi : ℝ}
    (hK_W : ∀ w ∈ closedWallWindowOn r_sm slabCut lo hi,
      a_lo ≤ g w → g w ≤ b_hi → w ∉ Obs → w ∈ W)
    {z : X} (hz_win : z ∈ openWallWindowOn r_sm slabCut lo hi)
    (hgz_hi : g z ≤ b_hi) {T_lo : ℝ} (hT_le0 : T_lo ≤ 0) (hT_lo : a_lo ≤ g z + T_lo)
    (hno_obs : ∀ τ ∈ Set.Icc T_lo 0, Φ_norm τ z ∉ Obs) :
    ∀ τ ∈ Set.Icc T_lo 0,
      Φ_norm τ z ∈ openWallWindowOn r_sm slabCut lo hi ∧
      g (Φ_norm τ z) = g z + τ ∧ Φ_norm τ z ∈ W := by
  classical
  let T : ℝ := -T_lo
  have hT0 : 0 ≤ T := by dsimp [T]; linarith
  have hO_open : IsOpen (openWallWindowOn r_sm slabCut lo hi) :=
    isOpen_openWallWindowOn hr_sm.continuous slabCut lo hi
  have hflow_cont : Continuous (fun t : ℝ => Φ_norm (-t) z) :=
    hΦ_cont.comp (continuous_neg.prodMk continuous_const)
  have hderiv_neg : ∀ (h : X → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t : ℝ, HasDerivAt (fun u => h (Φ_norm (-u) z)) (-X_norm.lieDeriv h (Φ_norm (-t) z)) t := by
    intro h hh t
    have hd := (hΦ_deriv h hh (-t) z).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using hd
  have hmain : ∀ t ∈ Set.Icc 0 T,
      Φ_norm (-t) z ∈ openWallWindowOn r_sm slabCut lo hi ∧ g (Φ_norm (-t) z) = g z - t := by
    let Good : Set ℝ := {t ∈ Set.Icc 0 T | ∀ u ∈ Set.Icc 0 t,
      Φ_norm (-u) z ∈ openWallWindowOn r_sm slabCut lo hi ∧ g (Φ_norm (-u) z) = g z - u}
    have h0_Good : (0 : ℝ) ∈ Good := ⟨⟨le_rfl, hT0⟩, fun u hu => by
      have hu0 : u = 0 := le_antisymm hu.2 hu.1
      subst hu0; rw [neg_zero, hΦ0, sub_zero]; exact ⟨hz_win, rfl⟩⟩
    have hGood_bdd : BddAbove Good := ⟨T, fun t ht => ht.1.2⟩
    let t_star : ℝ := sSup Good
    have ht_star_Icc : t_star ∈ Set.Icc 0 T :=
      ⟨le_csSup hGood_bdd h0_Good, csSup_le ⟨0, h0_Good⟩ fun t ht => ht.1.2⟩
    have hbefore : ∀ u ∈ Set.Ico 0 t_star,
        Φ_norm (-u) z ∈ openWallWindowOn r_sm slabCut lo hi ∧ g (Φ_norm (-u) z) = g z - u := fun u hu => by
      obtain ⟨t', ht'_G, hut'⟩ := exists_lt_of_lt_csSup ⟨0, h0_Good⟩ hu.2
      exact ht'_G.2 u ⟨hu.1, hut'.le⟩
    have hg_star : g (Φ_norm (-t_star) z) = g z - t_star := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0, sub_zero]
      · have hlim1 : Tendsto (fun u => g (Φ_norm (-u) z)) (𝓝[<] t_star) (𝓝 (g (Φ_norm (-t_star) z))) :=
          (hg.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun u => g z - u) (𝓝[<] t_star) (𝓝 (g z - t_star)) :=
          (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine tendsto_nhds_unique (hlim1.congr' ?_) hlim2
        filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
        exact (hbefore u ⟨hu.1.le, hu.2⟩).2
    have hstar_cl : Φ_norm (-t_star) z ∈ closedWallWindowOn r_sm slabCut lo hi := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0]; exact openWallWindowOn_subset_closed r_sm slabCut lo hi hz_win
      · have hlim : Tendsto (fun u => r_sm (Φ_norm (-u) z)) (𝓝[<] t_star)
            (𝓝 (r_sm (Φ_norm (-t_star) z))) :=
          (hr_sm.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        cases lo with
        | none =>
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
          exact le_of_lt (hbefore u ⟨hu.1.le, hu.2⟩).1
        | some l =>
          refine ⟨ge_of_tendsto hlim ?_, le_of_tendsto hlim ?_⟩
          · filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
            exact le_of_lt (hbefore u ⟨hu.1.le, hu.2⟩).1.1
          · filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
            exact le_of_lt (hbefore u ⟨hu.1.le, hu.2⟩).1.2
    have hstar_W : Φ_norm (-t_star) z ∈ W :=
      hK_W _ hstar_cl (by rw [hg_star]; dsimp [T] at ht_star_Icc; linarith [ht_star_Icc.2])
        (by rw [hg_star]; linarith [ht_star_Icc.1])
        (hno_obs (-t_star) ⟨by dsimp [T] at ht_star_Icc; linarith [ht_star_Icc.2], by linarith [ht_star_Icc.1]⟩)
    have hstar_open : Φ_norm (-t_star) z ∈ openWallWindowOn r_sm slabCut lo hi := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0]; exact hz_win
      · have hlt_hi : r_sm (Φ_norm (-t_star) z) < slabCut hi := by
          have hle_hi : r_sm (Φ_norm (-t_star) z) ≤ slabCut hi := by
            cases lo with
            | none => exact hstar_cl
            | some _ => exact hstar_cl.2
          refine lt_of_le_of_ne hle_hi fun hEq => ?_
          have hwall_at : |r_sm (Φ_norm (-t_star) z) - slabCut hi| ≤ δ_wall hi := by
            rw [hEq, sub_self, abs_zero]; exact (hδ_pos hi).le
          have hd_neg : -X_norm.lieDeriv r_sm (Φ_norm (-t_star) z) < 0 :=
            neg_lt_zero.mpr (hwall_hi _ hstar_W hwall_at)
          have hslope := hasDerivAt_iff_tendsto_slope.mp (hderiv_neg r_sm hr_sm t_star)
          have hev := hslope.eventually (Iio_mem_nhds hd_neg)
          rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε_pos, hε⟩
          let u : ℝ := max 0 (t_star - ε / 2)
          have hu_lt : u < t_star := max_lt hpos (by linarith)
          have hu_ge0 : 0 ≤ u := le_max_left _ _
          have hu_dist : dist u t_star < ε := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
            have : t_star - ε / 2 ≤ u := le_max_right _ _
            linarith
          have hsl : slope (fun s => r_sm (Φ_norm (-s) z)) t_star u < 0 :=
            hε ⟨Metric.mem_ball.mpr hu_dist, ne_of_lt hu_lt⟩
          rw [slope_def_field] at hsl
          have hu_hi : r_sm (Φ_norm (-u) z) < slabCut hi := by
            have h1 := (hbefore u ⟨hu_ge0, hu_lt⟩).1
            cases lo with
            | none => exact h1
            | some _ => exact h1.2
          have hnum : r_sm (Φ_norm (-u) z) - r_sm (Φ_norm (-t_star) z) < 0 := by linarith
          have hden : u - t_star < 0 := sub_neg.mpr hu_lt
          have hpos_div : 0 < (r_sm (Φ_norm (-u) z) - r_sm (Φ_norm (-t_star) z)) / (u - t_star) :=
            div_pos_of_neg_of_neg hnum hden
          linarith
        cases lo with
        | none => exact hlt_hi
        | some l =>
          refine ⟨lt_of_le_of_ne hstar_cl.1 fun hEq => ?_, hlt_hi⟩
          have hwall_at : |r_sm (Φ_norm (-t_star) z) - slabCut l| ≤ δ_wall l := by
            rw [← hEq, sub_self, abs_zero]; exact (hδ_pos l).le
          have hd_pos : 0 < -X_norm.lieDeriv r_sm (Φ_norm (-t_star) z) :=
            neg_pos.mpr (hwall_lo l rfl _ hstar_W hwall_at)
          have hslope := hasDerivAt_iff_tendsto_slope.mp (hderiv_neg r_sm hr_sm t_star)
          have hev := hslope.eventually (Ioi_mem_nhds hd_pos)
          rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε_pos, hε⟩
          let u : ℝ := max 0 (t_star - ε / 2)
          have hu_lt : u < t_star := max_lt hpos (by linarith)
          have hu_ge0 : 0 ≤ u := le_max_left _ _
          have hu_dist : dist u t_star < ε := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
            have : t_star - ε / 2 ≤ u := le_max_right _ _
            linarith
          have hsl : 0 < slope (fun s => r_sm (Φ_norm (-s) z)) t_star u :=
            hε ⟨Metric.mem_ball.mpr hu_dist, ne_of_lt hu_lt⟩
          rw [slope_def_field] at hsl
          have hu_lo : slabCut l < r_sm (Φ_norm (-u) z) := (hbefore u ⟨hu_ge0, hu_lt⟩).1.1
          have hnum : 0 < r_sm (Φ_norm (-u) z) - r_sm (Φ_norm (-t_star) z) := by linarith
          have hden : u - t_star < 0 := sub_neg.mpr hu_lt
          have hneg_div : (r_sm (Φ_norm (-u) z) - r_sm (Φ_norm (-t_star) z)) / (u - t_star) < 0 :=
            div_neg_of_pos_of_neg hnum hden
          linarith
    have ht_star_Good : t_star ∈ Good := by
      refine ⟨ht_star_Icc, fun u hu => ?_⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact ⟨hstar_open, hg_star⟩
      · exact hbefore u ⟨hu.1, hlt⟩
    have ht_star_eq_T : t_star = T := by
      refine le_antisymm ht_star_Icc.2 ?_
      by_contra hlt
      push Not at hlt
      have hopen_both : IsOpen (W ∩ openWallWindowOn r_sm slabCut lo hi) := hW_open.inter hO_open
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hopen_both.mem_nhds ⟨hstar_W, hstar_open⟩))
      let t_next : ℝ := min T (t_star + ε / 2)
      have ht_next_gt : t_star < t_next := lt_min hlt (by linarith)
      have ht_next_Good : t_next ∈ Good := by
        refine ⟨⟨le_trans ht_star_Icc.1 ht_next_gt.le, min_le_left _ _⟩, fun u hu => ?_⟩
        by_cases hu_le : u ≤ t_star
        · exact ht_star_Good.2 u ⟨hu.1, hu_le⟩
        · push Not at hu_le
          have hu_ball : u ∈ Metric.ball t_star ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            have : t_next ≤ t_star + ε / 2 := min_le_right _ _
            linarith [hu.2]
          refine ⟨(hε_sub hu_ball).2, ?_⟩
          let h_aux : ℝ → ℝ := fun s => g (Φ_norm (-s) z) + s
          have hh_d : ∀ s ∈ Metric.ball t_star ε, HasDerivAt h_aux 0 s := fun s hs => by
            have hd := (hderiv_neg g hg s).add (hasDerivAt_id s)
            rw [hXn_g _ (hε_sub hs).1, neg_add_cancel] at hd
            exact hd
          have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_ball t_star ε)
            (fun s hs => (hh_d s hs).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [fderivWithin_of_isOpen Metric.isOpen_ball hs, (hh_d s hs).hasFDerivAt.fderiv]
              ext; simp)
            hu_ball (Metric.mem_ball_self hε_pos)
          dsimp only [h_aux] at hconst
          linarith [hg_star]
      exact not_lt_of_ge (le_csSup hGood_bdd ht_next_Good) ht_next_gt
    rw [ht_star_eq_T] at ht_star_Good
    exact ht_star_Good.2
  intro τ hτ
  have hres := hmain (-τ) ⟨by linarith [hτ.2], by dsimp [T]; linarith [hτ.1]⟩
  rw [neg_neg] at hres
  have hg_eq : g (Φ_norm τ z) = g z + τ := by linarith [hres.2]
  have hW_mem : Φ_norm τ z ∈ W :=
    hK_W _ (openWallWindowOn_subset_closed r_sm slabCut lo hi hres.1)
      (by rw [hg_eq]; linarith [hτ.1]) (by rw [hg_eq]; linarith [hτ.2]) (hno_obs τ hτ)
  exact ⟨hres.1, hg_eq, hW_mem⟩

/-- General 5-manifold forward self-trapping theorem derived from
`selfTrappingWindowOn_backward_avoiding` via `(X_norm.neg, -g, fun τ z => Φ_norm (-τ) z)`. -/
theorem selfTrappingWindowOn_forward_avoiding
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {r_sm : X → ℝ} (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_norm : SmoothVectorField 5 X} {Φ_norm : ℝ → X → X}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ_norm))
    (hΦ_deriv : ∀ (h : X → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {W Obs : Set X} (hW_open : IsOpen W)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {lo : Option ℕ} {hi : ℕ}
    (hwall_hi : ∀ w ∈ W, |r_sm w - slabCut hi| ≤ δ_wall hi → X_norm.lieDeriv r_sm w < 0)
    (hwall_lo : ∀ l : ℕ, lo = some l → ∀ w ∈ W, |r_sm w - slabCut l| ≤ δ_wall l →
      0 < X_norm.lieDeriv r_sm w)
    {a_lo b_hi : ℝ}
    (hK_W : ∀ w ∈ closedWallWindowOn r_sm slabCut lo hi,
      a_lo ≤ g w → g w ≤ b_hi → w ∉ Obs → w ∈ W)
    {z : X} (hz_win : z ∈ openWallWindowOn r_sm slabCut lo hi)
    (hgz_lo : a_lo ≤ g z) {T_hi : ℝ} (hT_ge0 : 0 ≤ T_hi) (hT_hi : g z + T_hi ≤ b_hi)
    (hno_obs : ∀ τ ∈ Set.Icc 0 T_hi, Φ_norm τ z ∉ Obs) :
    ∀ τ ∈ Set.Icc 0 T_hi,
      Φ_norm τ z ∈ openWallWindowOn r_sm slabCut lo hi ∧
      g (Φ_norm τ z) = g z + τ ∧ Φ_norm τ z ∈ W := by
  let gNeg : X → ℝ := fun w => -g w
  have hgNeg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ gNeg := hg.neg
  let ΦNeg : ℝ → X → X := fun t x => Φ_norm (-t) x
  have hΦNeg0 : ∀ x, ΦNeg 0 x = x := fun x => by dsimp only [ΦNeg]; rw [neg_zero, hΦ0]
  have hΦNeg_cont : Continuous (Function.uncurry ΦNeg) :=
    hΦ_cont.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)
  have hlie_neg : ∀ (h : X → ℝ) (w : X), X_norm.neg.lieDeriv h w = -X_norm.lieDeriv h w := fun h w => by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  have hΦNeg_deriv : ∀ (h : X → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (ΦNeg τ x)) (X_norm.neg.lieDeriv h (ΦNeg t x)) t := by
    intro h hh t x
    have hd := (hΦ_deriv h hh (-t) x).comp t (hasDerivAt_neg t)
    rw [hlie_neg]
    simpa [ΦNeg, Function.comp_def] using hd
  have hXn_gNeg : ∀ w ∈ W, X_norm.neg.lieDeriv gNeg w = 1 := fun w hw => by
    rw [hlie_neg]
    have h1 := (hΦ_deriv g hg 0 w).neg
    have h2 := hΦ_deriv gNeg hgNeg 0 w
    rw [hΦ0] at h1 h2
    have hEq : X_norm.lieDeriv gNeg w = -X_norm.lieDeriv g w := h2.unique h1
    rw [hEq, neg_neg]
    exact hXn_g w hw
  have hback := selfTrappingWindowOn_backward_avoiding hr_sm hδ_pos hgNeg (X_norm := X_norm.neg)
    (Φ_norm := ΦNeg) hΦNeg0 hΦNeg_cont hΦNeg_deriv hW_open hXn_gNeg
    (lo := lo) (hi := hi)
    (fun w hw hwal => by rw [hlie_neg]; linarith [hwall_hi w hw hwal])
    (fun l hl w hw hwal => by rw [hlie_neg]; linarith [hwall_lo l hl w hw hwal])
    (a_lo := -b_hi) (b_hi := -a_lo)
    (fun w hw h1 h2 hobs => hK_W w hw (by dsimp only [gNeg] at h2; linarith)
      (by dsimp only [gNeg] at h1; linarith) hobs)
    hz_win (by dsimp only [gNeg]; linarith)
    (T_lo := -T_hi) (by linarith) (by dsimp only [gNeg]; linarith)
    (fun τ hτ => hno_obs (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  intro τ hτ
  have hres := hback (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  simp only [ΦNeg, neg_neg, gNeg] at hres
  exact ⟨hres.1, by linarith [hres.2.1], hres.2.2⟩

end GeneralWallTrapping5D

/-! ## Part 2 — Wall-Trapped Regular Cobordism Product Theorem (`product_of_wallTrapped_regular_strip_5d`) -/

section WallTrappedRegularStrip5D

/-- Packaged output of the Wall-Trapped Regular Cobordism Product Theorem on `F⁻¹([a, b])`:
includes the global level-shifting flow `Φ`, local `C^∞` flow realizations `Φ_N`, exact one-sided
and 3-slab wall trapping, the explicit product homeomorphism
`stripHomeo : {x : X // F x ∈ Set.Icc a b} ≃ₜ {x : X // F x = a} × unitInterval`,
and the smooth (`C^∞`) level-to-level diffeomorphism `levelHomeo : {x : X // F x = a} ≃ₜ {x : X // F x = b}`
with respect to `regularLevelChartedSpace`! -/
structure WallTrappedRegularStripData5D
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (F r_sm : X → ℝ) (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (slabCut : ℕ → ℝ) (a b : ℝ)
    (hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x)
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x) where
  Φ : ℝ → X → X
  Φ_zero : ∀ x, a ≤ F x → F x ≤ b → Φ 0 x = x
  Φ_F : ∀ x t, a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b → F (Φ t x) = F x + t
  Φ_add : ∀ x s t, a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b →
    a ≤ F x + (s + t) → F x + (s + t) ≤ b → Φ s (Φ t x) = Φ (s + t) x
  Φ_inv : ∀ x t, a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b → Φ (-t) (Φ t x) = x
  Φ_trap : ∀ (N : ℕ) (x : X) (t : ℝ), r_sm x < slabCut (2 * N + 2) →
    a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b → r_sm (Φ t x) < slabCut (2 * N + 3)
  Φ_trap_3slab : ∀ (m : ℕ), 1 ≤ m → ∀ (x : X) (t : ℝ),
    slabCut m < r_sm x → r_sm x < slabCut (m + 1) →
    a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b →
    slabCut (m - 1) < r_sm (Φ t x) ∧ r_sm (Φ t x) < slabCut (m + 2)
  Φ_N : ℕ → ℝ → X → X
  Φ_N_sm : ∀ N, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ_N N))
  Φ_eq_N : ∀ (N : ℕ) (x : X) (t : ℝ), r_sm x < slabCut (2 * N + 2) →
    a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b → Φ t x = Φ_N N t x
  stripHomeo : {x : X // F x ∈ Set.Icc a b} ≃ₜ {x : X // F x = a} × unitInterval
  stripHomeo_bot : ∀ x : {x : X // F x = a}, ∀ hmem : F x.1 ∈ Set.Icc a b,
    stripHomeo ⟨x.1, hmem⟩ = (x, 0)
  stripHomeo_top_iff : ∀ w : {x : X // F x ∈ Set.Icc a b},
    (stripHomeo w).2 = 1 ↔ F w.1 = b
  stripHomeo_snd : ∀ w : {x : X // F x ∈ Set.Icc a b},
    ((stripHomeo w).2 : ℝ) = (F w.1 - a) / (b - a)
  stripHomeo_symm_val : ∀ (x : {x : X // F x = a}) (t : unitInterval),
    (stripHomeo.symm (x, t)).1 = Φ ((t : ℝ) * (b - a)) x.1
  stripHomeo_symm_F : ∀ (x : {x : X // F x = a}) (t : unitInterval),
    F (stripHomeo.symm (x, t)).1 = a + (t : ℝ) * (b - a)
  levelHomeo : {x : X // F x = a} ≃ₜ {x : X // F x = b}
  levelHomeo_val : ∀ x : {x : X // F x = a}, (levelHomeo x).1 = Φ (b - a) x.1
  levelHomeo_symm_val : ∀ y : {x : X // F x = b}, (levelHomeo.symm y).1 = Φ (a - b) y.1
  levelHomeo_contMDiff :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := regularLevelChartedSpace hF_sm hreg_b
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ levelHomeo
  levelHomeo_symm_contMDiff :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := regularLevelChartedSpace hF_sm hreg_b
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ levelHomeo.symm
  smooth_int_fwd :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞
      (fun p : {x : X // F x = a} × ℝ => Φ (p.2 * (b - a)) p.1.1)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
  smooth_int_bwd :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    ∀ w₀ : X, a < F w₀ → F w₀ < b →
      ∃ bwd : X → {x : X // F x = a} × ℝ,
        (∀ w : X, a < F w → F w < b →
          (bwd w).1.1 = Φ (a - F w) w ∧ (bwd w).2 = (F w - a) / (b - a)) ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) ∞ bwd {w : X | a < F w ∧ F w < b}

/-- Helper: if `0 < X_vf.lieDeriv F x`, then `¬ IsCriticalPt 5 F x`. -/
lemma not_isCriticalPt_of_lieDeriv_pos
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F : X → ℝ} {X_vf : SmoothVectorField 5 X} {x : X}
    (hpos : 0 < X_vf.lieDeriv F x) : ¬ IsCriticalPt 5 F x := by
  intro hc
  have h0 : mfderivReal 5 F x = 0 := (mfderivReal_eq_zero_iff 5 F x).mpr hc
  have hval : X_vf.lieDeriv F x = 0 := by
    change mfderivReal 5 F x (X_vf.toFun x) = 0
    rw [h0]; rfl
  linarith

set_option maxHeartbeats 1200000 in
/-- **Wall-Trapped Regular Cobordism Product Theorem (`wallTrappedRegularStripData_5d`)**:
Constructs the complete `WallTrappedRegularStripData5D` package on ANY smooth metrizable
second-countable 5-manifold `X` with a `C^∞` function `F`, `C^∞` exhaustion `r_sm`, alternating-sign
wall-trapped `X_vf`, and compact sublevel height slabs on `[a, b]` (`a < b`) containing no critical points! -/
theorem wallTrappedRegularStripData_5d
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {X_vf : SmoothVectorField 5 X}
    (hX_walls : HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_vf)
    {a b : ℝ} (hab : a < b)
    (hK_cpt : ∀ k : ℕ, IsCompact {x : X | r_sm x ≤ slabCut k ∧ a ≤ F x ∧ F x ≤ b})
    (hX_pos : ∀ x : X, a ≤ F x → F x ≤ b → 0 < X_vf.lieDeriv F x) :
    Nonempty (WallTrappedRegularStripData5D F r_sm hF_sm slabCut a b
      (fun x hx => not_isCriticalPt_of_lieDeriv_pos (hX_pos x (le_of_eq hx.symm) (hx.symm ▸ hab.le)))
      (fun x hx => not_isCriticalPt_of_lieDeriv_pos (hX_pos x (hx.symm ▸ hab.le) (le_of_eq hx)))) := by
  classical
  have hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x := fun x hx =>
    not_isCriticalPt_of_lieDeriv_pos (hX_pos x (le_of_eq hx.symm) (hx.symm ▸ hab.le))
  have hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x := fun x hx =>
    not_isCriticalPt_of_lieDeriv_pos (hX_pos x (hx.symm ▸ hab.le) (le_of_eq hx))
  let U_reg : Set X := {x : X | 0 < X_vf.lieDeriv F x}
  have hUreg_open : IsOpen U_reg :=
    isOpen_lt continuous_const (X_vf.contMDiff_lieDeriv hF_sm).continuous
  -- Step 1: Compactly supported normalized collinear flows `(X_N, W_N, Φ_N)` on each sublevel!
  have hflow_N : ∀ N : ℕ,
      ∃ (X_N : SmoothVectorField 5 X) (W_N : Set X) (Φ_N : ℝ → X → X),
        IsOpen W_N ∧
        (∀ w : X, r_sm w ≤ slabCut (2 * N + 4) → a ≤ F w → F w ≤ b → w ∈ W_N) ∧
        (∀ w ∈ W_N, X_N.toFun w = (X_vf.lieDeriv F w)⁻¹ • X_vf.toFun w) ∧
        (∀ w ∈ W_N, X_N.lieDeriv F w = 1) ∧
        (∀ w, Φ_N 0 w = w) ∧
        (∀ s t w, Φ_N s (Φ_N t w) = Φ_N (s + t) w) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_N) ∧
        (∀ w, X_N.IsIntegralCurve (fun t => Φ_N t w) Set.univ) ∧
        (∀ (h : X → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
          ∀ t w, HasDerivAt (fun τ => h (Φ_N τ w)) (X_N.lieDeriv h (Φ_N t w)) t) := by
    intro N
    let K_reg : Set X := {x : X | r_sm x ≤ slabCut (2 * N + 4) ∧ a ≤ F x ∧ F x ≤ b}
    have hKreg_cpt : IsCompact K_reg := hK_cpt (2 * N + 4)
    have hKU : K_reg ⊆ U_reg := fun x hx => hX_pos x hx.2.1 hx.2.2
    obtain ⟨X_N, W_N, _, Φ_N, hW_open, hKW, _, _, _, _, hXn_col, hXn_F, hΦ0, hΦ_add, _, hΦ_sm,
      hΦ_curve, hΦ_deriv⟩ :=
      exists_compact_normalized_collinear_flow_5d hF_sm X_vf hKreg_cpt hUreg_open hKU fun _ hw => hw
    exact ⟨X_N, W_N, Φ_N, hW_open, fun w hr h1 h2 => hKW ⟨hr, h1, h2⟩,
      hXn_col, hXn_F, hΦ0, hΦ_add, hΦ_sm, hΦ_curve, hΦ_deriv⟩
  choose X_N W_N Φ_N hWN_open hKN_sub hXN_col hXN_F hΦN0 hΦN_add hΦN_sm hΦN_curve hΦN_deriv
    using hflow_N
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (Φ_N N)) := fun N => (hΦN_sm N).continuous
  -- Wall signs of `X_N` on `W_N ∩ U_reg`.
  have hXN_even : ∀ (N k : ℕ) (w : X), w ∈ W_N N →
      |r_sm w - slabCut (2 * k)| ≤ δ_wall (2 * k) → w ∈ U_reg → 0 < (X_N N).lieDeriv r_sm w := by
    intro N k w hw hwal hwU
    have hpos : 0 < mfderivReal 5 r_sm w (X_vf.toFun w) := by
      simpa [SmoothVectorField.lieDeriv] using hX_walls.1 k w hwal
    change 0 < mfderivReal 5 r_sm w ((X_N N).toFun w)
    rw [hXN_col N w hw, map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hwU) hpos
  have hXN_odd : ∀ (N k : ℕ) (w : X), w ∈ W_N N →
      |r_sm w - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) → w ∈ U_reg → (X_N N).lieDeriv r_sm w < 0 := by
    intro N k w hw hwal hwU
    have hneg : mfderivReal 5 r_sm w (X_vf.toFun w) < 0 := by
      simpa [SmoothVectorField.lieDeriv] using hX_walls.2 k w hwal
    change mfderivReal 5 r_sm w ((X_N N).toFun w) < 0
    rw [hXN_col N w hw, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hwU) hneg
  -- Step 2: Bidirectional one-sided trapping for `Φ_N N` on `[a, b]`!
  have htrap_N : ∀ (N : ℕ) (z : X) (t : ℝ),
      r_sm z < slabCut (2 * N + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      ∀ τ ∈ Set.uIcc 0 t,
        r_sm (Φ_N N τ z) < slabCut (2 * N + 3) ∧ F (Φ_N N τ z) = F z + τ ∧ Φ_N N τ z ∈ W_N N := by
    intro N z t hzr hza hzb hta htb τ hτ
    let WN' : Set X := W_N N ∩ U_reg
    have hWN'_open : IsOpen WN' := (hWN_open N).inter hUreg_open
    have hWN'_F : ∀ w ∈ WN', (X_N N).lieDeriv F w = 1 := fun w hw => hXN_F N w hw.1
    by_cases ht0 : t ≤ 0
    · have hτ' : τ ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hτ
      have hback := selfTrappingWindowOn_backward_avoiding hr_sm hδ_pos hF_sm
        (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
        (lo := none) (hi := 2 * (N + 1))
        (fun w hw hwal => hXN_even N (N + 1) w hw.1 hwal hw.2)
        (fun _ hl => by cases hl)
        (a_lo := a) (b_hi := b)
        (fun w hw h1 h2 _ => ⟨hKN_sub N w
          ((hw : r_sm w ≤ slabCut (2 * (N + 1))).trans (hslab_mono.monotone (by omega))) h1 h2,
          hX_pos w h1 h2⟩)
        (z := z) (by change r_sm z < slabCut (2 * (N + 1)); convert hzr using 2)
        hzb ht0 hta (Obs := ∅) (fun _ _ => Set.notMem_empty _) τ hτ'
      exact ⟨lt_trans hback.1 (hslab_mono (by omega)), hback.2.1, hback.2.2.1⟩
    · have ht_pos : 0 ≤ t := le_of_not_ge ht0
      have hτ' : τ ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht_pos] at hτ
      have hfwd := selfTrappingWindowOn_forward_avoiding hr_sm hδ_pos hF_sm
        (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
        (lo := none) (hi := 2 * (N + 1) + 1)
        (fun w hw hwal => hXN_odd N (N + 1) w hw.1 hwal hw.2)
        (fun _ hl => by cases hl)
        (a_lo := a) (b_hi := b)
        (fun w hw h1 h2 _ => ⟨hKN_sub N w
          ((hw : r_sm w ≤ slabCut (2 * (N + 1) + 1)).trans (hslab_mono.monotone (by omega))) h1 h2,
          hX_pos w h1 h2⟩)
        (z := z) (lt_trans hzr (hslab_mono (by omega)))
        hza ht_pos htb (Obs := ∅) (fun _ _ => Set.notMem_empty _) τ hτ'
      have hEq : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
      have h1 : r_sm (Φ_N N τ z) < slabCut (2 * N + 3) := hEq ▸ hfwd.1
      exact ⟨h1, hfwd.2.1, hfwd.2.2.1⟩
  -- Step 3: Two-sided 3-slab trapping for `Φ_N N` when `m + 2 ≤ 2 * N + 4`!
  have htrap_3slab_N : ∀ (N m : ℕ), 1 ≤ m → m + 2 ≤ 2 * N + 4 → ∀ (z : X) (t : ℝ),
      slabCut m < r_sm z → r_sm z < slabCut (m + 1) →
      a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      slabCut (m - 1) < r_sm (Φ_N N t z) ∧ r_sm (Φ_N N t z) < slabCut (m + 2) := by
    intro N m hm hleN z t hzm1 hzm2 hza hzb hta htb
    let WN' : Set X := W_N N ∩ U_reg
    have hWN'_open : IsOpen WN' := (hWN_open N).inter hUreg_open
    have hWN'_F : ∀ w ∈ WN', (X_N N).lieDeriv F w = 1 := fun w hw => hXN_F N w hw.1
    by_cases ht0 : t ≤ 0
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk1 : 1 ≤ k := by omega
        have hlo_eq : k + k - 1 = 2 * (k - 1) + 1 := by omega
        have hhi_eq : k + k + 2 = 2 * (k + 1) := by omega
        have hback := selfTrappingWindowOn_backward_avoiding hr_sm hδ_pos hF_sm
          (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
          (lo := some (k + k - 1)) (hi := k + k + 2)
          (fun w hw hwal => hXN_even N (k + 1) w hw.1 (by rwa [← hhi_eq]) hw.2)
          (fun l hl w hw hwal => by
            injection hl with hl'; subst hl'
            exact hXN_odd N (k - 1) w hw.1 (by rwa [← hlo_eq]) hw.2)
          (a_lo := a) (b_hi := b)
          (fun w hw h1 h2 _ => ⟨hKN_sub N w (hw.2.trans (hslab_mono.monotone hleN)) h1 h2, hX_pos w h1 h2⟩)
          (z := z) ⟨lt_trans (hslab_mono (by omega)) hzm1, lt_trans hzm2 (hslab_mono (by omega))⟩
          hzb ht0 hta (Obs := ∅) (fun _ _ => Set.notMem_empty _) t ⟨le_rfl, ht0⟩
        exact hback.1
      · have hhi_eq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        have hback := selfTrappingWindowOn_backward_avoiding hr_sm hδ_pos hF_sm
          (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
          (lo := some (2 * k + 1)) (hi := 2 * k + 1 + 1)
          (fun w hw hwal => hXN_even N (k + 1) w hw.1 (by rwa [← hhi_eq]) hw.2)
          (fun l hl w hw hwal => by
            injection hl with hl'; subst hl'
            exact hXN_odd N k w hw.1 hwal hw.2)
          (a_lo := a) (b_hi := b)
          (fun w hw h1 h2 _ => ⟨hKN_sub N w (hw.2.trans (hslab_mono.monotone (by omega))) h1 h2, hX_pos w h1 h2⟩)
          (z := z) ⟨hzm1, hzm2⟩
          hzb ht0 hta (Obs := ∅) (fun _ _ => Set.notMem_empty _) t ⟨le_rfl, ht0⟩
        exact ⟨lt_trans (hslab_mono (by omega)) hback.1.1, lt_trans hback.1.2 (hslab_mono (by omega))⟩
    · have ht_pos : 0 ≤ t := le_of_not_ge ht0
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hlo_eq : k + k = 2 * k := by omega
        have hhi_eq : k + k + 1 = 2 * k + 1 := by omega
        have hfwd := selfTrappingWindowOn_forward_avoiding hr_sm hδ_pos hF_sm
          (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
          (lo := some (k + k)) (hi := k + k + 1)
          (fun w hw hwal => hXN_odd N k w hw.1 (by rwa [← hhi_eq]) hw.2)
          (fun l hl w hw hwal => by
            injection hl with hl'; subst hl'
            exact hXN_even N k w hw.1 (by rwa [← hlo_eq]) hw.2)
          (a_lo := a) (b_hi := b)
          (fun w hw h1 h2 _ => ⟨hKN_sub N w (hw.2.trans (hslab_mono.monotone (by omega))) h1 h2, hX_pos w h1 h2⟩)
          (z := z) ⟨hzm1, hzm2⟩
          hza ht_pos htb (Obs := ∅) (fun _ _ => Set.notMem_empty _) t ⟨ht_pos, le_rfl⟩
        exact ⟨lt_trans (hslab_mono (by omega)) hfwd.1.1, lt_trans hfwd.1.2 (hslab_mono (by omega))⟩
      · have hlo_eq : 2 * k + 1 - 1 = 2 * k := by omega
        have hhi_eq : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
        have hfwd := selfTrappingWindowOn_forward_avoiding hr_sm hδ_pos hF_sm
          (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
          (lo := some (2 * k + 1 - 1)) (hi := 2 * k + 1 + 2)
          (fun w hw hwal => hXN_odd N (k + 1) w hw.1 (by rwa [← hhi_eq]) hw.2)
          (fun l hl w hw hwal => by
            injection hl with hl'; subst hl'
            exact hXN_even N k w hw.1 (by rwa [← hlo_eq]) hw.2)
          (a_lo := a) (b_hi := b)
          (fun w hw h1 h2 _ => ⟨hKN_sub N w (hw.2.trans (hslab_mono.monotone hleN)) h1 h2, hX_pos w h1 h2⟩)
          (z := z) ⟨lt_trans (hslab_mono (by omega)) hzm1, lt_trans hzm2 (hslab_mono (by omega))⟩
          hza ht_pos htb (Obs := ∅) (fun _ _ => Set.notMem_empty _) t ⟨ht_pos, le_rfl⟩
        exact hfwd.1
  -- Step 4: Agreement of `Φ_N N₁` and `Φ_N N₂` via ODE uniqueness!
  have hΦ_agree_le : ∀ {N₁ N₂ : ℕ} (_ : N₁ ≤ N₂) (z : X) (t : ℝ),
      r_sm z < slabCut (2 * N₁ + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      Φ_N N₁ t z = Φ_N N₂ t z := by
    intro N₁ N₂ hle z t hz1 hza hzb hta htb
    let V_open : Set ℝ := (fun τ => Φ_N N₁ τ z) ⁻¹' (W_N N₁ ∩ W_N N₂)
    have hV_open : IsOpen V_open :=
      ((hWN_open N₁).inter (hWN_open N₂)).preimage
        ((hΦN_cont N₁).comp (continuous_id.prodMk continuous_const))
    have hI_sub_V : Set.uIcc 0 t ⊆ V_open := by
      intro τ hτ
      have h1 := htrap_N N₁ z t hz1 hza hzb hta htb τ hτ
      have hr2 : r_sm (Φ_N N₁ τ z) ≤ slabCut (2 * N₂ + 4) :=
        h1.1.le.trans (hslab_mono.monotone (by omega))
      have hF_lo : a ≤ F (Φ_N N₁ τ z) := by
        rw [h1.2.1]
        have hτ1 : min 0 t ≤ τ := hτ.1
        rcases le_total 0 t with h0t | ht0
        · rw [min_eq_left h0t] at hτ1; linarith
        · rw [min_eq_right ht0] at hτ1; linarith
      have hF_hi : F (Φ_N N₁ τ z) ≤ b := by
        rw [h1.2.1]
        have hτ2 : τ ≤ max 0 t := hτ.2
        rcases le_total 0 t with h0t | ht0
        · rw [max_eq_right h0t] at hτ2; linarith
        · rw [max_eq_left ht0] at hτ2; linarith
      exact ⟨h1.2.2, hKN_sub N₂ _ hr2 hF_lo hF_hi⟩
    have hex_r : ∀ s : Set.uIcc 0 t, ∃ r : ℝ, 0 < r ∧ Metric.ball s.1 r ⊆ V_open :=
      fun s => Metric.isOpen_iff.mp hV_open s.1 (hI_sub_V s.2)
    choose r_pt hr_pos hr_sub using hex_r
    have hcov : Set.uIcc 0 t ⊆ ⋃ s : Set.uIcc 0 t, Metric.ball s.1 (r_pt s / 2) := fun s hs =>
      Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨s, hs⟩))⟩
    obtain ⟨S_fin, hS_cov⟩ := isCompact_uIcc.elim_finite_subcover
      (fun s : Set.uIcc 0 t => Metric.ball s.1 (r_pt s / 2)) (fun _ => Metric.isOpen_ball) hcov
    have hS_ne : S_fin.Nonempty := by
      obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 t))
      exact ⟨s, hs⟩
    let η : ℝ := S_fin.inf' hS_ne (fun s => r_pt s / 2)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => half_pos (hr_pos s)
    let loI : ℝ := min 0 t - η
    let hiI : ℝ := max 0 t + η
    have hIoo_sub : Set.Ioo loI hiI ⊆ V_open := by
      intro τ hτ
      let s₀ : ℝ := max (min 0 t) (min (max 0 t) τ)
      have hs₀_mem : s₀ ∈ Set.uIcc 0 t :=
        ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
      have hdist_s₀ : dist τ s₀ < η := by
        rw [Real.dist_eq, abs_lt]
        dsimp only [s₀, loI, hiI] at hτ ⊢
        rcases lt_or_ge τ (min 0 t) with hlt | hge
        · rw [min_eq_right (hlt.le.trans min_le_max), max_eq_left hlt.le]
          exact ⟨by linarith [hτ.1], by linarith⟩
        · rcases le_or_gt τ (max 0 t) with hle2 | hgt2
          · rw [min_eq_right hle2, max_eq_right hge]; exact ⟨by linarith, by linarith⟩
          · rw [min_eq_left hgt2.le, max_eq_right min_le_max]; exact ⟨by linarith, by linarith [hτ.2]⟩
      obtain ⟨s, hsS, hs₀_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hs₀_mem)
      have hη_le : η ≤ r_pt s / 2 := Finset.inf'_le (fun u => r_pt u / 2) hsS
      have hdist_s : dist τ s.1 < r_pt s := by
        have htr := dist_triangle τ s₀ s.1
        rw [Metric.mem_ball] at hs₀_ball
        linarith
      exact hr_sub s (Metric.mem_ball.mpr hdist_s)
    have hcurve1 : (X_N N₂).IsIntegralCurve (fun τ => Φ_N N₁ τ z) (Set.Ioo loI hiI) := by
      refine ⟨((hΦN_cont N₁).comp (continuous_id.prodMk continuous_const)).continuousOn, ?_⟩
      intro τ hτ e he hsrc
      have hV : Φ_N N₁ τ z ∈ W_N N₁ ∩ W_N N₂ := hIoo_sub hτ
      have hvec_eq : (X_N N₂).toFun (Φ_N N₁ τ z) = (X_N N₁).toFun (Φ_N N₁ τ z) := by
        rw [hXN_col N₂ _ hV.2, hXN_col N₁ _ hV.1]
      have hch_eq : chartVec e (X_N N₂).toFun (e (Φ_N N₁ τ z)) =
          chartVec e (X_N N₁).toFun (e (Φ_N N₁ τ z)) := by
        unfold chartVec; rw [e.left_inv hsrc, hvec_eq]
      rw [hch_eq]
      exact (hΦN_curve N₁ z).2 τ (Set.mem_univ τ) e he hsrc
    have hcurve2 : (X_N N₂).IsIntegralCurve (fun τ => Φ_N N₂ τ z) (Set.Ioo loI hiI) :=
      ⟨((hΦN_cont N₂).comp (continuous_id.prodMk continuous_const)).continuousOn,
       fun τ _ e he hsrc => (hΦN_curve N₂ z).2 τ (Set.mem_univ τ) e he hsrc⟩
    have h0I : (0 : ℝ) ∈ Set.Ioo loI hiI :=
      ⟨by dsimp only [loI]; linarith [min_le_left (0 : ℝ) t],
       by dsimp only [hiI]; linarith [le_max_left (0 : ℝ) t]⟩
    have htI : t ∈ Set.Ioo loI hiI :=
      ⟨by dsimp only [loI]; linarith [min_le_right (0 : ℝ) t],
       by dsimp only [hiI]; linarith [le_max_right (0 : ℝ) t]⟩
    exact SmoothVectorField.integralCurve_unique_of_Ioo (X_N N₂) h0I hcurve1 hcurve2
      (by rw [hΦN0 N₁, hΦN0 N₂]) t htI
  have hΦ_agree : ∀ (N₁ N₂ : ℕ) (z : X) (t : ℝ),
      r_sm z < slabCut (2 * N₁ + 2) → r_sm z < slabCut (2 * N₂ + 2) →
      a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b → Φ_N N₁ t z = Φ_N N₂ t z :=
    fun N₁ N₂ z t hz1 hz2 hza hzb hta htb =>
      (hΦ_agree_le (le_max_left N₁ N₂) z t hz1 hza hzb hta htb).trans
        (hΦ_agree_le (le_max_right N₁ N₂) z t hz2 hza hzb hta htb).symm
  -- Step 5: Global pasted flow `Φ t z := Φ_N (N_of z) t z`!
  let N_of : X → ℕ := fun z => (hslab_unbdd z).choose
  have hN_of_lt : ∀ z : X, r_sm z < slabCut (2 * N_of z + 2) := fun z => (hslab_unbdd z).choose_spec
  let Φ : ℝ → X → X := fun t z => Φ_N (N_of z) t z
  have hΦ_eq_N : ∀ (N : ℕ) (z : X) (t : ℝ), r_sm z < slabCut (2 * N + 2) →
      a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b → Φ t z = Φ_N N t z :=
    fun N z t hz hza hzb hta htb => hΦ_agree (N_of z) N z t (hN_of_lt z) hz hza hzb hta htb
  have hΦ_zero : ∀ z, a ≤ F z → F z ≤ b → Φ 0 z = z := fun z _ _ => hΦN0 (N_of z) z
  have hΦ_F : ∀ z t, a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b → F (Φ t z) = F z + t :=
    fun z t hza hzb hta htb =>
      (htrap_N (N_of z) z t (hN_of_lt z) hza hzb hta htb t Set.right_mem_uIcc).2.1
  have hΦ_trap : ∀ (N : ℕ) (z : X) (t : ℝ), r_sm z < slabCut (2 * N + 2) →
      a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b → r_sm (Φ t z) < slabCut (2 * N + 3) :=
    fun N z t hz hza hzb hta htb => by
      rw [hΦ_eq_N N z t hz hza hzb hta htb]
      exact (htrap_N N z t hz hza hzb hta htb t Set.right_mem_uIcc).1
  have hΦ_trap_3slab : ∀ (m : ℕ), 1 ≤ m → ∀ (z : X) (t : ℝ),
      slabCut m < r_sm z → r_sm z < slabCut (m + 1) →
      a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      slabCut (m - 1) < r_sm (Φ t z) ∧ r_sm (Φ t z) < slabCut (m + 2) := by
    intro m hm z t hzm1 hzm2 hza hzb hta htb
    let N : ℕ := m
    have hzN : r_sm z < slabCut (2 * N + 2) := lt_trans hzm2 (hslab_mono (by omega))
    rw [hΦ_eq_N N z t hzN hza hzb hta htb]
    exact htrap_3slab_N N m hm (by omega) z t hzm1 hzm2 hza hzb hta htb
  have hΦ_add : ∀ z s t, a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      a ≤ F z + (s + t) → F z + (s + t) ≤ b → Φ s (Φ t z) = Φ (s + t) z := by
    intro z s t hza hzb hta htb hsta hstb
    let N : ℕ := N_of z + 1
    have hzN : r_sm z < slabCut (2 * N + 2) := lt_trans (hN_of_lt z) (hslab_mono (by omega))
    have hftN : r_sm (Φ t z) < slabCut (2 * N + 2) :=
      lt_trans (hΦ_trap (N_of z) z t (hN_of_lt z) hza hzb hta htb) (hslab_mono (by omega))
    have hFft : F (Φ t z) = F z + t := hΦ_F z t hza hzb hta htb
    rw [hΦ_eq_N N (Φ t z) s hftN (by linarith) (by linarith) (by linarith) (by linarith),
      hΦ_eq_N N z t hzN hza hzb hta htb, hΦ_eq_N N z (s + t) hzN hza hzb hsta hstb, hΦN_add]
  have hΦ_inv : ∀ z t, a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b → Φ (-t) (Φ t z) = z :=
    fun z t hza hzb hta htb => by
      rw [hΦ_add z (-t) t hza hzb hta htb (by linarith) (by linarith), neg_add_cancel, hΦ_zero z hza hzb]
  -- Step 6: Strip homeomorphism `{x // F x ∈ Icc a b} ≃ₜ {x // F x = a} × unitInterval`!
  have hba : 0 < b - a := sub_pos.mpr hab
  let toFunS : {x : X // F x ∈ Set.Icc a b} → {x : X // F x = a} × unitInterval := fun w =>
    (⟨Φ (a - F w.1) w.1, by
        rw [hΦ_F w.1 (a - F w.1) w.2.1 w.2.2 (by linarith) (by linarith)]; ring⟩,
     ⟨(F w.1 - a) / (b - a),
        div_nonneg (sub_nonneg.mpr w.2.1) hba.le,
        (div_le_one hba).mpr (sub_le_sub_right w.2.2 a)⟩)
  let invFunS : {x : X // F x = a} × unitInterval → {x : X // F x ∈ Set.Icc a b} := fun p =>
    ⟨Φ ((p.2 : ℝ) * (b - a)) p.1.1, by
      have h1 : F (Φ ((p.2 : ℝ) * (b - a)) p.1.1) = a + (p.2 : ℝ) * (b - a) := by
        rw [hΦ_F p.1.1 _ (by rw [p.1.2]) (by rw [p.1.2]; exact hab.le)
          (by rw [p.1.2]; nlinarith [p.2.2.1, hba]) (by rw [p.1.2]; nlinarith [p.2.2.2, hba]), p.1.2]
      rw [Set.mem_Icc, h1]
      exact ⟨by nlinarith [p.2.2.1, hba], by nlinarith [p.2.2.2, hba]⟩⟩
  have htoFunS_cont : Continuous toFunS := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_induced_rng.mpr ?_
      rw [continuous_iff_continuousAt]
      intro w
      let N : ℕ := N_of w.1
      let O : Set {x : X // F x ∈ Set.Icc a b} := {w' | r_sm w'.1 < slabCut (2 * N + 2)}
      have hO_open : IsOpen O := isOpen_lt (hr_sm.continuous.comp continuous_subtype_val) continuous_const
      have hev : (fun w' : {x : X // F x ∈ Set.Icc a b} => (toFunS w').1.1) =ᶠ[𝓝 w]
          fun w' => Φ_N N (a - F w'.1) w'.1 := by
        filter_upwards [hO_open.mem_nhds (hN_of_lt w.1)] with w' hw'
        exact hΦ_eq_N N w'.1 (a - F w'.1) hw' w'.2.1 w'.2.2 (by linarith) (by linarith)
      change ContinuousAt (fun w' : {x : X // F x ∈ Set.Icc a b} => (toFunS w').1.1) w
      rw [continuousAt_congr hev]
      exact ((hΦN_cont N).comp
        ((continuous_const.sub (hF_sm.continuous.comp continuous_subtype_val)).prodMk
          continuous_subtype_val)).continuousAt
    · exact continuous_induced_rng.mpr
        (((hF_sm.continuous.comp continuous_subtype_val).sub continuous_const).div_const (b - a))
  have hinvFunS_cont : Continuous invFunS := by
    refine continuous_induced_rng.mpr ?_
    rw [continuous_iff_continuousAt]
    intro p
    let N : ℕ := N_of p.1.1
    let O : Set ({x : X // F x = a} × unitInterval) := {p' | r_sm p'.1.1 < slabCut (2 * N + 2)}
    have hO_open : IsOpen O :=
      isOpen_lt (hr_sm.continuous.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
    have hev : (fun p' : {x : X // F x = a} × unitInterval => (invFunS p').1) =ᶠ[𝓝 p]
        fun p' => Φ_N N ((p'.2 : ℝ) * (b - a)) p'.1.1 := by
      filter_upwards [hO_open.mem_nhds (hN_of_lt p.1.1)] with p' hp'
      exact hΦ_eq_N N p'.1.1 _ hp' (by rw [p'.1.2]) (by rw [p'.1.2]; exact hab.le)
        (by rw [p'.1.2]; nlinarith [p'.2.2.1, hba]) (by rw [p'.1.2]; nlinarith [p'.2.2.2, hba])
    change ContinuousAt (fun p' : {x : X // F x = a} × unitInterval => (invFunS p').1) p
    rw [continuousAt_congr hev]
    exact ((hΦN_cont N).comp
      (((continuous_subtype_val.comp continuous_snd).mul continuous_const).prodMk
        (continuous_subtype_val.comp continuous_fst))).continuousAt
  let stripHomeo : {x : X // F x ∈ Set.Icc a b} ≃ₜ {x : X // F x = a} × unitInterval :=
    { toFun := toFunS
      invFun := invFunS
      left_inv := fun w => by
        apply Subtype.ext
        have ht : ((toFunS w).2 : ℝ) * (b - a) = -(a - F w.1) := by
          change ((F w.1 - a) / (b - a)) * (b - a) = -(a - F w.1)
          rw [div_mul_cancel₀ _ hba.ne']; ring
        change Φ (((toFunS w).2 : ℝ) * (b - a)) (Φ (a - F w.1) w.1) = w.1
        rw [ht, hΦ_inv w.1 (a - F w.1) w.2.1 w.2.2 (by linarith) (by linarith)]
      right_inv := fun p => by
        have hF1 : F (invFunS p).1 = a + (p.2 : ℝ) * (b - a) := by
          change F (Φ ((p.2 : ℝ) * (b - a)) p.1.1) = _
          rw [hΦ_F p.1.1 _ (by rw [p.1.2]) (by rw [p.1.2]; exact hab.le)
            (by rw [p.1.2]; nlinarith [p.2.2.1, hba]) (by rw [p.1.2]; nlinarith [p.2.2.2, hba]), p.1.2]
        apply Prod.ext
        · apply Subtype.ext
          change Φ (a - F (invFunS p).1) (Φ ((p.2 : ℝ) * (b - a)) p.1.1) = p.1.1
          rw [hF1, show a - (a + (p.2 : ℝ) * (b - a)) = -((p.2 : ℝ) * (b - a)) by ring]
          exact hΦ_inv p.1.1 _ (by rw [p.1.2]) (by rw [p.1.2]; exact hab.le)
            (by rw [p.1.2]; nlinarith [p.2.2.1, hba]) (by rw [p.1.2]; nlinarith [p.2.2.2, hba])
        · apply Subtype.ext
          change (F (invFunS p).1 - a) / (b - a) = (p.2 : ℝ)
          rw [hF1, add_sub_cancel_left, mul_div_cancel_right₀ _ hba.ne']
      continuous_toFun := htoFunS_cont
      continuous_invFun := hinvFunS_cont }
  -- Step 7: Smooth 4-manifold level-to-level diffeomorphism `M_a ≃ M_b`!
  let levelTo : {x : X // F x = a} → {x : X // F x = b} := fun x =>
    ⟨Φ (b - a) x.1, by rw [hΦ_F x.1 (b - a) (by rw [x.2]) (by rw [x.2]; exact hab.le)
      (by rw [x.2]; linarith) (by rw [x.2]; linarith), x.2]; ring⟩
  let levelInv : {x : X // F x = b} → {x : X // F x = a} := fun y =>
    ⟨Φ (a - b) y.1, by rw [hΦ_F y.1 (a - b) (by rw [y.2]; exact hab.le) (by rw [y.2])
      (by rw [y.2]; linarith) (by rw [y.2]; linarith), y.2]; ring⟩
  have hlevelTo_sm :
      let _ := regularLevelChartedSpace hF_sm hreg_a
      let _ := regularLevelChartedSpace hF_sm hreg_b
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ levelTo := by
    intro _ _
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    have hval_a : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : {x : X // F x = a} → X) :=
      (regular_level_is_smooth_4manifold hF_sm hreg_a).2
    intro x₀
    refine contMDiffAt_regularLevel_subtype_mk hF_sm hreg_b ?_
    let N : ℕ := N_of x₀.1
    let O : Set {x : X // F x = a} := {x | r_sm x.1 < slabCut (2 * N + 2)}
    have hO_open : IsOpen O := isOpen_lt (hr_sm.continuous.comp continuous_subtype_val) continuous_const
    have hev : (fun x : {x : X // F x = a} => (levelTo x).1) =ᶠ[𝓝 x₀]
        fun x => Φ_N N (b - a) x.1 := by
      filter_upwards [hO_open.mem_nhds (hN_of_lt x₀.1)] with x hx
      exact hΦ_eq_N N x.1 (b - a) hx (by rw [x.2]) (by rw [x.2]; exact hab.le)
        (by rw [x.2]; linarith) (by rw [x.2]; linarith)
    have hloc : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (fun x : {x : X // F x = a} => Φ_N N (b - a) x.1) :=
      (hΦN_sm N).comp (contMDiff_const.prodMk hval_a)
    exact (hloc x₀).congr_of_eventuallyEq hev
  have hlevelInv_sm :
      let _ := regularLevelChartedSpace hF_sm hreg_a
      let _ := regularLevelChartedSpace hF_sm hreg_b
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ levelInv := by
    intro _ _
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    have hval_b : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : {x : X // F x = b} → X) :=
      (regular_level_is_smooth_4manifold hF_sm hreg_b).2
    intro y₀
    refine contMDiffAt_regularLevel_subtype_mk hF_sm hreg_a ?_
    let N : ℕ := N_of y₀.1
    let O : Set {x : X // F x = b} := {y | r_sm y.1 < slabCut (2 * N + 2)}
    have hO_open : IsOpen O := isOpen_lt (hr_sm.continuous.comp continuous_subtype_val) continuous_const
    have hev : (fun y : {x : X // F x = b} => (levelInv y).1) =ᶠ[𝓝 y₀]
        fun y => Φ_N N (a - b) y.1 := by
      filter_upwards [hO_open.mem_nhds (hN_of_lt y₀.1)] with y hy
      exact hΦ_eq_N N y.1 (a - b) hy (by rw [y.2]; exact hab.le) (by rw [y.2])
        (by rw [y.2]; linarith) (by rw [y.2]; linarith)
    have hloc : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (fun y : {x : X // F x = b} => Φ_N N (a - b) y.1) :=
      (hΦN_sm N).comp (contMDiff_const.prodMk hval_b)
    exact (hloc y₀).congr_of_eventuallyEq hev
  let levelHomeo : {x : X // F x = a} ≃ₜ {x : X // F x = b} :=
    { toFun := levelTo
      invFun := levelInv
      left_inv := fun x => Subtype.ext (by
        change Φ (a - b) (Φ (b - a) x.1) = x.1
        rw [show a - b = -(b - a) by ring]
        exact hΦ_inv x.1 (b - a) (by rw [x.2]) (by rw [x.2]; exact hab.le)
          (by rw [x.2]; linarith) (by rw [x.2]; linarith))
      right_inv := fun y => Subtype.ext (by
        change Φ (b - a) (Φ (a - b) y.1) = y.1
        rw [show b - a = -(a - b) by ring]
        exact hΦ_inv y.1 (a - b) (by rw [y.2]; exact hab.le) (by rw [y.2])
          (by rw [y.2]; linarith) (by rw [y.2]; linarith))
      continuous_toFun := by
        let _ := regularLevelChartedSpace hF_sm hreg_a
        let _ := regularLevelChartedSpace hF_sm hreg_b
        exact hlevelTo_sm.continuous
      continuous_invFun := by
        let _ := regularLevelChartedSpace hF_sm hreg_a
        let _ := regularLevelChartedSpace hF_sm hreg_b
        exact hlevelInv_sm.continuous }
  -- Step 8: `C^∞` interior diffeomorphism on `F⁻¹(Set.Ioo a b)`!
  have hsmooth_fwd :
      let _ := regularLevelChartedSpace hF_sm hreg_a
      ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞
        (fun p : {x : X // F x = a} × ℝ => Φ (p.2 * (b - a)) p.1.1)
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
    intro _
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    have hval_a : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : {x : X // F x = a} → X) :=
      (regular_level_is_smooth_4manifold hF_sm hreg_a).2
    intro p₀ hp₀
    let N : ℕ := N_of p₀.1.1
    let O' : Set ({x : X // F x = a} × ℝ) := {p | r_sm p.1.1 < slabCut (2 * N + 2) ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1}
    have hO'_open : IsOpen O' :=
      (isOpen_lt (hr_sm.continuous.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).inter
        (isOpen_Ioo.preimage continuous_snd)
    have hp₀O' : p₀ ∈ O' := ⟨hN_of_lt p₀.1.1, hp₀.2⟩
    have hev : (fun p : {x : X // F x = a} × ℝ => Φ (p.2 * (b - a)) p.1.1) =ᶠ[𝓝 p₀]
        fun p => Φ_N N (p.2 * (b - a)) p.1.1 := by
      filter_upwards [hO'_open.mem_nhds hp₀O'] with p hp
      exact hΦ_eq_N N p.1.1 _ hp.1 (by rw [p.1.2]) (by rw [p.1.2]; exact hab.le)
        (by rw [p.1.2]; nlinarith [hp.2.1, hba]) (by rw [p.1.2]; nlinarith [hp.2.2, hba])
    have hloc : ContMDiff (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞
        (fun p : {x : X // F x = a} × ℝ => Φ_N N (p.2 * (b - a)) p.1.1) :=
      (hΦN_sm N).comp ((contMDiff_snd.mul contMDiff_const).prodMk (hval_a.comp contMDiff_fst))
    exact ((hloc p₀).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hsmooth_bwd :
      let _ := regularLevelChartedSpace hF_sm hreg_a
      ∀ w₀ : X, a < F w₀ → F w₀ < b →
        ∃ bwd : X → {x : X // F x = a} × ℝ,
          (∀ w : X, a < F w → F w < b →
            (bwd w).1.1 = Φ (a - F w) w ∧ (bwd w).2 = (F w - a) / (b - a)) ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) ∞ bwd {w : X | a < F w ∧ F w < b} := by
    intro _ w₀ ha₀ hb₀
    let x_base : {x : X // F x = a} :=
      ⟨Φ (a - F w₀) w₀, by rw [hΦ_F w₀ (a - F w₀) ha₀.le hb₀.le (by linarith) (by linarith)]; ring⟩
    let bwd1 : X → {x : X // F x = a} := fun w =>
      if hw : a ≤ F w ∧ F w ≤ b then
        ⟨Φ (a - F w) w, by rw [hΦ_F w (a - F w) hw.1 hw.2 (by linarith) (by linarith)]; ring⟩
      else x_base
    let bwd : X → {x : X // F x = a} × ℝ := fun w => (bwd1 w, (F w - a) / (b - a))
    have hbwd_eq : ∀ w : X, a < F w → F w < b →
        (bwd w).1.1 = Φ (a - F w) w ∧ (bwd w).2 = (F w - a) / (b - a) := fun w haw hwb => by
      have hw : a ≤ F w ∧ F w ≤ b := ⟨haw.le, hwb.le⟩
      exact ⟨by simp [bwd, bwd1, hw], rfl⟩
    refine ⟨bwd, hbwd_eq, ?_⟩
    intro w hw
    have hopen_int : IsOpen {z : X | a < F z ∧ F z < b} :=
      (isOpen_lt continuous_const hF_sm.continuous).inter (isOpen_lt hF_sm.continuous continuous_const)
    let N : ℕ := N_of w
    let O : Set X := {z : X | r_sm z < slabCut (2 * N + 2)} ∩ {z : X | a < F z ∧ F z < b}
    have hO_open : IsOpen O := (isOpen_lt hr_sm.continuous continuous_const).inter hopen_int
    have hwO : w ∈ O := ⟨hN_of_lt w, hw⟩
    have h1_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ bwd1 w := by
      refine contMDiffAt_regularLevel_subtype_mk hF_sm hreg_a ?_
      have hev : (fun z : X => (bwd1 z).1) =ᶠ[𝓝 w] fun z => Φ_N N (a - F z) z := by
        filter_upwards [hO_open.mem_nhds hwO] with z hz
        have hzb : a ≤ F z ∧ F z ≤ b := ⟨hz.2.1.le, hz.2.2.le⟩
        simp only [bwd1, hzb]
        exact hΦ_eq_N N z (a - F z) hz.1 hzb.1 hzb.2 (by linarith) (by linarith)
      have hloc : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (fun z : X => Φ_N N (a - F z) z) :=
        (hΦN_sm N).comp ((contMDiff_const.sub hF_sm).prodMk contMDiff_id)
      exact (hloc w).congr_of_eventuallyEq hev
    have h2_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z : X => (F z - a) / (b - a)) w :=
      ((hF_sm.sub contMDiff_const).div_const (b - a)) w
    exact (h1_at.prodMk h2_at).contMDiffWithinAt
  exact ⟨{
    Φ := Φ
    Φ_zero := hΦ_zero
    Φ_F := hΦ_F
    Φ_add := hΦ_add
    Φ_inv := hΦ_inv
    Φ_trap := hΦ_trap
    Φ_trap_3slab := hΦ_trap_3slab
    Φ_N := Φ_N
    Φ_N_sm := hΦN_sm
    Φ_eq_N := hΦ_eq_N
    stripHomeo := stripHomeo
    stripHomeo_bot := fun x _ => by
      apply Prod.ext
      · apply Subtype.ext
        change Φ (a - F x.1) x.1 = x.1
        rw [x.2, sub_self, hΦ_zero x.1 (by rw [x.2]) (by rw [x.2]; exact hab.le)]
      · apply Subtype.ext
        change (F x.1 - a) / (b - a) = 0
        rw [x.2, sub_self, zero_div]
    stripHomeo_top_iff := fun w => by
      rw [Subtype.ext_iff]
      change (F w.1 - a) / (b - a) = 1 ↔ F w.1 = b
      rw [div_eq_one_iff_eq hba.ne']
      constructor <;> intro h <;> linarith
    stripHomeo_snd := fun _ => rfl
    stripHomeo_symm_val := fun _ _ => rfl
    stripHomeo_symm_F := fun x t => by
      change F (Φ ((t : ℝ) * (b - a)) x.1) = a + (t : ℝ) * (b - a)
      rw [hΦ_F x.1 _ (by rw [x.2]) (by rw [x.2]; exact hab.le)
        (by rw [x.2]; nlinarith [t.2.1, hba]) (by rw [x.2]; nlinarith [t.2.2, hba]), x.2]
    levelHomeo := levelHomeo
    levelHomeo_val := fun _ => rfl
    levelHomeo_symm_val := fun _ => rfl
    levelHomeo_contMDiff := hlevelTo_sm
    levelHomeo_symm_contMDiff := hlevelInv_sm
    smooth_int_fwd := hsmooth_fwd
    smooth_int_bwd := hsmooth_bwd }⟩

/-- **Wall-Trapped Regular Cobordism Product Theorem (`product_of_wallTrapped_regular_strip_5d`)**:
Unconditional existence of an explicit product homeomorphism
`e : {x : X // F x ∈ Set.Icc a b} ≃ₜ {x : X // F x = a} × unitInterval`
with `e ⟨x, _⟩ = (⟨x, _⟩, 0)` on `{F = a}`, `(e w).2 = 1 ↔ F w.1 = b`, exact level height
`F (e.symm (x, t)).1 = a + t * (b - a)`, smooth `C^∞` interior diffeomorphism, AND smooth `C^∞`
level-to-level diffeomorphism `M_a ≃ M_b`! -/
theorem product_of_wallTrapped_regular_strip_5d
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {X_vf : SmoothVectorField 5 X}
    (hX_walls : HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_vf)
    {a b : ℝ} (hab : a < b)
    (hK_cpt : ∀ k : ℕ, IsCompact {x : X | r_sm x ≤ slabCut k ∧ a ≤ F x ∧ F x ≤ b})
    (hX_pos : ∀ x : X, a ≤ F x → F x ≤ b → 0 < X_vf.lieDeriv F x) :
    let hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x := fun x hx =>
      not_isCriticalPt_of_lieDeriv_pos (hX_pos x (le_of_eq hx.symm) (hx.symm ▸ hab.le))
    let hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x := fun x hx =>
      not_isCriticalPt_of_lieDeriv_pos (hX_pos x (hx.symm ▸ hab.le) (le_of_eq hx))
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := regularLevelChartedSpace hF_sm hreg_b
    ∃ (e : {x : X // F x ∈ Set.Icc a b} ≃ₜ {x : X // F x = a} × unitInterval)
      (eLvl : {x : X // F x = a} ≃ₜ {x : X // F x = b}),
      (∀ (x : {x : X // F x = a}) (hmem : F x.1 ∈ Set.Icc a b), e ⟨x.1, hmem⟩ = (x, 0)) ∧
      (∀ w : {x : X // F x ∈ Set.Icc a b}, (e w).2 = 1 ↔ F w.1 = b) ∧
      (∀ (x : {x : X // F x = a}) (t : unitInterval), F (e.symm (x, t)).1 = a + (t : ℝ) * (b - a)) ∧
      (∀ x : {x : X // F x = a}, (eLvl x).1 = (e.symm (x, 1)).1) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ eLvl ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ eLvl.symm := by
  intro _ _ _ _
  obtain ⟨D⟩ := wallTrappedRegularStripData_5d hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos
    hX_walls hab hK_cpt hX_pos
  refine ⟨D.stripHomeo, D.levelHomeo, D.stripHomeo_bot, D.stripHomeo_top_iff, D.stripHomeo_symm_F,
    fun x => ?_, D.levelHomeo_contMDiff, D.levelHomeo_symm_contMDiff⟩
  rw [D.levelHomeo_val x, D.stripHomeo_symm_val x 1]
  change D.Φ (b - a) x.1 = D.Φ ((1 : ℝ) * (b - a)) x.1
  rw [one_mul]

end WallTrappedRegularStrip5D

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.wallTrappedRegularStripData_5d
#print axioms Poincare4DModern.Outer.product_of_wallTrapped_regular_strip_5d
