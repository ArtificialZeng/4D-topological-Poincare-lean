import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05E1_TwoWallCornerClear4D

/-!
# Frontier #3 `Sub2.4` Step C — Module 06A2B: Two-Wall Strip Clearing (`v0AllCapBdy`-Free)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_05E2_TwoWallStripClear4D`)

Implements Steps 4–5 of the unconditional `b_A ∪ b_B`-free (`v0AllCapBdy Qv`-free) Stage-1
`.parallelTorus` wall-clearing algorithm on top of `S24C_06A2A`:

1. **Step 4 (`θ`-wall strip push, `f₃ → f₄`)**: gated `r2bVWallPush` + `pushAlpha` on
   `K_θ = {α_θ ≤ α_s ∧ α_s ≤ α_φ} × closedBall 0 (1 + ε)` (100% disjoint from `b_A` since `α_s ≤ α_φ`!),
   clearing ALL of `{α_θ < α_s} × S¹ × closedBall 0 (1 + ε / 4)`.
2. **Step 5 (`φ`-wall strip push, `f₄ → f₅`)**: mirrored gated `s24cReflX ∘ r2bVWallPush ∘ s24cReflX` +
   `pushAlpha` on `K_φ = {α₁ ≤ α_θ ∧ α_φ ≤ α_s} × closedBall 0 (1 + ε / 4)` (100% disjoint from `b_B`
   since `α₁ ≤ α_θ`!), preserving Step 4's clearance of `{α_θ < α_s}` and clearing ALL of
   `S¹ × {α_φ < α_s} × closedBall 0 (1 + ε / 16)`.
3. **`sub24_tw_parTorus_clear_bothWalls_capBdy_free`**: complete unconditional two-wall clearing theorem
   avoiding `K_avoid ∪ v0AllCapBdy Qv`, staying in the `(c, L)`-shell, matching `Φ_col` on
   `parabLensBdry2D`, and clearing `{α_θ < α_s ∨ α_φ < α_s} × closedBall 0 (1 + ε_w)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section StripHelpers

private def sub24TwGatedPushAlpha (α₀ α_s ε_s g_lo g_hi r g α : ℝ) : ℝ :=
  let cg := Real.smoothTransition ((g - g_lo) / (g_hi - g_lo))
  let cv := Real.smoothTransition ((1 + (5 / 8 : ℝ) * ε_s - r) / (ε_s / 8))
  let ca := Real.smoothTransition (|α| / α₀)
  if 0 ≤ α then α + cg * cv * ca * max 0 (α_s - α) else α - cg * cv * ca * max 0 (α_s + α)

private lemma continuous_sub24TwGatedPushAlpha {α₀ α_s ε_s g_lo g_hi : ℝ} :
    Continuous (fun p : ℝ × ℝ × ℝ => sub24TwGatedPushAlpha α₀ α_s ε_s g_lo g_hi p.1 p.2.1 p.2.2) := by
  have hr_c : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
  have hg_c : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have ha_c : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have hcg : Continuous (fun p : ℝ × ℝ × ℝ => Real.smoothTransition ((p.2.1 - g_lo) / (g_hi - g_lo))) :=
    Real.smoothTransition.continuous.comp ((hg_c.sub continuous_const).div_const _)
  have hcv : Continuous (fun p : ℝ × ℝ × ℝ => Real.smoothTransition ((1 + (5 / 8 : ℝ) * ε_s - p.1) / (ε_s / 8))) :=
    Real.smoothTransition.continuous.comp ((continuous_const.sub hr_c).div_const _)
  have hca : Continuous (fun p : ℝ × ℝ × ℝ => Real.smoothTransition (|p.2.2| / α₀)) :=
    Real.smoothTransition.continuous.comp (ha_c.abs.div_const _)
  let A₁ : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.2.2}
  let A₂ : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ≤ 0}
  have hcov : A₁ ∪ A₂ = Set.univ := by ext p; simp [A₁, A₂, le_total]
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const ha_c) (isClosed_le ha_c continuous_const)
  · exact (ha_c.add (((hcg.mul hcv).mul hca).mul (continuous_const.max (continuous_const.sub ha_c)))).continuousOn.congr
      fun p hp => by dsimp only [sub24TwGatedPushAlpha]; exact ite_eq_left (show 0 ≤ p.2.2 from hp)
  · exact (ha_c.sub (((hcg.mul hcv).mul hca).mul (continuous_const.max (continuous_const.add ha_c)))).continuousOn.congr
      fun p hp => by
        dsimp only [sub24TwGatedPushAlpha]
        by_cases h0 : 0 ≤ p.2.2
        · rw [ite_eq_left h0]; have hp0 : p.2.2 = 0 := le_antisymm hp h0
          simp [hp0, Real.smoothTransition.zero_of_nonpos le_rfl]
        · exact ite_eq_right h0

private lemma sub24TwGatedPushAlpha_props {α₀ α_s ε_s g_lo g_hi r g α : ℝ}
    (hα₀0 : 0 < α₀) (hε0 : 0 < ε_s) (hg_lt : g_lo < g_hi) (hα_le : |α| ≤ α_s) :
    let α' := sub24TwGatedPushAlpha α₀ α_s ε_s g_lo g_hi r g α
    |α| ≤ |α'| ∧ |α'| ≤ α_s ∧
    ((|α| = α_s ∨ g ≤ g_lo ∨ 1 + (5 / 8 : ℝ) * ε_s ≤ r) → α' = α) ∧
    (g_hi ≤ g → r ≤ 1 + ε_s / 2 → α₀ ≤ |α| → |α'| = α_s) := by
  set cg := Real.smoothTransition ((g - g_lo) / (g_hi - g_lo))
  set cv := Real.smoothTransition ((1 + (5 / 8 : ℝ) * ε_s - r) / (ε_s / 8))
  set ca := Real.smoothTransition (|α| / α₀)
  have hcg0 : 0 ≤ cg := Real.smoothTransition.nonneg _
  have hcg1 : cg ≤ 1 := Real.smoothTransition.le_one _
  have hcv0 : 0 ≤ cv := Real.smoothTransition.nonneg _
  have hcv1 : cv ≤ 1 := Real.smoothTransition.le_one _
  have hca0 : 0 ≤ ca := Real.smoothTransition.nonneg _
  have hca1 : ca ≤ 1 := Real.smoothTransition.le_one _
  have hc01 : 0 ≤ cg * cv * ca ∧ cg * cv * ca ≤ 1 := by
    have h12 : 0 ≤ cg * cv ∧ cg * cv ≤ 1 := ⟨mul_nonneg hcg0 hcv0, by nlinarith⟩
    exact ⟨mul_nonneg h12.1 hca0, by nlinarith⟩
  have hα_b := abs_le.mp hα_le
  by_cases hnn : 0 ≤ α
  · have hdef : sub24TwGatedPushAlpha α₀ α_s ε_s g_lo g_hi r g α = α + cg * cv * ca * (α_s - α) := by
      dsimp only [sub24TwGatedPushAlpha]; rw [ite_eq_left hnn, max_eq_right (by linarith)]
    dsimp only; rw [hdef, abs_of_nonneg hnn, abs_of_nonneg (by nlinarith)]
    refine ⟨by nlinarith, by nlinarith, fun hor => ?_, fun hgh hr ha => ?_⟩
    · rcases hor with heq | hgl | hr
      · rw [heq]; ring
      · have h0 : cg = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [h0, zero_mul, zero_mul, zero_mul, add_zero]
      · have h0 : cv = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [h0, mul_zero, zero_mul, zero_mul, add_zero]
    · have h1 : cg = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
      have h2 : cv = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
      have h3 : ca = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hα₀0, abs_of_nonneg hnn]; linarith)
      rw [h1, h2, h3]; ring
  · push Not at hnn
    have hdef : sub24TwGatedPushAlpha α₀ α_s ε_s g_lo g_hi r g α = α - cg * cv * ca * (α_s + α) := by
      dsimp only [sub24TwGatedPushAlpha]; rw [ite_eq_right (not_le.mpr hnn), max_eq_right (by linarith)]
    dsimp only; rw [hdef, abs_of_neg hnn, abs_of_neg (by nlinarith)]
    refine ⟨by nlinarith, by nlinarith, fun hor => ?_, fun hgh hr ha => ?_⟩
    · rcases hor with heq | hgl | hr
      · rw [show α_s + α = 0 by linarith, mul_zero, sub_zero]
      · have h0 : cg = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [h0, zero_mul, zero_mul, zero_mul, sub_zero]
      · have h0 : cv = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [h0, mul_zero, zero_mul, zero_mul, sub_zero]
    · have h1 : cg = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
      have h2 : cv = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
      have h3 : ca = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hα₀0, abs_of_neg hnn]; linarith)
      rw [h1, h2, h3]; ring

private lemma sub24_tw_mono_pinch_sq {ρ α₂ a a' s' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hα₂_val : swarmNarrowPinchAngle ρ α₂ ≤ 1 / 4) (hle : |a| ≤ |a'|) (ha'2 : |a'| ≤ α₂)
    (hs' : |s'| ≤ 1 / 8) (hEq : rotAngle2D (swarmNarrowPinchAngle ρ a') torusAntiE0 = rotAngle2D s' torusAntiE0) :
    (swarmNarrowPinchAngle ρ a) ^ 2 ≤ s' ^ 2 := by
  have hpi := Real.pi_gt_three
  have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
  have hsn_b : |swarmNarrowPinchAngle ρ a'| ≤ 1 / 4 := by
    rw [abs_le]; constructor
    · have := hsm (show (-α₂) ≤ a' by linarith [(abs_le.mp ha'2).1])
      rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
    · exact (hsm (abs_le.mp ha'2).2).trans hα₂_val
  have ha : ∀ x : ℝ, rotAngle2D x torusAntiE0 = rotAngle2D (Real.pi + x) torusBaseE0 := fun x => by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
  have hEq' : rotAngle2D (Real.pi + swarmNarrowPinchAngle ρ a') torusBaseE0 =
      rotAngle2D (Real.pi + s') torusBaseE0 := by rw [← ha, ← ha]; exact hEq
  have hs'_eq : swarmNarrowPinchAngle ρ a' = s' := by
    have := r2b_rotAngle2D_base_eq_of_abs_sub_lt (by rw [abs_lt]; constructor <;>
      linarith [(abs_le.mp hsn_b).1, (abs_le.mp hsn_b).2, (abs_le.mp hs').1, (abs_le.mp hs').2]) hEq'
    linarith
  have hab : ∀ x : ℝ, |swarmNarrowPinchAngle ρ x| = swarmNarrowPinchAngle ρ |x| := fun x => by
    have h0 : swarmNarrowPinchAngle ρ 0 = 0 := by rw [swarmNarrowPinchAngle_eq_mul (by norm_num)]; ring
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [hsm h])]
    · rw [abs_of_nonpos h, r2b_swarmNarrowPinchAngle_neg, abs_of_nonpos (by linarith [hsm h])]
  have h1 : |swarmNarrowPinchAngle ρ a| ≤ |swarmNarrowPinchAngle ρ a'| := by rw [hab, hab]; exact hsm hle
  rw [← hs'_eq, ← sq_abs, ← sq_abs (swarmNarrowPinchAngle ρ a')]
  nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ a)]

end StripHelpers

/-! ## Section 2: Complete Two-Wall Clearing (`sub24_tw_parTorus_clear_bothWalls_capBdy_free`) -/

section TwoWallClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 3600000 in
/-- **Unconditional Two-Wall (`b_A ∪ b_B`-Free) Parallel-Torus Clearing (`sub24_tw_parTorus_clear_bothWalls_capBdy_free`)**:
Clears BOTH `{α_θ < α_s} × S¹ × closedBall 0 (1 + ε_w)` AND `S¹ × {α_φ < α_s} × closedBall 0 (1 + ε_w)`
while strictly avoiding `K_avoid ∪ v0AllCapBdy Qv`, staying in `{dist (r p₀) (r y) < c * η_r2W (r p₀)}`,
and matching `Φ_col` on `parabLensBdry2D`! -/
theorem sub24_tw_parTorus_clear_bothWalls_capBdy_free
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α_par ρ : ℝ)
    (hα : |α_par| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB)
    (hkind_eq : S1.kind k j = .parallelTorus m sgn α_par ρ hα hρ0 hρ hA hB)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M} {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_avoid ∪ v0AllCapBdy Qv))
    (hΦ_disj_tor : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀))
    (hBand_avoid : ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_avoid ∧
      dist (r p₀) (r ((S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1))) < c * η_r2W (r p₀)) :
    ∃ (α₁ α_s ε_w : ℝ),
      0 < α₁ ∧ α₁ < α_s ∧ α_s < 1 / 4 ∧ 0 < ε_w ∧ ε_w ≤ 1 / 32 ∧
      (∀ θ φ : BoundaryS1, α₁ ≤ r2bThetaAbsAlphaClamped θ.1 → α₁ ≤ r2bThetaAbsAlphaClamped φ.1 →
        (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_w →
          torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
          (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ v0AllCapBdy Qv) ∧
      ∃ f' : Euc 2 → M,
        ContinuousOn f' parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f' '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) ∧
        (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
          (r2bThetaAbsAlphaClamped θ.1 < α_s ∨ r2bThetaAbsAlphaClamped φ.1 < α_s) →
          ‖v‖ ≤ 1 + ε_w → f' p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have hk_kind := hKind k j; rw [hkind_eq] at hk_kind
  obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
  have hρ1 : ρ ≤ 1 := by linarith
  obtain ⟨α₀, α₀', α₁, α_s, α₂, ε, hα₀0, hα₀lt, hα₀'lt, hα₁lt, hαslt, hα₂lt,
    hval0, hval0', hval1, hvals, hval2, hε0, hε32,
    ⟨hKband_UG, hKband_inj, hKband_shell, hKband_disj⟩,
    hCollar_nobdy, hExt_eq, f₃, hf3_cont, hf3_bdry, hf3_avoid, hf3_shell, hf3_corner⟩ :=
    sub24_tw_parTorus_clear_corner_capBdy_free Qv hLift hCorner_pw S1 hKind hExt k j
      m sgn α_par ρ hα hρ0 hρ hA hB hkind_eq
      hc hL hcL hη_lip hK_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_disj_tor hΦ_shell
      hf_cont hf_bdry hf_avoid hf_shell hBand_avoid
  let G := (S1.t k).torusMap j
  let UG := (S1.t k).torusOpenDom j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hCl1 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst
  have hCl2 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.2.1) :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_snd
  have hth_c : ContinuousOn r2bTorusUnpackTheta r2bTorusUnpackDom :=
    (euc4FstCLM.continuous.norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.mpr hz.1).smul euc4FstCLM.continuous.continuousOn
  have hph_c : ContinuousOn r2bTorusUnpackPhi r2bTorusUnpackDom :=
    (euc4SndCLM.continuous.norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.mpr hz.2).smul euc4SndCLM.continuous.continuousOn
  have hv_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
  have hth_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackTheta]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
  have hph_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackPhi z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackPhi]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.2)]
  have hraw_c : Continuous r2bThetaRawAlpha :=
    Real.continuous_arcsin.comp (((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp
      swarmPuncDiskDiffeo2D.contDiff_toFun.continuous)).neg)
  have hrot_c : Continuous (fun a : ℝ => rotAngle2D a torusAntiE0) := by
    have hEq : (fun a : ℝ => rotAngle2D a torusAntiE0) = fun a => WithLp.toLp 2 ![-Real.cos a, -Real.sin a] := by
      funext a; ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0]
    rw [hEq]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · dsimp; exact Real.continuous_cos.neg
      · dsimp; exact Real.continuous_sin.neg)
  have hsymm_norm : ∀ u : Euc 2, ‖u‖ = 1 → ‖swarmPuncDiskDiffeo2D.toEquiv.symm u‖ = 1 := fun u hu => by
    have := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm u)
    rw [Equiv.apply_symm_apply] at this; linarith
  have hQ_gt : ∀ θ φ : BoundaryS1,
      (r2bThetaAbsAlphaClamped θ.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α₂) →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := fun θ φ hor => by
    rcases hor with hθ | hφ
    · have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) hθ
      nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
    · have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) hφ
      nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
  have hβ_lt : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      |α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)| < 1 / 100 := fun v hv => by
    have hv1 : |(swarmParFlipV1 sgn v) 1| ≤ 5 / 4 := by
      rw [swarmParFlipV1_apply1]
      have h1 : |v 1| ≤ 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv).trans (by linarith)
      split_ifs <;> simpa
    have hsa : |stripAngle ((swarmParFlipV1 sgn v) 1)| ≤ 2 := by
      have h1 := abs_stripAngle_le ((swarmParFlipV1 sgn v) 1)
      have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [abs_nonneg ((swarmParFlipV1 sgn v) 1)]
    calc |α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)|
        ≤ |α_par| + |ρ * stripAngle ((swarmParFlipV1 sgn v) 1)| := abs_add_le _ _
      _ = α_par + ρ * |stripAngle ((swarmParFlipV1 sgn v) 1)| := by rw [abs_of_pos hα0, abs_mul, abs_of_pos hρ0]
      _ < 1 / 100 := by nlinarith
  have hNot_bA_of_ge : ∀ θ φ : BoundaryS1, ∀ v : Euc 2, α₁ ≤ r2bThetaAbsAlphaClamped φ.1 →
      r2bThetaAbsAlphaClamped θ.1 ≤ α₂ → ‖v‖ ≤ 1 + 2 * ε →
      G (torusThickMap θ.1 φ.1 v) ∉ s24cKbA Qv := fun θ φ v hφ hθ hv hA_hit => by
    dsimp only [G] at hA_hit; rw [(hExt_eq θ φ v (hQ_gt θ φ (Or.inl hθ)) hv).2] at hA_hit
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
    obtain ⟨s, hsb, hφs, _⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
      θ φ (hv54 0) (hv54 1)).mp hA_hit
    have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq
      (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
    exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hφ hs hφs
  have hNot_bB_of_ge : ∀ θ φ : BoundaryS1, ∀ v : Euc 2, α₁ ≤ r2bThetaAbsAlphaClamped θ.1 →
      r2bThetaAbsAlphaClamped φ.1 ≤ α₂ → ‖v‖ ≤ 1 + 2 * ε →
      G (torusThickMap θ.1 φ.1 v) ∉ v6StepDKbB Qv := fun θ φ v hθ hφ hv hB_hit => by
    dsimp only [G] at hB_hit; rw [(hExt_eq θ φ v (hQ_gt θ φ (Or.inr hφ)) hv).2] at hB_hit
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
    obtain ⟨s, hsb, hθs, _⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
      θ φ (hv54 0) (hv54 1)).mp hB_hit
    have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq
      (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
    exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hθ hs hθs
  let K_band : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 |
      r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hBdry_miss_band : ∀ p ∈ parabLensBdry2D,
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ G '' K_band := fun p hp hmem =>
    Set.disjoint_left.mp hKband_disj hmem
      (Or.inr ⟨_, Metric.thickening_subset_cthickening (ρ_c / 2) parabLensBdry4D
        (Metric.self_subset_thickening (half_pos hρc0) _ ⟨by simp, by simp, hp.1, hp.2⟩), rfl⟩)
  -- =========================================================================
  -- Step 4: `θ`-wall strip push (`K_θ := {α_θ ≤ α_s, α_s ≤ α_φ} × closedBall 0 (1 + ε)`), `f₃ → f₄`!
  -- =========================================================================
  have hStep4 : ∃ f₄ : Euc 2 → M,
      ContinuousOn f₄ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₄ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₄ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f₄ p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + ε / 4 →
        f₄ p ≠ G (torusThickMap θ.1 φ.1 v)) := by
    let ε₁ : ℝ := ε / 2
    have hε10 : 0 < ε₁ := half_pos hε0
    let S_θ : Set (BoundaryS1 × BoundaryS1) :=
      {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∧ α_s ≤ r2bThetaAbsAlphaClamped q.2.1}
    have hSθ_cpt : IsCompact S_θ :=
      ((isClosed_le hCl1 continuous_const).inter (isClosed_le continuous_const hCl2)).isCompact
    let K_θ : Set Euc4 := mkT '' (S_θ ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₁))
    have hKθ_cpt : IsCompact K_θ := (hSθ_cpt.prod (isCompact_closedBall _ _)).image hmkT_c
    have hKθ_sub_band : K_θ ⊆ K_band := by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, _⟩, hv⟩, rfl⟩
      exact ⟨((θ, φ), v), ⟨Or.inl (by linarith), mem_closedBall_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hv).trans (by dsimp only [ε₁]; linarith))⟩, rfl⟩
    have hKθ_dom : K_θ ⊆ r2bTorusUnpackDom := by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
      have hv_le : ‖v‖ ≤ 2 := (mem_closedBall_zero_iff.mp hv).trans (by dsimp only [ε₁]; linarith)
      exact (r2bTorusUnpack_torusThickMap
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])).1
    have hunpack_θ : ∀ z ∈ r2bTorusUnpackDom,
        r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ≤ α_s →
        α_s ≤ r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) →
        ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε₁ → z ∈ K_θ := fun z hz hθ hφ hv =>
      ⟨((⟨_, hth_sph z hz⟩, ⟨_, hph_sph z hz⟩), r2bTorusUnpackV z), ⟨⟨hθ, hφ⟩, mem_closedBall_zero_iff.mpr hv⟩,
        r2bTorusUnpack_reconstruct hz⟩
    have hOpen_θ : ∀ (a rad : ℝ),
        IsOpen {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < a ∧
          α_s < r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ∧ ‖r2bTorusUnpackV z‖ < rad} := fun a rad => by
      have h1 := (continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph).isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Iio (a := a))
      have h2 := (continuousOn_r2bThetaAbsAlphaClamped.comp hph_c hph_sph).isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Ioi (a := α_s))
      have h3 := hv_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Iio (a := rad))
      have heq : (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) ⁻¹' Set.Iio a) ∩
          ((r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) ⁻¹' Set.Ioi α_s) ∩
          (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad)) =
          {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < a ∧
            α_s < r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ∧ ‖r2bTorusUnpackV z‖ < rad} := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, Function.comp_apply, Set.mem_ofPred_eq]
        tauto
      rw [← heq]; exact h1.inter (h2.inter h3)
    -- Compactness gap `δ_v > 0` for `|v 0 - r2bVWall (v 1)|` on `{α_θ ≤ α₀', α_s ≤ α_φ} × closedBall 0 (1 + 2ε₁)`:
    let B_θ : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
      ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₀' ∧ α_s ≤ r2bThetaAbsAlphaClamped q.2.1}) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε₁)
    have hBθ_cpt : IsCompact B_θ :=
      (((isClosed_le hCl1 continuous_const).inter (isClosed_le continuous_const hCl2)).isCompact).prod (isCompact_closedBall _ _)
    have hGm_θ : ContinuousOn (G ∘ mkT) B_θ :=
      (((S1.t k).htor_cd j).continuousOn.mono (hKθ_sub_band.trans hKband_UG)).comp hmkT_c.continuousOn
        fun q hq => ⟨q, ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩, rfl⟩
    let P_θ : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := B_θ ∩ (G ∘ mkT) ⁻¹' (f₃ '' parabLens2D)
    have hPθ_cpt : IsCompact P_θ :=
      hBθ_cpt.of_isClosed_subset
        (hGm_θ.preimage_isClosed_of_isClosed hBθ_cpt.isClosed (isCompact_parabLens2D.image_of_continuousOn hf3_cont).isClosed)
        Set.inter_subset_left
    have hex_δv : ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ q ∈ P_θ, δ_v ≤ |q.2 0 - r2bVWall (q.2 1)| := by
      by_cases hne : P_θ.Nonempty
      · have hgc : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 => |q.2 0 - r2bVWall (q.2 1)|) :=
          (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)).sub
            (continuous_r2bVWall.comp ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)))).abs
        obtain ⟨q₀, hq₀P, hq₀_min⟩ := hPθ_cpt.exists_isMinOn hne hgc.continuousOn
        have hpos : 0 < |q₀.2 0 - r2bVWall (q₀.2 1)| := by
          rw [abs_pos, sub_ne_zero]; intro heq
          refine Set.disjoint_left.mp hf3_avoid hq₀P.2 (Or.inr ?_)
          rw [s24c_v0AllCapBdy_eq_union]; right
          change G (torusThickMap q₀.1.1.1 q₀.1.2.1 q₀.2) ∈ v6StepDKbB Qv
          have hvle : ‖q₀.2‖ ≤ 1 + 2 * ε := (mem_closedBall_zero_iff.mp hq₀P.1.2).trans (by dsimp only [ε₁]; linarith)
          dsimp only [G]; rw [(hExt_eq q₀.1.1 q₀.1.2 q₀.2 (hQ_gt _ _ (Or.inl (by linarith [hq₀P.1.1.1]))) hvle).2]
          have hv54 : ∀ i : Fin 2, |q₀.2 i| < 5 / 4 := fun i =>
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₀.2 i).trans hvle).trans_lt (by linarith)
          rw [s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 q₀.1.1 q₀.1.2 (hv54 0) (hv54 1)]
          obtain ⟨_, habs, heq_θ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hq₀P.1.1.1
          refine ⟨swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.1.1), ?_,
            by rw [heq_θ, sub24_tw_pinch_rotAnti (by linarith)], heq⟩
          have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
          have hs_le : |swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.1.1)| ≤ 1 / 9 := by
            rw [abs_le]; constructor
            · have := hsm (abs_le.mp habs).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
            · exact (hsm (abs_le.mp habs).2).trans_eq hval0'
          have hs2 : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.1.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.1.1))]
          have hβ2 : (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1)) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [hβ_lt q₀.2 hvle, abs_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1))]
          linarith
        exact ⟨_, hpos, fun q hq => hq₀_min hq⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, fun q hq => by rw [hne] at hq; exact False.elim hq⟩
    obtain ⟨δ_v, hδv0, hδv_gap⟩ := hex_δv
    -- Substep 4A: gated `r2bVWallPush ε₁` (`f₃ → f₃a`)
    let lam1 : Euc4 → ℝ := fun z =>
      Real.smoothTransition ((r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) - α_s) / (α₂ - α_s)) *
      Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀)) *
      Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε₁ - ‖r2bTorusUnpackV z‖) / (ε₁ / 2))
    let Ψ₁ : Euc4 → Euc4 := fun z =>
      torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z)
        (r2bVWallPush ε₁ δ_v (lam1 z) (r2bTorusUnpackV z))
    let V₁ : Set Euc4 :=
      {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < α₁ ∧
        α_s < r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ∧ ‖r2bTorusUnpackV z‖ < 1 + (7 / 4 : ℝ) * ε₁}
    have hlam1_01 : ∀ z, 0 ≤ lam1 z ∧ lam1 z ≤ 1 := fun z => by
      have ha0 := Real.smoothTransition.nonneg ((r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) - α_s) / (α₂ - α_s))
      have ha1 := Real.smoothTransition.le_one ((r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) - α_s) / (α₂ - α_s))
      have hb0 := Real.smoothTransition.nonneg ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀))
      have hb1 := Real.smoothTransition.le_one ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀))
      have hc0 := Real.smoothTransition.nonneg ((1 + (3 / 2 : ℝ) * ε₁ - ‖r2bTorusUnpackV z‖) / (ε₁ / 2))
      have hc1 := Real.smoothTransition.le_one ((1 + (3 / 2 : ℝ) * ε₁ - ‖r2bTorusUnpackV z‖) / (ε₁ / 2))
      have hab : 0 ≤ Real.smoothTransition ((r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) - α_s) / (α₂ - α_s)) *
          Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀)) ∧
          Real.smoothTransition ((r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) - α_s) / (α₂ - α_s)) *
          Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀)) ≤ 1 :=
        ⟨mul_nonneg ha0 hb0, by nlinarith⟩
      exact ⟨mul_nonneg hab.1 hc0, by dsimp only [lam1]; nlinarith⟩
    have hΨ₁_c : ContinuousOn Ψ₁ K_θ := by
      have hl1_c : ContinuousOn lam1 r2bTorusUnpackDom :=
        ((Real.smoothTransition.continuous.comp_continuousOn
          (((continuousOn_r2bThetaAbsAlphaClamped.comp hph_c hph_sph).sub continuousOn_const).div_const _)).mul
         (Real.smoothTransition.continuous.comp_continuousOn
          ((continuousOn_const.sub (continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph)).div_const _))).mul
         (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.sub hv_c.norm).div_const _))
      exact (s32c_torusThickMap_continuous.comp_continuousOn
        ((hth_c.prodMk hph_c).prodMk ((continuous_r2bVWallPush hε10 hδv0).comp_continuousOn
          (hl1_c.prodMk hv_c)))).mono hKθ_dom
    have hΨ₁_maps : ∀ z ∈ K_θ, Ψ₁ z ∈ K_θ := by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
      have hv_le := mem_closedBall_zero_iff.mp hv
      have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
      have hp := (r2bVWallPush_props hε10 hδv0 (hlam1_01 (torusThickMap θ.1 φ.1 v)).1 (hlam1_01 (torusThickMap θ.1 φ.1 v)).2 v).1
      exact ⟨((θ, φ), r2bVWallPush ε₁ δ_v (lam1 (torusThickMap θ.1 φ.1 v)) v),
        ⟨⟨hθ, hφ⟩, mem_closedBall_zero_iff.mpr (hp.trans (max_le hv_le (by linarith)))⟩,
        by dsimp only [Ψ₁]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
    have hΨ₁_id : ∀ z ∈ K_θ, z ∉ V₁ → Ψ₁ z = z := by
      intro z hz hnot
      have hzd := hKθ_dom hz
      have hlam0 : lam1 z = 0 := by
        have hor : α₁ ≤ r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ∨
            r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ≤ α_s ∨
            1 + (7 / 4 : ℝ) * ε₁ ≤ ‖r2bTorusUnpackV z‖ := by
          by_contra h; push Not at h; exact hnot ⟨hzd, h.1, h.2.1, h.2.2⟩
        dsimp only [lam1]
        rcases hor with ha | hg | hv
        · have hz1 : Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          rw [hz1, mul_zero, zero_mul]
        · have hz2 : Real.smoothTransition ((r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) - α_s) / (α₂ - α_s)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          rw [hz2, zero_mul, zero_mul]
        · have hz3 : Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε₁ - ‖r2bTorusUnpackV z‖) / (ε₁ / 2)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          rw [hz3, mul_zero]
      dsimp only [Ψ₁]; rw [hlam0, r2bVWallPush_zero, r2bTorusUnpack_reconstruct hzd]
    obtain ⟨f₃a, hf3a_cont, hf3a_on, hf3a_out⟩ :=
      r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKθ_cpt (hKθ_sub_band.trans hKband_UG)
        (hOpen_θ α₁ (1 + (7 / 4 : ℝ) * ε₁))
        (fun z hz => hunpack_θ z hz.1 (by linarith [hz.2.1]) hz.2.2.1.le (by linarith [hz.2.2.2]))
        ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) (hKband_inj.mono hKθ_sub_band) hΨ₁_c hΨ₁_maps hΨ₁_id hf3_cont
    have hf3a_bdry : ∀ p ∈ parabLensBdry2D, f₃a p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := fun p hp => by
      rw [hf3a_out p fun ⟨z, hzV, hzeq⟩ => by
        rw [hf3_bdry p hp] at hzeq
        exact hBdry_miss_band p hp ⟨z, hKθ_sub_band (hunpack_θ z hzV.1 (by linarith [hzV.2.1]) hzV.2.2.1.le (by linarith [hzV.2.2.2])), hzeq⟩,
        hf3_bdry p hp]
    have hf3a_avoid : Disjoint (f₃a '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
      by_cases hf3m : f₃ p ∈ G '' K_θ
      · rcases hf3m with ⟨z, hz, hzeq⟩
        rw [hf3a_on p z hz hzeq.symm] at hmem
        rcases hmem with hKa | hKb
        · exact Set.disjoint_left.mp hKband_disj ⟨_, hKθ_sub_band (hΨ₁_maps z hz), rfl⟩ (Or.inl hKa)
        · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
          have hv_le := mem_closedBall_zero_iff.mp hv
          have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
          set v' := r2bVWallPush ε₁ δ_v (lam1 (torusThickMap θ.1 φ.1 v)) v
          have hv'le : ‖v'‖ ≤ 1 + 2 * ε₁ :=
            (r2bVWallPush_props hε10 hδv0 (hlam1_01 (torusThickMap θ.1 φ.1 v)).1 (hlam1_01 (torusThickMap θ.1 φ.1 v)).2 v).1.trans (max_le hv_le (by linarith))
          have hΨeq : Ψ₁ (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v' := by
            dsimp only [Ψ₁, v']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
          rw [hΨeq, s24c_v0AllCapBdy_eq_union] at hKb
          rcases hKb with hA_hit | hB_hit
          · exact hNot_bA_of_ge θ φ v' (by linarith) (by linarith) (by dsimp only [ε₁] at hv'le; linarith) hA_hit
          · by_cases hθ0' : r2bThetaAbsAlphaClamped θ.1 ≤ α₀'
            · have hgv := hδv_gap ((θ, φ), v) ⟨⟨⟨hθ0', hφ⟩, hv⟩, ⟨p, hp, hzeq.symm⟩⟩
              have hvne : v 0 ≠ r2bVWall (v 1) := fun h => by rw [h, sub_self, abs_zero] at hgv; linarith
              have hv'ne : v' 0 ≠ r2bVWall (v' 1) :=
                (r2bVWallPush_props hε10 hδv0 (hlam1_01 (torusThickMap θ.1 φ.1 v)).1 (hlam1_01 (torusThickMap θ.1 φ.1 v)).2 v).2.2.1 hvne
              have hv'54 : ∀ i : Fin 2, |v' i| < 5 / 4 := fun i =>
                ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' i).trans hv'le).trans_lt (by dsimp only [ε₁]; linarith)
              change G (torusThickMap θ.1 φ.1 v') ∈ v6StepDKbB Qv at hB_hit
              dsimp only [G] at hB_hit
              rw [(hExt_eq θ φ v' (hQ_gt θ φ (Or.inl (by linarith))) (by dsimp only [ε₁] at hv'le; linarith)).2] at hB_hit
              obtain ⟨_, _, _, hvw'⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
                θ φ (hv'54 0) (hv'54 1)).mp hB_hit
              exact hv'ne hvw'
            · push Not at hθ0'
              have hl0 : lam1 (torusThickMap θ.1 φ.1 v) = 0 := by
                dsimp only [lam1]; rw [hu.2.2.1]
                have hz := Real.smoothTransition.zero_of_nonpos (x := (α₀' - r2bThetaAbsAlphaClamped θ.1) / (α₀' - α₀))
                  (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
                rw [hz, mul_zero, zero_mul]
              have hv'eq : v' = v := by dsimp only [v']; rw [hl0, r2bVWallPush_zero]
              rw [hv'eq] at hB_hit
              exact Set.disjoint_left.mp hf3_avoid ⟨p, hp, rfl⟩ (Or.inr (by
                rw [← hzeq, s24c_v0AllCapBdy_eq_union]; exact Or.inr hB_hit))
      · rw [hf3a_out p fun ⟨z, hzV, hzeq⟩ => hf3m ⟨z, hunpack_θ z hzV.1 (by linarith [hzV.2.1]) hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hmem
        exact Set.disjoint_left.mp hf3_avoid ⟨p, hp, rfl⟩ hmem
    have hf3a_clear_α₀ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 ≤ α₀ → ‖v‖ < 1 + ε₁ → f₃a p ≠ G (torusThickMap θ.1 φ.1 v) := by
      intro p hp θ φ v hθ hv hEq
      by_cases hφ2 : r2bThetaAbsAlphaClamped φ.1 < α₂
      · -- Cannot hit `{α_θ ≤ α₀, α_φ < α₂} × closedBall 0 (1 + ε)` because `f₃` cleared corner & `Ψ₁` fixes `φ`!
        by_cases hf3m : f₃ p ∈ G '' K_θ
        · rcases hf3m with ⟨_, ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩, hz₀eq⟩
          have hv₀_le : ‖v₀‖ ≤ 1 + ε := (mem_closedBall_zero_iff.mp hv₀).trans (by dsimp only [ε₁]; linarith)
          by_cases hφ₀2 : r2bThetaAbsAlphaClamped φ₀.1 < α₂
          · exact hf3_corner p hp θ₀ φ₀ v₀ (by linarith) hφ₀2 hv₀_le hz₀eq.symm
          · push Not at hφ₀2
            rw [hf3a_on p _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩ hz₀eq.symm] at hEq
            have hz_in : torusThickMap θ.1 φ.1 v ∈ K_band :=
              ⟨((θ, φ), v), ⟨Or.inl (by linarith), mem_closedBall_zero_iff.mpr (by dsimp only [ε₁] at hv; linarith)⟩, rfl⟩
            have hze := hKband_inj (hKθ_sub_band (hΨ₁_maps _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩)) hz_in hEq
            have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
            set v' := r2bVWallPush ε₁ δ_v (lam1 (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
            have hv'le : ‖v'‖ ≤ 1 + 2 * ε₁ :=
              (r2bVWallPush_props hε10 hδv0 (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).1.trans (max_le (mem_closedBall_zero_iff.mp hv₀) (by linarith))
            have hΨeq : Ψ₁ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
              dsimp only [Ψ₁, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
            rw [hΨeq] at hze
            have hu' := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv'le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            have hφeq : φ₀.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
            rw [hφeq] at hφ₀2; linarith
        · rw [hf3a_out p fun ⟨z, hzV, hzeq⟩ => hf3m ⟨z, hunpack_θ z hzV.1 (by linarith [hzV.2.1]) hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
          exact hf3_corner p hp θ φ v (by linarith) hφ2 (by dsimp only [ε₁] at hv; linarith) hEq
      · push Not at hφ2
        have hzt : torusThickMap θ.1 φ.1 v ∈ K_θ :=
          ⟨((θ, φ), v), ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
        by_cases hf3m : f₃ p ∈ G '' K_θ
        · rcases hf3m with ⟨z₀, hz₀, hz₀eq⟩
          rw [hf3a_on p z₀ hz₀ hz₀eq.symm] at hEq
          have hze := hKband_inj (hKθ_sub_band (hΨ₁_maps z₀ hz₀)) (hKθ_sub_band hzt) hEq
          rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩
          have hv₀_le := mem_closedBall_zero_iff.mp hv₀
          have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
          set v' := r2bVWallPush ε₁ δ_v (lam1 (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
          have hv'p := r2bVWallPush_props hε10 hδv0 (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀
          have hv'_le : ‖v'‖ ≤ 1 + 2 * ε₁ := hv'p.1.trans (max_le hv₀_le (by linarith))
          have hΨeq : Ψ₁ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
            dsimp only [Ψ₁, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
          rw [hΨeq] at hze
          have hu' := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv'_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
          have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
          have hθeq : θ₀.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
          have hφeq : φ₀.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
          have hveq : v' = v := by dsimp only [v']; rw [← hu'.2.1, hze, huv.2.1]
          by_cases hv₀R : 1 + ε₁ ≤ ‖v₀‖
          · have hge : 1 + ε₁ ≤ ‖v'‖ := hv'p.2.1 hv₀R
            rw [hveq] at hge; linarith
          · push Not at hv₀R
            have hl1 : lam1 (torusThickMap θ₀.1 φ₀.1 v₀) = 1 := by
              dsimp only [lam1]; rw [hu₀.2.2.1, hu₀.2.2.2, hu₀.2.1, hθeq, hφeq]
              rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
                  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
                  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)]; ring
            have hgap := hδv_gap ((θ₀, φ₀), v₀) ⟨⟨⟨by rw [hθeq]; linarith, hφ₀⟩, hv₀⟩, ⟨p, hp, hz₀eq.symm⟩⟩
            have heq_n : ‖v'‖ = 1 + ε₁ := hv'p.2.2.2 hl1 hv₀R.le hgap
            rw [hveq] at heq_n; linarith
        · rw [hf3a_out p fun ⟨z, hzV, hzeq⟩ => hf3m ⟨z, hunpack_θ z hzV.1 (by linarith [hzV.2.1]) hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
          exact hf3m ⟨_, hzt, hEq.symm⟩
    have hf3a_corner : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 ≤ α_s → r2bThetaAbsAlphaClamped φ.1 < α₂ →
        ‖v‖ ≤ 1 + ε → f₃a p ≠ G (torusThickMap θ.1 φ.1 v) := by
      intro p hp θ φ v hθ hφ hv hEq
      by_cases hf3m : f₃ p ∈ G '' K_θ
      · rcases hf3m with ⟨_, ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩, hz₀eq⟩
        have hv₀_le : ‖v₀‖ ≤ 1 + ε := (mem_closedBall_zero_iff.mp hv₀).trans (by dsimp only [ε₁]; linarith)
        by_cases hφ₀2 : r2bThetaAbsAlphaClamped φ₀.1 < α₂
        · exact hf3_corner p hp θ₀ φ₀ v₀ (by linarith) hφ₀2 hv₀_le hz₀eq.symm
        · push Not at hφ₀2
          rw [hf3a_on p _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩ hz₀eq.symm] at hEq
          have hz_in : torusThickMap θ.1 φ.1 v ∈ K_band :=
            ⟨((θ, φ), v), ⟨Or.inl (by linarith), mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
          have hze := hKband_inj (hKθ_sub_band (hΨ₁_maps _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩)) hz_in hEq
          have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
          set v' := r2bVWallPush ε₁ δ_v (lam1 (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
          have hv'le : ‖v'‖ ≤ 1 + 2 * ε₁ :=
            (r2bVWallPush_props hε10 hδv0 (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).1.trans (max_le (mem_closedBall_zero_iff.mp hv₀) (by linarith))
          have hΨeq : Ψ₁ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
            dsimp only [Ψ₁, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
          rw [hΨeq] at hze
          have hu' := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv'le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
          have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv; linarith [(abs_le.mp this).1])
          have hφeq : φ₀.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
          rw [hφeq] at hφ₀2; linarith
      · rw [hf3a_out p fun ⟨z, hzV, hzeq⟩ => hf3m ⟨z, hunpack_θ z hzV.1 (by linarith [hzV.2.1]) hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
        exact hf3_corner p hp θ φ v (by linarith) hφ hv hEq
    -- Substep 4B: gated `pushAlpha` on `θ` (`f₃a → f₄`)
    let Ψ₂ : Euc4 → Euc4 := fun z =>
      let α' := sub24TwGatedPushAlpha α₀ α_s ε₁ α_s α₂ ‖r2bTorusUnpackV z‖
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) (r2bThetaRawAlpha (r2bTorusUnpackTheta z))
      torusThickMap (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0))
        (r2bTorusUnpackPhi z) (r2bTorusUnpackV z)
    let V₂ : Set Euc4 :=
      {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < α_s ∧
        α_s < r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ∧ ‖r2bTorusUnpackV z‖ < 1 + (3 / 4 : ℝ) * ε₁}
    have hΨ₂_c : ContinuousOn Ψ₂ K_θ := by
      have htr_c : ContinuousOn (fun z : Euc4 =>
          (‖r2bTorusUnpackV z‖, (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z),
            r2bThetaRawAlpha (r2bTorusUnpackTheta z)))) r2bTorusUnpackDom :=
        hv_c.norm.prodMk ((continuousOn_r2bThetaAbsAlphaClamped.comp hph_c hph_sph).prodMk (hraw_c.comp_continuousOn hth_c))
      have hpa_c : ContinuousOn (fun z => sub24TwGatedPushAlpha α₀ α_s ε₁ α_s α₂ ‖r2bTorusUnpackV z‖
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) (r2bThetaRawAlpha (r2bTorusUnpackTheta z)))
          r2bTorusUnpackDom := by
        have h := (continuous_sub24TwGatedPushAlpha (α₀ := α₀) (α_s := α_s) (ε_s := ε₁) (g_lo := α_s) (g_hi := α₂)).comp_continuousOn htr_c
        exact h
      exact (s32c_torusThickMap_continuous.comp_continuousOn
        ((((swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp hrot_c).comp_continuousOn hpa_c).prodMk hph_c).prodMk
          hv_c)).mono hKθ_dom
    have hΨ₂_maps : ∀ z ∈ K_θ, Ψ₂ z ∈ K_θ := by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
      have hv_le := mem_closedBall_zero_iff.mp hv
      have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
      obtain ⟨_, habs, _⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
      set α' := sub24TwGatedPushAlpha α₀ α_s ε₁ α_s α₂ ‖v‖ (r2bThetaAbsAlphaClamped φ.1) (r2bThetaRawAlpha θ.1)
      have hα'_le : |α'| ≤ α_s := (sub24TwGatedPushAlpha_props hα₀0 hε10 hαslt habs).2.1
      let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
        rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      have hθ'a := (r2b_absAlpha_of_rotAnti (θ := θ') (by linarith) (Equiv.apply_symm_apply _ _)).2
      exact ⟨((θ', φ), v), ⟨⟨by rw [hθ'a]; exact hα'_le, hφ⟩, hv⟩,
        by dsimp only [Ψ₂, θ', α']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
    have hΨ₂_id : ∀ z ∈ K_θ, z ∉ V₂ → Ψ₂ z = z := by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩ hnot
      have hv_le := mem_closedBall_zero_iff.mp hv
      have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
      obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
      have hor : |r2bThetaRawAlpha θ.1| = α_s ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α_s ∨ 1 + (5 / 8 : ℝ) * ε₁ ≤ ‖v‖ := by
        have hc : α_s ≤ r2bThetaAbsAlphaClamped θ.1 ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α_s ∨ 1 + (3 / 4 : ℝ) * ε₁ ≤ ‖v‖ := by
          by_contra h; push Not at h
          exact hnot ⟨hu.1, by rw [hu.2.2.1]; exact h.1, by rw [hu.2.2.2]; exact h.2.1, by rw [hu.2.1]; exact h.2.2⟩
        rcases hc with ha | hg | hr
        · left; have := (r2b_absAlpha_of_rotAnti (by linarith) heq).2; linarith
        · exact Or.inr (Or.inl hg)
        · exact Or.inr (Or.inr (by linarith))
      have hpa := (sub24TwGatedPushAlpha_props hα₀0 hε10 hαslt habs).2.2.1 hor
      dsimp only [Ψ₂]; rw [hu.2.1, hu.2.2.1, hu.2.2.2, hpa, ← heq, Equiv.symm_apply_apply]
    obtain ⟨f₄, hf4_cont, hf4_on, hf4_out⟩ :=
      r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKθ_cpt (hKθ_sub_band.trans hKband_UG)
        (hOpen_θ α_s (1 + (3 / 4 : ℝ) * ε₁))
        (fun z hz => hunpack_θ z hz.1 hz.2.1.le hz.2.2.1.le (by linarith [hz.2.2.2]))
        ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) (hKband_inj.mono hKθ_sub_band) hΨ₂_c hΨ₂_maps hΨ₂_id hf3a_cont
    refine ⟨f₄, hf4_cont, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hf4_out p fun ⟨z, hzV, hzeq⟩ => by
        rw [hf3a_bdry p hp] at hzeq
        exact hBdry_miss_band p hp ⟨z, hKθ_sub_band (hunpack_θ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2])), hzeq⟩,
        hf3a_bdry p hp]
    · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
      by_cases hf3am : f₃a p ∈ G '' K_θ
      · rcases hf3am with ⟨z, hz, hzeq⟩
        rw [hf4_on p z hz hzeq.symm] at hmem
        rcases hmem with hKa | hKb
        · exact Set.disjoint_left.mp hKband_disj ⟨_, hKθ_sub_band (hΨ₂_maps z hz), rfl⟩ (Or.inl hKa)
        · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
          have hv_le := mem_closedBall_zero_iff.mp hv
          have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
          obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
          set a := r2bThetaRawAlpha θ.1
          set α' := sub24TwGatedPushAlpha α₀ α_s ε₁ α_s α₂ ‖v‖ (r2bThetaAbsAlphaClamped φ.1) a
          have hpa := sub24TwGatedPushAlpha_props hα₀0 hε10 hαslt habs (r := ‖v‖) (g := r2bThetaAbsAlphaClamped φ.1)
          have hα'_le : |α'| ≤ α_s := hpa.2.1
          let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
            rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
          have hθ'eq : swarmPuncDiskDiffeo2D.toEquiv θ'.1 = rotAngle2D α' torusAntiE0 := Equiv.apply_symm_apply _ _
          have hθ'a : r2bThetaAbsAlphaClamped θ'.1 ≤ α_s := by rw [(r2b_absAlpha_of_rotAnti (by linarith [hα'_le]) hθ'eq).2]; exact hα'_le
          have hΨeq : Ψ₂ (torusThickMap θ.1 φ.1 v) = torusThickMap θ'.1 φ.1 v := by
            dsimp only [Ψ₂, θ', α', a]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
          rw [hΨeq, s24c_v0AllCapBdy_eq_union] at hKb
          rcases hKb with hA_hit | hB_hit
          · exact hNot_bA_of_ge θ' φ v (by linarith) (by linarith) (by dsimp only [ε₁] at hv_le; linarith) hA_hit
          · have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv_le).trans_lt (by dsimp only [ε₁]; linarith)
            change G (torusThickMap θ'.1 φ.1 v) ∈ v6StepDKbB Qv at hB_hit
            dsimp only [G] at hB_hit
            rw [(hExt_eq θ' φ v (hQ_gt θ' φ (Or.inl (by linarith))) (by dsimp only [ε₁] at hv_le; linarith)).2] at hB_hit
            obtain ⟨s', hs'b, hθ's, hvw⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
              θ' φ (hv54 0) (hv54 1)).mp hB_hit
            rw [hθ'eq, sub24_tw_pinch_rotAnti (by linarith [hα'_le])] at hθ's
            have hs'abs : |s'| ≤ 1 / 8 := abs_le_of_sq_le_sq
              (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
            have hsq := sub24_tw_mono_pinch_sq hρ0 hρ1 (by linarith) hpa.1 (hpa.2.1.trans (by linarith)) hs'abs hθ's
            refine Set.disjoint_left.mp hf3a_avoid ⟨p, hp, rfl⟩ (Or.inr ?_)
            rw [← hzeq, s24c_v0AllCapBdy_eq_union]; right
            change G (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv
            dsimp only [G]; rw [(hExt_eq θ φ v (hQ_gt θ φ (Or.inl (by linarith))) (by dsimp only [ε₁] at hv_le; linarith)).2]
            rw [s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
            exact ⟨swarmNarrowPinchAngle ρ a, by linarith, by rw [heq, sub24_tw_pinch_rotAnti (by linarith)], hvw⟩
      · rw [hf4_out p fun ⟨z, hzV, hzeq⟩ => hf3am ⟨z, hunpack_θ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hmem
        exact Set.disjoint_left.mp hf3a_avoid ⟨p, hp, rfl⟩ hmem
    · intro p hp
      by_cases hf3am : f₃a p ∈ G '' K_θ
      · rcases hf3am with ⟨z, hz, hzeq⟩
        rw [hf4_on p z hz hzeq.symm]; exact hKband_shell _ ⟨_, hKθ_sub_band (hΨ₂_maps z hz), rfl⟩
      · rw [hf4_out p fun ⟨z, hzV, hzeq⟩ => hf3am ⟨z, hunpack_θ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩]
        by_cases hf3m : f₃ p ∈ G '' K_θ
        · rcases hf3m with ⟨z, hz, hzeq⟩
          rw [hf3a_on p z hz hzeq.symm]; exact hKband_shell _ ⟨_, hKθ_sub_band (hΨ₁_maps z hz), rfl⟩
        · rw [hf3a_out p fun ⟨z, hzV, hzeq⟩ => hf3m ⟨z, hunpack_θ z hzV.1 (by linarith [hzV.2.1]) hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩]
          exact hf3_shell p hp
    · intro p hp θ φ v hθ hv hEq
      by_cases hφ2 : r2bThetaAbsAlphaClamped φ.1 < α₂
      · by_cases hf3am : f₃a p ∈ G '' K_θ
        · rcases hf3am with ⟨_, ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩, hz₀eq⟩
          have hv₀_le : ‖v₀‖ ≤ 1 + ε := (mem_closedBall_zero_iff.mp hv₀).trans (by dsimp only [ε₁]; linarith)
          by_cases hφ₀2 : r2bThetaAbsAlphaClamped φ₀.1 < α₂
          · exact hf3a_corner p hp θ₀ φ₀ v₀ hθ₀ hφ₀2 hv₀_le hz₀eq.symm
          · push Not at hφ₀2
            rw [hf4_on p _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩ hz₀eq.symm] at hEq
            have hz_in : torusThickMap θ.1 φ.1 v ∈ K_band :=
              ⟨((θ, φ), v), ⟨Or.inl (by linarith), mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
            have hze := hKband_inj (hKθ_sub_band (hΨ₂_maps _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩)) hz_in hEq
            have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
            set α' := sub24TwGatedPushAlpha α₀ α_s ε₁ α_s α₂ ‖v₀‖ (r2bThetaAbsAlphaClamped φ₀.1) (r2bThetaRawAlpha θ₀.1)
            let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
              rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
            have hΨeq : Ψ₂ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ'.1 φ₀.1 v₀ := by
              dsimp only [Ψ₂, θ', α']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
            rw [hΨeq] at hze
            have hu' := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ₀) (v := v₀)
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
            have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v)
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv; linarith [(abs_le.mp this).1])
              (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv; linarith [(abs_le.mp this).1])
            have hφeq : φ₀.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
            rw [hφeq] at hφ₀2; linarith
        · rw [hf4_out p fun ⟨z, hzV, hzeq⟩ => hf3am ⟨z, hunpack_θ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
          exact hf3a_corner p hp θ φ v hθ.le hφ2 (by linarith) hEq
      · push Not at hφ2
        have hzt : torusThickMap θ.1 φ.1 v ∈ K_θ :=
          ⟨((θ, φ), v), ⟨⟨hθ.le, by linarith⟩, mem_closedBall_zero_iff.mpr (by dsimp only [ε₁]; linarith)⟩, rfl⟩
        by_cases hf3am : f₃a p ∈ G '' K_θ
        · rcases hf3am with ⟨z₀, hz₀, hz₀eq⟩
          rw [hf4_on p z₀ hz₀ hz₀eq.symm] at hEq
          have hze := hKband_inj (hKθ_sub_band (hΨ₂_maps z₀ hz₀)) (hKθ_sub_band hzt) hEq
          rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩
          have hv₀_le := mem_closedBall_zero_iff.mp hv₀
          have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
          obtain ⟨_, habs₀, heq₀⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ₀
          set α' := sub24TwGatedPushAlpha α₀ α_s ε₁ α_s α₂ ‖v₀‖ (r2bThetaAbsAlphaClamped φ₀.1) (r2bThetaRawAlpha θ₀.1)
          let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
            rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
          have hΨeq : Ψ₂ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ'.1 φ₀.1 v₀ := by
            dsimp only [Ψ₂, θ', α']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
          rw [hΨeq] at hze
          have hu' := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ₀) (v := v₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; dsimp only [ε₁] at this; linarith [(abs_le.mp this).1])
          have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv; linarith [(abs_le.mp this).1])
          have hveq : v₀ = v := by rw [← hu'.2.1, hze, huv.2.1]
          have hθeq : θ'.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
          have hφeq : φ₀.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
          have hα₀_le : α₀ ≤ |r2bThetaRawAlpha θ₀.1| := by
            by_contra hlt; push Not at hlt
            have hcl : r2bThetaAbsAlphaClamped θ₀.1 ≤ α₀ := by rw [(r2b_absAlpha_of_rotAnti (by linarith) heq₀).2]; exact hlt.le
            exact hf3a_clear_α₀ p hp θ₀ φ₀ v₀ hcl (by rw [hveq]; dsimp only [ε₁]; linarith) hz₀eq.symm
          have hα'_eq : |α'| = α_s :=
            (sub24TwGatedPushAlpha_props hα₀0 hε10 hαslt habs₀).2.2.2 (by rw [hφeq]; exact hφ2)
              (by rw [hveq]; dsimp only [ε₁]; linarith) hα₀_le
          have hθ'c := (r2b_absAlpha_of_rotAnti (θ := θ') (by linarith) (Equiv.apply_symm_apply _ _)).2
          rw [hθeq, hα'_eq] at hθ'c; linarith
        · rw [hf4_out p fun ⟨z, hzV, hzeq⟩ => hf3am ⟨z, hunpack_θ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
          exact hf3am ⟨_, hzt, hEq.symm⟩
  obtain ⟨f₄, hf4_cont, hf4_bdry, hf4_avoid, hf4_shell, hf4_clear_θ⟩ := hStep4
  -- =========================================================================
  -- Step 5: `φ`-wall strip push (`K_φ := {α₁ ≤ α_θ, α_φ ≤ α_s} × closedBall 0 (1 + ε/4)`), `f₄ → f₅`!
  -- =========================================================================
  let ε₂ : ℝ := ε / 8
  have hε20 : 0 < ε₂ := by dsimp only [ε₂]; linarith
  let S_φ : Set (BoundaryS1 × BoundaryS1) :=
    {q | α₁ ≤ r2bThetaAbsAlphaClamped q.1.1 ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α_s}
  have hSφ_cpt : IsCompact S_φ :=
    ((isClosed_le continuous_const hCl1).inter (isClosed_le hCl2 continuous_const)).isCompact
  let K_φ : Set Euc4 := mkT '' (S_φ ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))
  have hKφ_cpt : IsCompact K_φ := (hSφ_cpt.prod (isCompact_closedBall _ _)).image hmkT_c
  have hKφ_sub_band : K_φ ⊆ K_band := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨_, hφ⟩, hv⟩, rfl⟩
    exact ⟨((θ, φ), v), ⟨Or.inr (by linarith), mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hv).trans (by dsimp only [ε₂]; linarith))⟩, rfl⟩
  have hKφ_dom : K_φ ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    have hv_le : ‖v‖ ≤ 2 := (mem_closedBall_zero_iff.mp hv).trans (by dsimp only [ε₂]; linarith)
    exact (r2bTorusUnpack_torusThickMap
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])).1
  have hunpack_φ : ∀ z ∈ r2bTorusUnpackDom,
      α₁ ≤ r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) →
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ≤ α_s →
      ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε₂ → z ∈ K_φ := fun z hz hθ hφ hv =>
    ⟨((⟨_, hth_sph z hz⟩, ⟨_, hph_sph z hz⟩), r2bTorusUnpackV z), ⟨⟨hθ, hφ⟩, mem_closedBall_zero_iff.mpr hv⟩,
      r2bTorusUnpack_reconstruct hz⟩
  have hOpen_φ : ∀ (a rad : ℝ),
      IsOpen {z ∈ r2bTorusUnpackDom | α₁ < r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ∧
        r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < a ∧ ‖r2bTorusUnpackV z‖ < rad} := fun a rad => by
    have h1 := (continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph).isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Ioi (a := α₁))
    have h2 := (continuousOn_r2bThetaAbsAlphaClamped.comp hph_c hph_sph).isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Iio (a := a))
    have h3 := hv_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Iio (a := rad))
    have heq : (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) ⁻¹' Set.Ioi α₁) ∩
        ((r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) ⁻¹' Set.Iio a) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad)) =
        {z ∈ r2bTorusUnpackDom | α₁ < r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ∧
          r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < a ∧ ‖r2bTorusUnpackV z‖ < rad} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, Function.comp_apply, Set.mem_ofPred_eq]
      tauto
    rw [← heq]; exact h1.inter (h2.inter h3)
  -- Compactness gap `δ_v2 > 0` for `|v 0 + r2bVWall (v 1)|` on `{α₁ ≤ α_θ, α_φ ≤ α₀'} × closedBall 0 (1 + 2ε₂)`:
  let B_φ : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
    ({q : BoundaryS1 × BoundaryS1 | α₁ ≤ r2bThetaAbsAlphaClamped q.1.1 ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₀'}) ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂)
  have hBφ_cpt : IsCompact B_φ :=
    (((isClosed_le continuous_const hCl1).inter (isClosed_le hCl2 continuous_const)).isCompact).prod (isCompact_closedBall _ _)
  have hGm_φ : ContinuousOn (G ∘ mkT) B_φ :=
    (((S1.t k).htor_cd j).continuousOn.mono (hKφ_sub_band.trans hKband_UG)).comp hmkT_c.continuousOn
      fun q hq => ⟨q, ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩, rfl⟩
  let P_φ : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := B_φ ∩ (G ∘ mkT) ⁻¹' (f₄ '' parabLens2D)
  have hPφ_cpt : IsCompact P_φ :=
    hBφ_cpt.of_isClosed_subset
      (hGm_φ.preimage_isClosed_of_isClosed hBφ_cpt.isClosed (isCompact_parabLens2D.image_of_continuousOn hf4_cont).isClosed)
      Set.inter_subset_left
  have hex_δv2 : ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ q ∈ P_φ, δ_v ≤ |q.2 0 + r2bVWall (q.2 1)| := by
    by_cases hne : P_φ.Nonempty
    · have hgc : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 => |q.2 0 + r2bVWall (q.2 1)|) :=
        (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)).add
          (continuous_r2bVWall.comp ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)))).abs
      obtain ⟨q₀, hq₀P, hq₀_min⟩ := hPφ_cpt.exists_isMinOn hne hgc.continuousOn
      have hpos : 0 < |q₀.2 0 + r2bVWall (q₀.2 1)| := by
        rw [abs_pos]; intro heq
        refine Set.disjoint_left.mp hf4_avoid hq₀P.2 (Or.inr ?_)
        rw [s24c_v0AllCapBdy_eq_union]; left
        change G (torusThickMap q₀.1.1.1 q₀.1.2.1 q₀.2) ∈ s24cKbA Qv
        have hvle : ‖q₀.2‖ ≤ 1 + 2 * ε := (mem_closedBall_zero_iff.mp hq₀P.1.2).trans (by dsimp only [ε₂]; linarith)
        dsimp only [G]; rw [(hExt_eq q₀.1.1 q₀.1.2 q₀.2 (hQ_gt _ _ (Or.inr (by linarith [hq₀P.1.1.2]))) hvle).2]
        have hv54 : ∀ i : Fin 2, |q₀.2 i| < 5 / 4 := fun i =>
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₀.2 i).trans hvle).trans_lt (by linarith)
        rw [s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 q₀.1.1 q₀.1.2 (hv54 0) (hv54 1)]
        obtain ⟨_, habs, heq_φ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hq₀P.1.1.2
        refine ⟨swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.2.1), ?_,
          by rw [heq_φ, sub24_tw_pinch_rotAnti (by linarith)], by linarith⟩
        have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
        have hs_le : |swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.2.1)| ≤ 1 / 9 := by
          rw [abs_le]; constructor
          · have := hsm (abs_le.mp habs).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
          · exact (hsm (abs_le.mp habs).2).trans_eq hval0'
        have hs2 : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.2.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.2.1))]
        have hβ2 : (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1)) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [hβ_lt q₀.2 hvle, abs_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1))]
        linarith
      exact ⟨_, hpos, fun q hq => hq₀_min hq⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun q hq => by rw [hne] at hq; exact False.elim hq⟩
  obtain ⟨δ_v2, hδv20, hδv2_gap⟩ := hex_δv2
  -- Substep 5A: mirrored gated `r2bVWallPush ε₂` (`f₄ → f₄a`)
  let lam2 : Euc4 → ℝ := fun z =>
    Real.smoothTransition ((r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) - α₁) / (α_s - α₁)) *
    Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) / (α₀' - α₀)) *
    Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε₂ - ‖r2bTorusUnpackV z‖) / (ε₂ / 2))
  let Ψ₃ : Euc4 → Euc4 := fun z =>
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z)
      (s24cReflX (r2bVWallPush ε₂ δ_v2 (lam2 z) (s24cReflX (r2bTorusUnpackV z))))
  let V₃ : Set Euc4 :=
    {z ∈ r2bTorusUnpackDom | α₁ < r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ∧
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < α₁ ∧ ‖r2bTorusUnpackV z‖ < 1 + (7 / 4 : ℝ) * ε₂}
  have hlam2_01 : ∀ z, 0 ≤ lam2 z ∧ lam2 z ≤ 1 := fun z => by
    have ha0 := Real.smoothTransition.nonneg ((r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) - α₁) / (α_s - α₁))
    have ha1 := Real.smoothTransition.le_one ((r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) - α₁) / (α_s - α₁))
    have hb0 := Real.smoothTransition.nonneg ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) / (α₀' - α₀))
    have hb1 := Real.smoothTransition.le_one ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) / (α₀' - α₀))
    have hc0 := Real.smoothTransition.nonneg ((1 + (3 / 2 : ℝ) * ε₂ - ‖r2bTorusUnpackV z‖) / (ε₂ / 2))
    have hc1 := Real.smoothTransition.le_one ((1 + (3 / 2 : ℝ) * ε₂ - ‖r2bTorusUnpackV z‖) / (ε₂ / 2))
    have hab : 0 ≤ Real.smoothTransition ((r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) - α₁) / (α_s - α₁)) *
        Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) / (α₀' - α₀)) ∧
        Real.smoothTransition ((r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) - α₁) / (α_s - α₁)) *
        Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) / (α₀' - α₀)) ≤ 1 :=
      ⟨mul_nonneg ha0 hb0, by nlinarith⟩
    exact ⟨mul_nonneg hab.1 hc0, by dsimp only [lam2]; nlinarith⟩
  have hΨ₃_c : ContinuousOn Ψ₃ K_φ := by
    have hl2_c : ContinuousOn lam2 r2bTorusUnpackDom :=
      ((Real.smoothTransition.continuous.comp_continuousOn
        (((continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph).sub continuousOn_const).div_const _)).mul
       (Real.smoothTransition.continuous.comp_continuousOn
        ((continuousOn_const.sub (continuousOn_r2bThetaAbsAlphaClamped.comp hph_c hph_sph)).div_const _))).mul
       (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.sub hv_c.norm).div_const _))
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((hth_c.prodMk hph_c).prodMk (continuous_s24cReflX.comp_continuousOn
        ((continuous_r2bVWallPush hε20 hδv20).comp_continuousOn
          (hl2_c.prodMk (continuous_s24cReflX.comp_continuousOn hv_c)))))).mono hKφ_dom
  have hΨ₃_maps : ∀ z ∈ K_φ, Ψ₃ z ∈ K_φ := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
    have hp := (r2bVWallPush_props hε20 hδv20 (hlam2_01 (torusThickMap θ.1 φ.1 v)).1 (hlam2_01 (torusThickMap θ.1 φ.1 v)).2 (s24cReflX v)).1
    rw [s24cReflX_norm] at hp
    exact ⟨((θ, φ), s24cReflX (r2bVWallPush ε₂ δ_v2 (lam2 (torusThickMap θ.1 φ.1 v)) (s24cReflX v))),
      ⟨⟨hθ, hφ⟩, mem_closedBall_zero_iff.mpr (by rw [s24cReflX_norm]; exact hp.trans (max_le hv_le (by linarith)))⟩,
      by dsimp only [Ψ₃]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₃_id : ∀ z ∈ K_φ, z ∉ V₃ → Ψ₃ z = z := by
    intro z hz hnot
    have hzd := hKφ_dom hz
    have hlam0 : lam2 z = 0 := by
      have hor : r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ≤ α₁ ∨
          α₁ ≤ r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ∨
          1 + (7 / 4 : ℝ) * ε₂ ≤ ‖r2bTorusUnpackV z‖ := by
        by_contra h; push Not at h; exact hnot ⟨hzd, h.1, h.2.1, h.2.2⟩
      dsimp only [lam2]
      rcases hor with hg | ha | hv
      · have hz1 : Real.smoothTransition ((r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) - α₁) / (α_s - α₁)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [hz1, zero_mul, zero_mul]
      · have hz2 : Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) / (α₀' - α₀)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [hz2, mul_zero, zero_mul]
      · have hz3 : Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε₂ - ‖r2bTorusUnpackV z‖) / (ε₂ / 2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [hz3, mul_zero]
    dsimp only [Ψ₃]; rw [hlam0, r2bVWallPush_zero, s24cReflX_invol, r2bTorusUnpack_reconstruct hzd]
  obtain ⟨f₄a, hf4a_cont, hf4a_on, hf4a_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKφ_cpt (hKφ_sub_band.trans hKband_UG)
      (hOpen_φ α₁ (1 + (7 / 4 : ℝ) * ε₂))
      (fun z hz => hunpack_φ z hz.1 hz.2.1.le (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) (hKband_inj.mono hKφ_sub_band) hΨ₃_c hΨ₃_maps hΨ₃_id hf4_cont
  have hf4a_bdry : ∀ p ∈ parabLensBdry2D, f₄a p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := fun p hp => by
    rw [hf4a_out p fun ⟨z, hzV, hzeq⟩ => by
      rw [hf4_bdry p hp] at hzeq
      exact hBdry_miss_band p hp ⟨z, hKφ_sub_band (hunpack_φ z hzV.1 hzV.2.1.le (by linarith [hzV.2.2.1]) (by linarith [hzV.2.2.2])), hzeq⟩,
      hf4_bdry p hp]
  have hf4a_avoid : Disjoint (f₄a '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hf4m : f₄ p ∈ G '' K_φ
    · rcases hf4m with ⟨z, hz, hzeq⟩
      rw [hf4a_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · exact Set.disjoint_left.mp hKband_disj ⟨_, hKφ_sub_band (hΨ₃_maps z hz), rfl⟩ (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
        set v' := s24cReflX (r2bVWallPush ε₂ δ_v2 (lam2 (torusThickMap θ.1 φ.1 v)) (s24cReflX v))
        have hv'le : ‖v'‖ ≤ 1 + 2 * ε₂ := by
          dsimp only [v']; rw [s24cReflX_norm]
          have := (r2bVWallPush_props hε20 hδv20 (hlam2_01 (torusThickMap θ.1 φ.1 v)).1 (hlam2_01 (torusThickMap θ.1 φ.1 v)).2 (s24cReflX v)).1
          rw [s24cReflX_norm] at this; exact this.trans (max_le hv_le (by linarith))
        have hΨeq : Ψ₃ (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v' := by
          dsimp only [Ψ₃, v']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
        rw [hΨeq, s24c_v0AllCapBdy_eq_union] at hKb
        rcases hKb with hA_hit | hB_hit
        · by_cases hφ0' : r2bThetaAbsAlphaClamped φ.1 ≤ α₀'
          · have hgv := hδv2_gap ((θ, φ), v) ⟨⟨⟨hθ, hφ0'⟩, hv⟩, ⟨p, hp, hzeq.symm⟩⟩
            have hvne : (s24cReflX v) 0 ≠ r2bVWall ((s24cReflX v) 1) := fun h => by
              change -(v 0) = r2bVWall (v 1) at h
              rw [show v 0 + r2bVWall (v 1) = 0 by linarith, abs_zero] at hgv; linarith
            have hv'ne := (r2bVWallPush_props hε20 hδv20 (hlam2_01 (torusThickMap θ.1 φ.1 v)).1 (hlam2_01 (torusThickMap θ.1 φ.1 v)).2 (s24cReflX v)).2.2.1 hvne
            have hv'54 : ∀ i : Fin 2, |v' i| < 5 / 4 := fun i =>
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' i).trans hv'le).trans_lt (by dsimp only [ε₂]; linarith)
            change G (torusThickMap θ.1 φ.1 v') ∈ s24cKbA Qv at hA_hit
            dsimp only [G] at hA_hit
            rw [(hExt_eq θ φ v' (hQ_gt θ φ (Or.inr (by linarith))) (by dsimp only [ε₂] at hv'le; linarith)).2] at hA_hit
            obtain ⟨_, _, _, hvw'⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
              θ φ (hv'54 0) (hv'54 1)).mp hA_hit
            exact hv'ne (by change -((r2bVWallPush ε₂ δ_v2 (lam2 (torusThickMap θ.1 φ.1 v)) (s24cReflX v)) 0) =
              -r2bVWall ((r2bVWallPush ε₂ δ_v2 (lam2 (torusThickMap θ.1 φ.1 v)) (s24cReflX v)) 1) at hvw'; linarith)
          · push Not at hφ0'
            have hl0 : lam2 (torusThickMap θ.1 φ.1 v) = 0 := by
              dsimp only [lam2]; rw [hu.2.2.2]
              have hz := Real.smoothTransition.zero_of_nonpos (x := (α₀' - r2bThetaAbsAlphaClamped φ.1) / (α₀' - α₀))
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
              rw [hz, mul_zero, zero_mul]
            have hv'eq : v' = v := by dsimp only [v']; rw [hl0, r2bVWallPush_zero, s24cReflX_invol]
            rw [hv'eq] at hA_hit
            exact Set.disjoint_left.mp hf4_avoid ⟨p, hp, rfl⟩ (Or.inr (by
              rw [← hzeq, s24c_v0AllCapBdy_eq_union]; exact Or.inl hA_hit))
        · exact hNot_bB_of_ge θ φ v' hθ (by linarith) (by dsimp only [ε₂] at hv'le; linarith) hB_hit
    · rw [hf4a_out p fun ⟨z, hzV, hzeq⟩ => hf4m ⟨z, hunpack_φ z hzV.1 hzV.2.1.le (by linarith [hzV.2.2.1]) (by linarith [hzV.2.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hf4_avoid ⟨p, hp, rfl⟩ hmem
  have hf4a_clear_θ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + ε / 4 → f₄a p ≠ G (torusThickMap θ.1 φ.1 v) := by
    intro p hp θ φ v hθ hv hEq
    by_cases hf4m : f₄ p ∈ G '' K_φ
    · rcases hf4m with ⟨_, ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩, hz₀eq⟩
      have hv₀_le : ‖v₀‖ ≤ 1 + ε / 4 := (mem_closedBall_zero_iff.mp hv₀).trans (by dsimp only [ε₂]; linarith)
      by_cases hθ₀s : r2bThetaAbsAlphaClamped θ₀.1 < α_s
      · exact hf4_clear_θ p hp θ₀ φ₀ v₀ hθ₀s hv₀_le hz₀eq.symm
      · push Not at hθ₀s
        rw [hf4a_on p _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩ hz₀eq.symm] at hEq
        have hz_in : torusThickMap θ.1 φ.1 v ∈ K_band :=
          ⟨((θ, φ), v), ⟨Or.inl (by linarith), mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
        have hze := hKband_inj (hKφ_sub_band (hΨ₃_maps _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩)) hz_in hEq
        have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
        set v' := s24cReflX (r2bVWallPush ε₂ δ_v2 (lam2 (torusThickMap θ₀.1 φ₀.1 v₀)) (s24cReflX v₀))
        have hv'le : ‖v'‖ ≤ 1 + 2 * ε₂ := by
          dsimp only [v']; rw [s24cReflX_norm]
          have := (r2bVWallPush_props hε20 hδv20 (hlam2_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam2_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 (s24cReflX v₀)).1
          rw [s24cReflX_norm] at this; exact this.trans (max_le (mem_closedBall_zero_iff.mp hv₀) (by linarith))
        have hΨeq : Ψ₃ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
          dsimp only [Ψ₃, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
        rw [hΨeq] at hze
        have hu' := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv'le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
        have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv; linarith [(abs_le.mp this).1])
        have hθeq : θ₀.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
        rw [hθeq] at hθ₀s; linarith
    · rw [hf4a_out p fun ⟨z, hzV, hzeq⟩ => hf4m ⟨z, hunpack_φ z hzV.1 hzV.2.1.le (by linarith [hzV.2.2.1]) (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
      exact hf4_clear_θ p hp θ φ v hθ hv hEq
  have hf4a_clear_α₀ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α₀ → ‖v‖ < 1 + ε₂ → f₄a p ≠ G (torusThickMap θ.1 φ.1 v) := by
    intro p hp θ φ v hφ hv hEq
    by_cases hθs : r2bThetaAbsAlphaClamped θ.1 < α_s
    · exact hf4a_clear_θ p hp θ φ v hθs (by dsimp only [ε₂] at hv; linarith) hEq
    · push Not at hθs
      have hzt : torusThickMap θ.1 φ.1 v ∈ K_φ :=
        ⟨((θ, φ), v), ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      by_cases hf4m : f₄ p ∈ G '' K_φ
      · rcases hf4m with ⟨z₀, hz₀, hz₀eq⟩
        rw [hf4a_on p z₀ hz₀ hz₀eq.symm] at hEq
        have hze := hKband_inj (hKφ_sub_band (hΨ₃_maps z₀ hz₀)) (hKφ_sub_band hzt) hEq
        rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩
        have hv₀_le := mem_closedBall_zero_iff.mp hv₀
        have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
        set v' := s24cReflX (r2bVWallPush ε₂ δ_v2 (lam2 (torusThickMap θ₀.1 φ₀.1 v₀)) (s24cReflX v₀))
        have hv'p := r2bVWallPush_props hε20 hδv20 (hlam2_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam2_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 (s24cReflX v₀)
        rw [s24cReflX_norm] at hv'p
        have hv'_le : ‖v'‖ ≤ 1 + 2 * ε₂ := by dsimp only [v']; rw [s24cReflX_norm]; exact hv'p.1.trans (max_le hv₀_le (by linarith))
        have hΨeq : Ψ₃ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
          dsimp only [Ψ₃, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
        rw [hΨeq] at hze
        have hu' := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv'_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
        have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
        have hθeq : θ₀.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
        have hφeq : φ₀.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
        have hveq : v' = v := by dsimp only [v']; rw [← hu'.2.1, hze, huv.2.1]
        by_cases hv₀R : 1 + ε₂ ≤ ‖v₀‖
        · have hge : 1 + ε₂ ≤ ‖v'‖ := by dsimp only [v']; rw [s24cReflX_norm]; exact hv'p.2.1 hv₀R
          rw [hveq] at hge; linarith
        · push Not at hv₀R
          have hl1 : lam2 (torusThickMap θ₀.1 φ₀.1 v₀) = 1 := by
            dsimp only [lam2]; rw [hu₀.2.2.1, hu₀.2.2.2, hu₀.2.1, hθeq, hφeq]
            rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
                Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
                Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)]; ring
          have hgap := hδv2_gap ((θ₀, φ₀), v₀) ⟨⟨⟨hθ₀, by rw [hφeq]; linarith⟩, hv₀⟩, ⟨p, hp, hz₀eq.symm⟩⟩
          have hgap_r : δ_v2 ≤ |(s24cReflX v₀) 0 - r2bVWall ((s24cReflX v₀) 1)| := by
            change δ_v2 ≤ |-(v₀ 0) - r2bVWall (v₀ 1)|
            rw [show -(v₀ 0) - r2bVWall (v₀ 1) = -(v₀ 0 + r2bVWall (v₀ 1)) by ring, abs_neg]; exact hgap
          have heq_n : ‖v'‖ = 1 + ε₂ := by dsimp only [v']; rw [s24cReflX_norm]; exact hv'p.2.2.2 hl1 hv₀R.le hgap_r
          rw [hveq] at heq_n; linarith
      · rw [hf4a_out p fun ⟨z, hzV, hzeq⟩ => hf4m ⟨z, hunpack_φ z hzV.1 hzV.2.1.le (by linarith [hzV.2.2.1]) (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
        exact hf4m ⟨_, hzt, hEq.symm⟩
  -- Substep 5B: gated `pushAlpha` on `φ` (`f₄a → f₅`)
  let Ψ₄ : Euc4 → Euc4 := fun z =>
    let α' := sub24TwGatedPushAlpha α₀ α_s ε₂ α₁ α_s ‖r2bTorusUnpackV z‖
      (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) (r2bThetaRawAlpha (r2bTorusUnpackPhi z))
    torusThickMap (r2bTorusUnpackTheta z)
      (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0)) (r2bTorusUnpackV z)
  let V₄ : Set Euc4 :=
    {z ∈ r2bTorusUnpackDom | α₁ < r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ∧
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < α_s ∧ ‖r2bTorusUnpackV z‖ < 1 + (3 / 4 : ℝ) * ε₂}
  have hΨ₄_c : ContinuousOn Ψ₄ K_φ := by
    have htr_c : ContinuousOn (fun z : Euc4 =>
        (‖r2bTorusUnpackV z‖, (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z),
          r2bThetaRawAlpha (r2bTorusUnpackPhi z)))) r2bTorusUnpackDom :=
      hv_c.norm.prodMk ((continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph).prodMk (hraw_c.comp_continuousOn hph_c))
    have hpa_c : ContinuousOn (fun z => sub24TwGatedPushAlpha α₀ α_s ε₂ α₁ α_s ‖r2bTorusUnpackV z‖
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) (r2bThetaRawAlpha (r2bTorusUnpackPhi z)))
        r2bTorusUnpackDom := by
      have h := (continuous_sub24TwGatedPushAlpha (α₀ := α₀) (α_s := α_s) (ε_s := ε₂) (g_lo := α₁) (g_hi := α_s)).comp_continuousOn htr_c
      exact h
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((hth_c.prodMk ((swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp hrot_c).comp_continuousOn hpa_c)).prodMk
        hv_c)).mono hKφ_dom
  have hΨ₄_maps : ∀ z ∈ K_φ, Ψ₄ z ∈ K_φ := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
    obtain ⟨_, habs, _⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
    set α' := sub24TwGatedPushAlpha α₀ α_s ε₂ α₁ α_s ‖v‖ (r2bThetaAbsAlphaClamped θ.1) (r2bThetaRawAlpha φ.1)
    have hα'_le : |α'| ≤ α_s := (sub24TwGatedPushAlpha_props hα₀0 hε20 hα₁lt habs).2.1
    let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
      rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    have hφ'a := (r2b_absAlpha_of_rotAnti (θ := φ') (by linarith) (Equiv.apply_symm_apply _ _)).2
    exact ⟨((θ, φ'), v), ⟨⟨hθ, by rw [hφ'a]; exact hα'_le⟩, hv⟩,
      by dsimp only [Ψ₄, φ', α']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₄_id : ∀ z ∈ K_φ, z ∉ V₄ → Ψ₄ z = z := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩ hnot
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
    obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
    have hor : |r2bThetaRawAlpha φ.1| = α_s ∨ r2bThetaAbsAlphaClamped θ.1 ≤ α₁ ∨ 1 + (5 / 8 : ℝ) * ε₂ ≤ ‖v‖ := by
      have hc : r2bThetaAbsAlphaClamped θ.1 ≤ α₁ ∨ α_s ≤ r2bThetaAbsAlphaClamped φ.1 ∨ 1 + (3 / 4 : ℝ) * ε₂ ≤ ‖v‖ := by
        by_contra h; push Not at h
        exact hnot ⟨hu.1, by rw [hu.2.2.1]; exact h.1, by rw [hu.2.2.2]; exact h.2.1, by rw [hu.2.1]; exact h.2.2⟩
      rcases hc with hg | ha | hr
      · exact Or.inr (Or.inl hg)
      · left; have := (r2b_absAlpha_of_rotAnti (by linarith) heq).2; linarith
      · exact Or.inr (Or.inr (by linarith))
    have hpa := (sub24TwGatedPushAlpha_props hα₀0 hε20 hα₁lt habs).2.2.1 hor
    dsimp only [Ψ₄]; rw [hu.2.1, hu.2.2.1, hu.2.2.2, hpa, ← heq, Equiv.symm_apply_apply]
  obtain ⟨f₅, hf5_cont, hf5_on, hf5_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKφ_cpt (hKφ_sub_band.trans hKband_UG)
      (hOpen_φ α_s (1 + (3 / 4 : ℝ) * ε₂))
      (fun z hz => hunpack_φ z hz.1 hz.2.1.le hz.2.2.1.le (by linarith [hz.2.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) (hKband_inj.mono hKφ_sub_band) hΨ₄_c hΨ₄_maps hΨ₄_id hf4a_cont
  -- Final assembly with `ε_w := ε₂ / 2 = ε / 16`!
  refine ⟨α₁, α_s, ε₂ / 2, by linarith, hα₁lt, by linarith, half_pos hε20, by dsimp only [ε₂]; linarith,
    fun θ φ hθ hφ hq v hv => hCollar_nobdy θ φ hθ hφ hq v (by dsimp only [ε₂] at hv; linarith),
    f₅, hf5_cont, ?_, ?_, ?_, ?_⟩
  · -- Boundary fixed:
    intro p hp
    rw [hf5_out p fun ⟨z, hzV, hzeq⟩ => by
      rw [hf4a_bdry p hp] at hzeq
      exact hBdry_miss_band p hp ⟨z, hKφ_sub_band (hunpack_φ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2])), hzeq⟩,
      hf4a_bdry p hp]
  · -- Avoids `K_avoid ∪ v0AllCapBdy Qv`:
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hf4am : f₄a p ∈ G '' K_φ
    · rcases hf4am with ⟨z, hz, hzeq⟩
      rw [hf5_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · exact Set.disjoint_left.mp hKband_disj ⟨_, hKφ_sub_band (hΨ₄_maps z hz), rfl⟩ (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
        obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
        set b := r2bThetaRawAlpha φ.1
        set α' := sub24TwGatedPushAlpha α₀ α_s ε₂ α₁ α_s ‖v‖ (r2bThetaAbsAlphaClamped θ.1) b
        have hpa := sub24TwGatedPushAlpha_props hα₀0 hε20 hα₁lt habs (r := ‖v‖) (g := r2bThetaAbsAlphaClamped θ.1)
        have hα'_le : |α'| ≤ α_s := hpa.2.1
        let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        have hφ'eq : swarmPuncDiskDiffeo2D.toEquiv φ'.1 = rotAngle2D α' torusAntiE0 := Equiv.apply_symm_apply _ _
        have hφ'a : r2bThetaAbsAlphaClamped φ'.1 ≤ α_s := by rw [(r2b_absAlpha_of_rotAnti (by linarith [hα'_le]) hφ'eq).2]; exact hα'_le
        have hΨeq : Ψ₄ (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ'.1 v := by
          dsimp only [Ψ₄, φ', α', b]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
        rw [hΨeq, s24c_v0AllCapBdy_eq_union] at hKb
        rcases hKb with hA_hit | hB_hit
        · have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv_le).trans_lt (by dsimp only [ε₂]; linarith)
          change G (torusThickMap θ.1 φ'.1 v) ∈ s24cKbA Qv at hA_hit
          dsimp only [G] at hA_hit
          rw [(hExt_eq θ φ' v (hQ_gt θ φ' (Or.inr (by linarith))) (by dsimp only [ε₂] at hv_le; linarith)).2] at hA_hit
          obtain ⟨s', hs'b, hφ's, hvw⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
            θ φ' (hv54 0) (hv54 1)).mp hA_hit
          rw [hφ'eq, sub24_tw_pinch_rotAnti (by linarith [hα'_le])] at hφ's
          have hs'abs : |s'| ≤ 1 / 8 := abs_le_of_sq_le_sq
            (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
          have hsq := sub24_tw_mono_pinch_sq hρ0 hρ1 (by linarith) hpa.1 (hpa.2.1.trans (by linarith)) hs'abs hφ's
          refine Set.disjoint_left.mp hf4a_avoid ⟨p, hp, rfl⟩ (Or.inr ?_)
          rw [← hzeq, s24c_v0AllCapBdy_eq_union]; left
          change G (torusThickMap θ.1 φ.1 v) ∈ s24cKbA Qv
          dsimp only [G]; rw [(hExt_eq θ φ v (hQ_gt θ φ (Or.inr (by linarith))) (by dsimp only [ε₂] at hv_le; linarith)).2]
          rw [s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
          exact ⟨swarmNarrowPinchAngle ρ b, by linarith, by rw [heq, sub24_tw_pinch_rotAnti (by linarith)], hvw⟩
        · exact hNot_bB_of_ge θ φ' v hθ (by linarith) (by dsimp only [ε₂] at hv_le; linarith) hB_hit
    · rw [hf5_out p fun ⟨z, hzV, hzeq⟩ => hf4am ⟨z, hunpack_φ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hf4a_avoid ⟨p, hp, rfl⟩ hmem
  · -- Stays in `U_shell`:
    intro p hp
    by_cases hf4am : f₄a p ∈ G '' K_φ
    · rcases hf4am with ⟨z, hz, hzeq⟩
      rw [hf5_on p z hz hzeq.symm]; exact hKband_shell _ ⟨_, hKφ_sub_band (hΨ₄_maps z hz), rfl⟩
    · rw [hf5_out p fun ⟨z, hzV, hzeq⟩ => hf4am ⟨z, hunpack_φ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩]
      by_cases hf4m : f₄ p ∈ G '' K_φ
      · rcases hf4m with ⟨z, hz, hzeq⟩
        rw [hf4a_on p z hz hzeq.symm]; exact hKband_shell _ ⟨_, hKφ_sub_band (hΨ₃_maps z hz), rfl⟩
      · rw [hf4a_out p fun ⟨z, hzV, hzeq⟩ => hf4m ⟨z, hunpack_φ z hzV.1 hzV.2.1.le (by linarith [hzV.2.2.1]) (by linarith [hzV.2.2.2]), hzeq⟩]
        exact hf4_shell p hp
  · -- Clears BOTH `{α_θ < α_s}` AND `{α_φ < α_s}` on `‖v‖ ≤ 1 + ε₂ / 2`:
    have hf5_clear_θ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + ε / 4 → f₅ p ≠ G (torusThickMap θ.1 φ.1 v) := by
      intro p hp θ φ v hθ hv hEq
      by_cases hf4am : f₄a p ∈ G '' K_φ
      · rcases hf4am with ⟨_, ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩, hz₀eq⟩
        have hv₀_le : ‖v₀‖ ≤ 1 + ε / 4 := (mem_closedBall_zero_iff.mp hv₀).trans (by dsimp only [ε₂]; linarith)
        by_cases hθ₀s : r2bThetaAbsAlphaClamped θ₀.1 < α_s
        · exact hf4a_clear_θ p hp θ₀ φ₀ v₀ hθ₀s hv₀_le hz₀eq.symm
        · push Not at hθ₀s
          rw [hf5_on p _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩ hz₀eq.symm] at hEq
          have hz_in : torusThickMap θ.1 φ.1 v ∈ K_band :=
            ⟨((θ, φ), v), ⟨Or.inl (by linarith), mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
          have hze := hKband_inj (hKφ_sub_band (hΨ₄_maps _ ⟨((θ₀, φ₀), v₀), ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩)) hz_in hEq
          have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
          set α' := sub24TwGatedPushAlpha α₀ α_s ε₂ α₁ α_s ‖v₀‖ (r2bThetaAbsAlphaClamped θ₀.1) (r2bThetaRawAlpha φ₀.1)
          let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
            rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
          have hΨeq : Ψ₄ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ'.1 v₀ := by
            dsimp only [Ψ₄, φ', α']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
          rw [hΨeq] at hze
          have hu' := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ') (v := v₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
          have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv; linarith [(abs_le.mp this).1])
          have hθeq : θ₀.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
          rw [hθeq] at hθ₀s; linarith
      · rw [hf5_out p fun ⟨z, hzV, hzeq⟩ => hf4am ⟨z, hunpack_φ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
        exact hf4a_clear_θ p hp θ φ v hθ hv hEq
    intro p hp θ φ v hor hv hEq
    rcases hor with hθ | hφ
    · exact hf5_clear_θ p hp θ φ v hθ (by dsimp only [ε₂] at hv; linarith) hEq
    · by_cases hθs : r2bThetaAbsAlphaClamped θ.1 < α_s
      · exact hf5_clear_θ p hp θ φ v hθs (by dsimp only [ε₂] at hv; linarith) hEq
      · push Not at hθs
        have hzt : torusThickMap θ.1 φ.1 v ∈ K_φ :=
          ⟨((θ, φ), v), ⟨⟨by linarith, hφ.le⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
        by_cases hf4am : f₄a p ∈ G '' K_φ
        · rcases hf4am with ⟨z₀, hz₀, hz₀eq⟩
          rw [hf5_on p z₀ hz₀ hz₀eq.symm] at hEq
          have hze := hKband_inj (hKφ_sub_band (hΨ₄_maps z₀ hz₀)) (hKφ_sub_band hzt) hEq
          rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩
          have hv₀_le := mem_closedBall_zero_iff.mp hv₀
          have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
          obtain ⟨_, habs₀, heq₀⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ₀
          set α' := sub24TwGatedPushAlpha α₀ α_s ε₂ α₁ α_s ‖v₀‖ (r2bThetaAbsAlphaClamped θ₀.1) (r2bThetaRawAlpha φ₀.1)
          let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
            rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
          have hΨeq : Ψ₄ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ'.1 v₀ := by
            dsimp only [Ψ₄, φ', α']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
          rw [hΨeq] at hze
          have hu' := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ') (v := v₀)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
          have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv; dsimp only [ε₂] at this; linarith [(abs_le.mp this).1])
          have hveq : v₀ = v := by rw [← hu'.2.1, hze, huv.2.1]
          have hθeq : θ₀.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
          have hφeq : φ'.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
          have hα₀_le : α₀ ≤ |r2bThetaRawAlpha φ₀.1| := by
            by_contra hlt; push Not at hlt
            have hcl : r2bThetaAbsAlphaClamped φ₀.1 ≤ α₀ := by rw [(r2b_absAlpha_of_rotAnti (by linarith) heq₀).2]; exact hlt.le
            exact hf4a_clear_α₀ p hp θ₀ φ₀ v₀ hcl (by rw [hveq]; linarith) hz₀eq.symm
          have hα'_eq : |α'| = α_s :=
            (sub24TwGatedPushAlpha_props hα₀0 hε20 hα₁lt habs₀).2.2.2 (by rw [hθeq]; exact hθs)
              (by rw [hveq]; exact hv) hα₀_le
          have hφ'c := (r2b_absAlpha_of_rotAnti (θ := φ') (by linarith) (Equiv.apply_symm_apply _ _)).2
          rw [hφeq, hα'_eq] at hφ'c; linarith
        · rw [hf5_out p fun ⟨z, hzV, hzeq⟩ => hf4am ⟨z, hunpack_φ z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
          exact hf4am ⟨_, hzt, hEq.symm⟩

end TwoWallClear

#print axioms sub24_tw_parTorus_clear_bothWalls_capBdy_free

end Poincare4DModern.Core
