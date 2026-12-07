import Poincare4DModern.Outer.BKKPR20_Step1_Close6_Lv1_NudgeModel
import Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerAdaptedFlow5D
import Poincare4DModern.DiffTop.MilnorGradientFlow5D
import Poincare4DModern.DiffTop.GradientFlowAndTrajectoryTubes5D
import Batteries.Tactic.OpenPrivate

/-!
# Close6 Lv2 — the nudged field on the manifold

Given an adapted index-three chart `φ` at a critical point `x` (exact height
`f x + morseQuad 3 5` and exact field `morseGrad2 3` on `closedBall 0 r`), the field
`X' = X + push_φ(β(|A|²) χ(|D|²) • w)` satisfies:

* `chartVec φ X' = morseGrad2 3 + nudge` on `closedBall 0 r`;
* `X' = X` off the compact set `φ.symm '' closedBall 0 r₂` (`r₂ < r`);
* `X'` is gradient-like for `f` with exactly the critical points of `X`
  (`close6Lv_exists_nudged_field`).
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold

open private chartVec_pushforwardChart_gen5d from
  Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerAdaptedFlow5D

/-- Coordinate form of the derivative of the index-three model height. -/
lemma close6Lv_fderiv_morseQuad_three (y v : Euc 5) :
    fderiv ℝ (morseQuad 3 5) y v =
      (-2 * y 0) * v 0 + (-2 * y 1) * v 1 + (-2 * y 2) * v 2 + (2 * y 3) * v 3 + (2 * y 4) * v 4 := by
  have hEq : morseQuad 3 5 = fun z => posNormSq 3 5 z - negNormSq 3 5 z :=
    funext (morseQuad_eq_pos_sub_neg 3 5)
  rw [hEq, ((hasFDerivAt_posNormSq 3 5 y).fun_sub (hasFDerivAt_negNormSq 3 5 y)).fderiv]
  simp [Finset.sum_filter, Fin.sum_univ_five]
  ring

/-- The nudged model pairing is positive off the origin. -/
lemma close6Lv_fderiv_morseQuad_nudged_pos {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ)
    {w : Euc 5} (hw3 : w 3 = 0) (hw4 : w 4 = 0) (hw : ‖w‖ ^ 2 < 4 * c₁)
    {y : Euc 5} (hy : y ≠ 0) :
    0 < fderiv ℝ (morseQuad 3 5) y (morseGrad2 3 y + close6LvNudge h hσ w y) := by
  rw [close6Lv_fderiv_morseQuad_three]
  have hg := close6Lv_morseGrad2_three_apply y
  have h0 : (morseGrad2 3 y + close6LvNudge h hσ w y) 0 = -2 * y 0 + close6LvNudge h hσ w y 0 := by
    rw [PiLp.add_apply, hg]; rfl
  have h1 : (morseGrad2 3 y + close6LvNudge h hσ w y) 1 = -2 * y 1 + close6LvNudge h hσ w y 1 := by
    rw [PiLp.add_apply, hg]; rfl
  have h2 : (morseGrad2 3 y + close6LvNudge h hσ w y) 2 = -2 * y 2 + close6LvNudge h hσ w y 2 := by
    rw [PiLp.add_apply, hg]; rfl
  have h3 : (morseGrad2 3 y + close6LvNudge h hσ w y) 3 = 2 * y 3 + close6LvNudge h hσ w y 3 := by
    rw [PiLp.add_apply, hg]; rfl
  have h4 : (morseGrad2 3 y + close6LvNudge h hσ w y) 4 = 2 * y 4 + close6LvNudge h hσ w y 4 := by
    rw [PiLp.add_apply, hg]; rfl
  rw [h0, h1, h2, h3, h4]
  exact close6Lv_nudged_inner_pos h hσ hw3 hw4 hw hy

/-- The nudge vanishes outside the closed ball of radius `√(c₂ + σ²/2)`. -/
lemma close6Lv_nudge_eq_zero_of_norm {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ) (w : Euc 5)
    {y : Euc 5} (hy : c₂ + σ ^ 2 / 2 ≤ ‖y‖ ^ 2) : close6LvNudge h hσ w y = 0 := by
  have hsplit : ‖y‖ ^ 2 = close6LvD2 y + close6LvA2 y := by
    rw [norm_sq_euc5]; unfold close6LvD2 close6LvA2; ring
  by_cases hA : c₂ ≤ close6LvA2 y
  · exact close6Lv_nudge_eq_zero_of_A2_ge h hσ w hA
  · push Not at hA
    exact close6Lv_nudge_eq_zero_of_D2_ge h hσ w (by linarith)

section Close6LvField

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 5) M]
  [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

/-- **The nudged field.** -/
theorem close6Lv_exists_nudged_field
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    (X : SmoothVectorField 5 M)
    (hXnn : ∀ p, 0 ≤ X.lieDeriv f p)
    (hXpos : ∀ p, 0 < X.lieDeriv f p ↔ ¬ IsCriticalPt 5 f p)
    {x : M} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M)
    (hx0 : φ x = 0) (hxs : x ∈ φ.source)
    {r : ℝ} (hr : 0 < r) (hcb : Metric.closedBall (0 : Euc 5) r ⊆ φ.target)
    (hF : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, f (φ.symm y) = f x + morseQuad 3 5 y)
    (hXm : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, chartVec φ X.toFun y = morseGrad2 3 y)
    {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ)
    (hsupp : c₂ + σ ^ 2 / 2 < (r / 2) ^ 2)
    {w : Euc 5} (hw3 : w 3 = 0) (hw4 : w 4 = 0) (hw : ‖w‖ ^ 2 < 4 * c₁) :
    ∃ X' : SmoothVectorField 5 M,
      (∀ y ∈ Metric.closedBall (0 : Euc 5) r,
        chartVec φ X'.toFun y = morseGrad2 3 y + close6LvNudge h hσ w y) ∧
      (∀ p ∉ φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4), X'.toFun p = X.toFun p) ∧
      IsCompact (φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4)) ∧
      (∀ p ∈ φ.source, close6LvNudge h hσ w (φ p) = 0 → X'.toFun p = X.toFun p) ∧
      (∀ p, 0 ≤ X'.lieDeriv f p) ∧
      (∀ p, 0 < X'.lieDeriv f p ↔ ¬ IsCriticalPt 5 f p) := by
  classical
  have hφsm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas hφ
  have hφssm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hφ
  have hcb34 : Metric.closedBall (0 : Euc 5) (3 * r / 4) ⊆ φ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
  obtain ⟨χ, hχsm, hχI, hχone, hχvan, hKcpt, hKsub⟩ :=
    chartBump φ hφsm (0 : Euc 5) (r₁ := r / 2) (r₂ := 3 * r / 4) (by positivity) (by linarith) hcb34
  let K : Set M := φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4)
  let V : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart φ hφsm hφssm (close6LvNudge h hσ w)
      (close6Lv_contDiff_nudge h hσ w) χ hχsm K hKcpt.isClosed hKsub hχvan
  let X' : SmoothVectorField 5 M := X.add V
  have hVchart : ∀ y ∈ φ.target, chartVec φ V.toFun y = χ (φ.symm y) • close6LvNudge h hσ w y :=
    fun y hy => chartVec_pushforwardChart_gen5d φ hφsm hφssm _ _ χ hχsm K hKcpt.isClosed hKsub
      hχvan hy
  have hVchart' : ∀ y ∈ φ.target, chartVec φ V.toFun y = close6LvNudge h hσ w y := by
    intro y hy
    rw [hVchart y hy]
    by_cases hyb : y ∈ Metric.closedBall (0 : Euc 5) (r / 2)
    · rw [hχone _ ⟨y, hyb, rfl⟩, one_smul]
    · have hlarge : c₂ + σ ^ 2 / 2 ≤ ‖y‖ ^ 2 := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hyb
        nlinarith [norm_nonneg y]
      rw [close6Lv_nudge_eq_zero_of_norm h hσ w hlarge, smul_zero]
  have hVout : ∀ p ∉ K, V.toFun p = 0 := fun p hp =>
    SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hp
  have hX'out : ∀ p ∉ K, X'.toFun p = X.toFun p := by
    intro p hp
    change X.toFun p + V.toFun p = X.toFun p
    rw [hVout p hp, add_zero]
  have hchartAdd : ∀ y ∈ φ.target,
      chartVec φ X'.toFun y = chartVec φ X.toFun y + chartVec φ V.toFun y := by
    intro y _
    simp only [chartVec, X', SmoothVectorField.add, map_add]
  have hX'chart : ∀ y ∈ Metric.closedBall (0 : Euc 5) r,
      chartVec φ X'.toFun y = morseGrad2 3 y + close6LvNudge h hσ w y := by
    intro y hy
    rw [hchartAdd y (hcb hy), hXm y hy, hVchart' y (hcb hy)]
  -- the Lie derivative inside the open ball
  have hlie_in : ∀ y ∈ Metric.ball (0 : Euc 5) r,
      X'.lieDeriv f (φ.symm y) =
        fderiv ℝ (morseQuad 3 5) y (morseGrad2 3 y + close6LvNudge h hσ w y) := by
    intro y hy
    have hyt : y ∈ φ.target := hcb (Metric.ball_subset_closedBall hy)
    rw [X'.lieDeriv_chart hf hφ hyt, hX'chart y (Metric.ball_subset_closedBall hy)]
    have hev : f ∘ φ.symm =ᶠ[𝓝 y] fun z => f x + morseQuad 3 5 z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact hF z (Metric.ball_subset_closedBall hz)
    rw [hev.fderiv_eq, fderiv_const_add]
  have hlieX_in : ∀ y ∈ Metric.ball (0 : Euc 5) r,
      X.lieDeriv f (φ.symm y) = fderiv ℝ (morseQuad 3 5) y (morseGrad2 3 y) := by
    intro y hy
    have hyt : y ∈ φ.target := hcb (Metric.ball_subset_closedBall hy)
    rw [X.lieDeriv_chart hf hφ hyt, hXm y (Metric.ball_subset_closedBall hy)]
    have hev : f ∘ φ.symm =ᶠ[𝓝 y] fun z => f x + morseQuad 3 5 z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact hF z (Metric.ball_subset_closedBall hz)
    rw [hev.fderiv_eq, fderiv_const_add]
  have hlieX'out : ∀ p ∉ K, X'.lieDeriv f p = X.lieDeriv f p := by
    intro p hp
    unfold SmoothVectorField.lieDeriv
    rw [hX'out p hp]
  -- every point of `K` lies in the open ball image
  have hKball : ∀ p ∈ K, ∃ y ∈ Metric.ball (0 : Euc 5) r, p = φ.symm y := by
    rintro p ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    linarith
  have hx_eq : φ.symm 0 = x := by rw [← hx0, φ.left_inv hxs]
  have key : ∀ p, (0 ≤ X'.lieDeriv f p) ∧ (0 < X'.lieDeriv f p ↔ ¬ IsCriticalPt 5 f p) := by
    intro p
    by_cases hpK : p ∈ K
    · obtain ⟨y, hy, rfl⟩ := hKball p hpK
      by_cases hy0 : y = 0
      · subst hy0
        have h0 : X'.lieDeriv f (φ.symm 0) = 0 := by
          rw [hlie_in 0 hy]
          have hz : morseGrad2 3 (0 : Euc 5) + close6LvNudge h hσ w 0 = 0 := by
            have hn : close6LvNudge h hσ w 0 = 0 :=
              close6Lv_nudge_eq_zero_of_A2_le h hσ w (by
                unfold close6LvA2; simp
                have : (0 : ℝ) ≤ c₁ := by
                  have := sq_nonneg ‖w‖; linarith
                exact this)
            rw [hn, add_zero]
            ext i; simp [morseGrad2, morseGradVec]
          rw [hz, map_zero]
        have hX0 : X.lieDeriv f (φ.symm 0) = 0 := by
          rw [hlieX_in 0 hy, fderiv_morseQuad_morseGrad2]; simp
        refine ⟨by rw [h0], ?_⟩
        rw [h0]
        constructor
        · intro hlt; exact absurd hlt (lt_irrefl 0)
        · intro hnc
          have := (hXpos _).mpr hnc
          rw [hX0] at this
          exact absurd this (lt_irrefl 0)
      · have hpos := close6Lv_fderiv_morseQuad_nudged_pos h hσ hw3 hw4 hw hy0
        rw [← hlie_in y hy] at hpos
        have hXp : 0 < X.lieDeriv f (φ.symm y) := by
          rw [hlieX_in y hy, fderiv_morseQuad_morseGrad2]
          have : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          positivity
        exact ⟨hpos.le, ⟨fun _ => (hXpos _).mp hXp, fun _ => hpos⟩⟩
    · rw [hlieX'out p hpK]
      exact ⟨hXnn p, hXpos p⟩
  have hzeroV : ∀ p ∈ φ.source, close6LvNudge h hσ w (φ p) = 0 → X'.toFun p = X.toFun p := by
    intro p hps hn
    change X.toFun p + V.toFun p = X.toFun p
    have hzero_cast : ∀ {w₁ w₂ : M} (e : w₁ = w₂),
        (e ▸ (0 : TangentSpace (𝓘(ℝ, Euc 5)) w₁)) = (0 : TangentSpace (𝓘(ℝ, Euc 5)) w₂) := by
      intro w₁ w₂ e; subst e; rfl
    have h0 : V.toFun p = 0 := by
      unfold V SmoothVectorField.pushforwardChart
      dsimp only
      simp only [hps, ↓reduceDIte, hn]
      erw [map_zero]
      rw [hzero_cast, smul_zero]
    rw [h0, add_zero]
  exact ⟨X', hX'chart, hX'out, hKcpt, hzeroV, fun p => (key p).1, fun p => (key p).2⟩

end Close6LvField

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.close6Lv_exists_nudged_field
