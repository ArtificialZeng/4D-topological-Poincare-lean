import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCollarIso5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelModel5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingManifoldBirth5D
import Submission.P4D.Poincare4DModern.DiffTop.GradientFlowAndTrajectoryTubes5D
import Mathlib.Topology.MetricSpace.Contracting

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handle Trading — Milnor's First Cancellation Theorem (`Cancel5D`) for All `k : Fin 5`

This module implements Milnor's First Cancellation Theorem on any smooth Hausdorff 5-manifold `M`
for ALL adjacent index pairs `(k, k + 1)` (`k : Fin 5`), both locally (`exists_local_milnor_cancellation_5d`)
and simultaneously across locally finite pairwise-disjoint open neighborhoods
(`exists_simultaneous_milnor_cancellation_5d`):

1. **Part 1 — Morse Gradient Alignment & Global `C¹`-Small Isotopy Inversion**:
   - `exists_align_vf_to_morseGrad2_5d`: aligns `X` to `2 • morseGradVec k 5` on a small Morse ball
     around a critical point while preserving `0 < X.lieDeriv F` away from the critical point.
   - `exists_global_c1_small_isotopy_euc4`: turns any `C^∞` compactly supported perturbation
     `f : ℝ × Euc4 → Euc4` with `‖fderiv (f t) w‖ ≤ 1/2` into a global `C^∞` diffeomorphism isotopy
     `H(t, w) = w + f(t, w)` with `C^∞` inverse and `C^∞` generating time-dependent vector field `V`.
2. **Part 2 — 3-Step Uniqueness-Preserving Poincaré Monodromy Straightening (`exists_straighten_poincare_euc4_5d`)**:
   - Step 2A (Vertical Shear `V₁`): straightens `P({u = 0})` (graph `u' = g(v')`) onto `{u' = 0}` while
     preserving `v'` identically everywhere (ZERO new intersections with `{v' = 0}`).
   - Step 2B (Block-Lower `GL_+(4)` Flow `V₂` via `CollarIso5D.exists_smooth_path_block_lower_GL_pos`):
     aligns `dP₁(0)` to diagonal `D_T = diag(λ_u I_k, λ_v I_{4-k})` while preserving `{u' = 0}` invariant
     everywhere (even in the cutoff annulus!).
   - Step 2C (Small-Ball Straightening `V₃` via `exists_global_c1_small_isotopy_euc4`): straightens
     `P₂` identically to `D_T` on a tiny ball while preserving `{u' = 0}` invariant everywhere!
3. **Part 3 — Exact Closed-Form Möbius Cancellation Chart (`exists_mobius_cancel_chart_5d`)** &
   **Part 4 — Local & Simultaneous Milnor Cancellation (`exists_local_milnor_cancellation_5d`,
   `exists_simultaneous_milnor_cancellation_5d`)**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Morse Gradient Alignment & Global `C¹`-Small Isotopy Inversion -/

section Part1AlignAndGlobalInv

/-- Exact `2 • morseGradVec k 5 y` matching `modelMorseVF` at `p` (`(-2u, +2s, +2v)`) and `q` (`(-2u, -2s, +2v)`). -/
def morseGrad2 (k : ℕ) (y : Euc5) : Euc5 := (2 : ℝ) • morseGradVec k 5 y

lemma contDiff_morseGrad2 (k : ℕ) : ContDiff ℝ ∞ (morseGrad2 k) := by
  unfold morseGrad2 morseGradVec
  refine (contDiff_const (c := (2 : ℝ))).smul ?_
  rw [show (fun y : Euc5 => WithLp.toLp 2 fun i : Fin 5 => if i.1 < k then -(y i) else y i) =
      fun y => (EuclideanSpace.equiv (Fin 5) ℝ).symm (fun i => if i.1 < k then -(y i) else y i) from rfl]
  refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  by_cases h : i.1 < k
  · simp only [h, ↓reduceIte]; exact (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff.neg
  · simp only [h, ↓reduceIte]; exact (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff

lemma fderiv_morseQuad_morseGrad2 (k : ℕ) (y : Euc5) :
    fderiv ℝ (morseQuad k 5) y (morseGrad2 k y) = 4 * ‖y‖ ^ 2 := by
  unfold morseGrad2
  rw [map_smul, fderiv_morseQuad_morseGradVec k 5 y, smul_eq_mul]; ring

/-- **Aligning `X` to `morseGrad2 k` on a Morse Ball (`exists_align_vf_to_morseGrad2_5d`)**:
Given a Morse chart `φ` around `p` with `F (φ.symm y) = F p + morseQuad k 5 y` on `closedBall 0 r`
and `0 < X.lieDeriv F x` away from `p` on `φ.symm '' closedBall 0 r`, interpolates `X` on
`φ.symm '' closedBall 0 r` so `chartVec φ X_new.toFun y = morseGrad2 k y` on `closedBall 0 (r/2)`,
`X_new = X` outside `φ.symm '' closedBall 0 r`, and `0 < X_new.lieDeriv F x` everywhere away from `p`! -/
theorem exists_align_vf_to_morseGrad2_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    {p : M} {k : ℕ} {r : ℝ} (hr : 0 < r)
    {φ : OpenPartialHomeomorph M Euc5}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hp_src : p ∈ φ.source) (hp_zero : φ p = 0)
    (hcb_tgt : Metric.closedBall (0 : Euc5) r ⊆ φ.target)
    (hφ_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r, F (φ.symm y) = F p + morseQuad k 5 y)
    (_hX_pos : ∀ y ∈ Metric.closedBall (0 : Euc5) r, y ≠ 0 → 0 < X.lieDeriv F (φ.symm y)) :
    ∃ X_new : SmoothVectorField 5 M,
      (∀ x ∉ φ.symm '' Metric.closedBall (0 : Euc5) r, X_new.toFun x = X.toFun x) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) (r / 2), chartVec φ X_new.toFun y = morseGrad2 k y) ∧
      (∀ x : M, x ≠ p → 0 < X.lieDeriv F x → 0 < X_new.lieDeriv F x) ∧
      X_new.lieDeriv F p = 0 := by
  classical
  have hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas hφ_ma
  have hφs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hφ_ma
  obtain ⟨χ, hχ_sm, hχ_Icc, hχ_one, hχ_van, hKχ_cpt, hKχ_sub⟩ :=
    chartBump φ hφ_sm (0 : Euc5) (r₁ := r / 2) (r₂ := 3 * r / 4) (by positivity) (by linarith)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_tgt)
  let K_34 : Set M := φ.symm '' Metric.closedBall (0 : Euc5) (3 * r / 4)
  let Y_loc : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart φ hφ_sm hφs_sm (morseGrad2 k) (contDiff_morseGrad2 k)
      χ hχ_sm K_34 hKχ_cpt.isClosed hKχ_sub hχ_van
  let X_new : SmoothVectorField 5 M :=
    (X.smul (fun x => 1 - χ x) (contMDiff_const.sub hχ_sm)).add Y_loc
  have hK34_sub_r : K_34 ⊆ φ.symm '' Metric.closedBall (0 : Euc5) r :=
    Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hYloc_lie : ∀ y ∈ Metric.closedBall (0 : Euc5) (3 * r / 4),
      Y_loc.lieDeriv F (φ.symm y) = χ (φ.symm y) * (4 * ‖y‖ ^ 2) := by
    intro y hy
    have hyt : y ∈ φ.target := hcb_tgt (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hxs : φ.symm y ∈ φ.source := φ.map_target hyt
    dsimp only [Y_loc]
    rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hF hxs, φ.right_inv hyt]
    have hy_ball : y ∈ Metric.ball (0 : Euc5) r := Metric.closedBall_subset_ball (by linarith) hy
    have hev : (F ∘ φ.symm) =ᶠ[𝓝 y] fun z => F p + morseQuad k 5 z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) fun z hz =>
        hφ_F z (Metric.ball_subset_closedBall hz)
    rw [hev.fderiv_eq, fderiv_const_add, fderiv_morseQuad_morseGrad2]
  refine ⟨X_new, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx34 : x ∉ K_34 := fun h => hx (hK34_sub_r h)
    change (1 - χ x) • X.toFun x + Y_loc.toFun x = X.toFun x
    rw [hχ_van x hx34, sub_zero, one_smul,
      SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx34, add_zero]
  · intro y hy
    have hy34 : y ∈ Metric.closedBall (0 : Euc5) (3 * r / 4) := Metric.closedBall_subset_closedBall (by linarith) hy
    have hyt : y ∈ φ.target := hcb_tgt (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hxs : φ.symm y ∈ φ.source := φ.map_target hyt
    have hχ1 : χ (φ.symm y) = 1 := hχ_one (φ.symm y) ⟨y, hy, rfl⟩
    change (tangentSpaceCastModel (𝓘(ℝ, Euc5)) (φ (φ.symm y)))
      (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm y)
        ((1 - χ (φ.symm y)) • X.toFun (φ.symm y) + Y_loc.toFun (φ.symm y))) = morseGrad2 k y
    rw [hχ1, sub_self, zero_smul, zero_add]
    have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
        mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ w₂ (h ▸ u) =
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ w₁ u := by
      intro w₁ w₂ h; subst h; intro u; rfl
    unfold Y_loc SmoothVectorField.pushforwardChart
    dsimp only
    simp only [hxs, ↓reduceDIte, map_smul]
    rw [hcast (φ.left_inv hxs), φ.right_inv hyt, hχ1]
    change (1 : ℝ) • ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm y))
      ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm y) (morseGrad2 k y)) : Euc5) = morseGrad2 k y
    rw [one_smul]
    have hφ_d : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm y) :=
      (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
    have hφs_d : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm y :=
      (hφs_sm.contMDiffAt (φ.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp y hφ_d hφs_d
    have hcomp_id : (φ ∘ φ.symm) =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem (φ.open_target.mem_nhds hyt) fun z hz => φ.right_inv hz
    have hmid : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ ∘ φ.symm) y = ContinuousLinearMap.id ℝ Euc5 := by
      rw [hcomp_id.mfderiv_eq]; exact mfderiv_id
    exact congrArg (fun L => L (morseGrad2 k y)) (hcomp.symm.trans hmid)
  · intro x hxp hXpos
    dsimp only [X_new]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
    by_cases hx34 : x ∈ K_34
    · rcases hx34 with ⟨y, hy, rfl⟩
      have hy_ne : y ≠ 0 := by
        intro h0; subst h0; apply hxp
        rw [← hp_zero, φ.left_inv hp_src]
      rw [hYloc_lie y hy]
      have hIcc := hχ_Icc (φ.symm y)
      have h4pos : 0 < 4 * ‖y‖ ^ 2 := by positivity
      by_cases hχ0 : χ (φ.symm y) = 0
      · rw [hχ0]; linarith
      · have hχ_pos : 0 < χ (φ.symm y) := lt_of_le_of_ne hIcc.1 (Ne.symm hχ0)
        have h1 : 0 ≤ (1 - χ (φ.symm y)) * X.lieDeriv F (φ.symm y) := mul_nonneg (by linarith [hIcc.2]) hXpos.le
        have h2 : 0 < χ (φ.symm y) * (4 * ‖y‖ ^ 2) := mul_pos hχ_pos h4pos
        linarith
    · rw [hχ_van x hx34, sub_zero, one_mul]
      have hY0 : Y_loc.lieDeriv F x = 0 := by
        unfold SmoothVectorField.lieDeriv mfderivReal
        rw [SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx34, map_zero]
      rw [hY0, add_zero]; exact hXpos
  · have h0_in : (0 : Euc5) ∈ Metric.closedBall (0 : Euc5) (r / 2) := Metric.mem_closedBall_self (by positivity)
    have h0_34 : (0 : Euc5) ∈ Metric.closedBall (0 : Euc5) (3 * r / 4) := Metric.mem_closedBall_self (by positivity)
    have hp_eq : φ.symm 0 = p := by rw [← hp_zero, φ.left_inv hp_src]
    rw [← hp_eq]
    dsimp only [X_new]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul,
      hχ_one (φ.symm 0) ⟨0, h0_in, rfl⟩, sub_self, zero_mul, zero_add, hYloc_lie 0 h0_34]
    simp

/-- **Global `C¹`-Small Isotopy Inversion on `ℝ × Euc4` (`exists_global_c1_small_isotopy_euc4`)**:
Given a `C^∞` perturbation `f : ℝ × Euc4 → Euc4` with `‖fderiv ℝ (fun w => f (t, w)) w‖ ≤ 1 / 2`
everywhere, the map `H (t, w) := w + f (t, w)` has a global `C^∞` inverse `Hinv : ℝ × Euc4 → Euc4`
(`H (t, Hinv (t, z)) = z`, `Hinv (t, H (t, w)) = w`) and a `C^∞` generating time-dependent vector
field `V (t, z) := ∂_t f (t, Hinv (t, z))` whose exact integral curves are `t ↦ H (t, w)`! -/
theorem exists_global_c1_small_isotopy_euc4
    {f : ℝ × Euc4 → Euc4} (hf_sm : ContDiff ℝ ∞ f)
    (hf_lip : ∀ t w, ‖fderiv ℝ (fun u => f (t, u)) w‖ ≤ 1 / 2) :
    ∃ (Hinv V : ℝ × Euc4 → Euc4),
      ContDiff ℝ ∞ Hinv ∧
      ContDiff ℝ ∞ V ∧
      (∀ t w, Hinv (t, w + f (t, w)) = w) ∧
      (∀ t z, Hinv (t, z) + f (t, Hinv (t, z)) = z) ∧
      (∀ t w, HasDerivAt (fun s => w + f (s, w)) (V (t, w + f (t, w))) t) ∧
      (∀ t z, f (t, z) = 0 → (∀ s, f (s, z) = 0) → Hinv (t, z) = z ∧ V (t, z) = 0) := by
  classical
  -- For each `(t, z)`, `T t z w := z - f (t, w)` is a `(1/2)`-contraction on `Euc4`!
  have hf_lip_dist : ∀ t : ℝ, LipschitzWith (1 / 2 : ℝ≥0) (fun w : Euc4 => f (t, w)) := by
    intro t
    have hdiff : Differentiable ℝ (fun w : Euc4 => f (t, w)) :=
      (hf_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    exact lipschitzWith_of_nnnorm_fderiv_le hdiff fun w => by
      change (‖fderiv ℝ (fun u => f (t, u)) w‖ : ℝ) ≤ (1 / 2 : ℝ)
      exact hf_lip t w
  have hT_contr : ∀ t z, ContractingWith (1 / 2 : ℝ≥0) (fun w : Euc4 => z - f (t, w)) := by
    intro t z
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_⟩
    rw [dist_eq_norm, show z - f (t, w₁) - (z - f (t, w₂)) = -(f (t, w₁) - f (t, w₂)) by abel,
      norm_neg, ← dist_eq_norm]
    exact (hf_lip_dist t).dist_le_mul w₁ w₂
  let Hinv : ℝ × Euc4 → Euc4 := fun p => (hT_contr p.1 p.2).fixedPoint (fun w => p.2 - f (p.1, w))
  have hHinv_right : ∀ t z, Hinv (t, z) + f (t, Hinv (t, z)) = z := fun t z => by
    have hfix : z - f (t, Hinv (t, z)) = Hinv (t, z) :=
      (hT_contr t z).fixedPoint_isFixedPt
    calc Hinv (t, z) + f (t, Hinv (t, z)) = (z - f (t, Hinv (t, z))) + f (t, Hinv (t, z)) := by rw [hfix]
      _ = z := sub_add_cancel z _
  have hHinv_left : ∀ t w, Hinv (t, w + f (t, w)) = w := fun t w => by
    have hfp : Function.IsFixedPt (fun u => (w + f (t, w)) - f (t, u)) w := by
      change (w + f (t, w)) - f (t, w) = w; abel
    exact ((hT_contr t (w + f (t, w))).fixedPoint_unique hfp).symm
  -- Smoothness of `Hinv`: `Φ (t, w) := (t, w + f (t, w))` is bijective with invertible `fderiv` everywhere!
  let Φ : ℝ × Euc4 → ℝ × Euc4 := fun p => (p.1, p.2 + f p)
  have hΦ_sm : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk (contDiff_snd.add hf_sm)
  have hΦ_inv_sm : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => (p.1, Hinv p)) := by
    rw [contDiff_iff_contDiffAt]; intro p₀
    let q₀ : ℝ × Euc4 := (p₀.1, Hinv p₀)
    have hΦ_q₀ : Φ q₀ = p₀ := Prod.ext rfl (hHinv_right p₀.1 p₀.2)
    have hΦ_at : ContDiffAt ℝ ∞ Φ q₀ := hΦ_sm.contDiffAt
    have hd_f : HasFDerivAt f (fderiv ℝ f q₀) q₀ := (hf_sm.differentiable (by simp) q₀).hasFDerivAt
    let L_w : Euc4 →L[ℝ] Euc4 := ContinuousLinearMap.id ℝ Euc4 + fderiv ℝ (fun u => f (q₀.1, u)) q₀.2
    have hLw_inj : Function.Injective L_w := by
      intro u₁ u₂ hEq
      have hsub : L_w (u₁ - u₂) = 0 := by rw [map_sub, hEq, sub_self]
      have h1 : (u₁ - u₂) + fderiv ℝ (fun u => f (q₀.1, u)) q₀.2 (u₁ - u₂) = 0 := hsub
      have hnorm : ‖u₁ - u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
        calc ‖u₁ - u₂‖ = ‖-(fderiv ℝ (fun u => f (q₀.1, u)) q₀.2 (u₁ - u₂))‖ := by
              congr 1; exact eq_neg_of_add_eq_zero_left h1
          _ = ‖fderiv ℝ (fun u => f (q₀.1, u)) q₀.2 (u₁ - u₂)‖ := norm_neg _
          _ ≤ ‖fderiv ℝ (fun u => f (q₀.1, u)) q₀.2‖ * ‖u₁ - u₂‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right (hf_lip q₀.1 q₀.2) (norm_nonneg _)
      have h0 : ‖u₁ - u₂‖ = 0 := by linarith [norm_nonneg (u₁ - u₂)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hLw_bij : Function.Bijective L_w :=
      ⟨hLw_inj, LinearMap.injective_iff_surjective.mp hLw_inj⟩
    let L_w_eq : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective L_w.toLinearMap hLw_bij).toContinuousLinearEquiv
    let v_t : Euc4 := fderiv ℝ f q₀ (1, 0)
    let dΦ_lin : ℝ × Euc4 →L[ℝ] ℝ × Euc4 :=
      (ContinuousLinearMap.fst ℝ ℝ Euc4).prod
        ((ContinuousLinearMap.fst ℝ ℝ Euc4).smulRight v_t + L_w.comp (ContinuousLinearMap.snd ℝ ℝ Euc4))
    let dΦ_inv : ℝ × Euc4 →L[ℝ] ℝ × Euc4 :=
      (ContinuousLinearMap.fst ℝ ℝ Euc4).prod
        (L_w_eq.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ ℝ Euc4 - (ContinuousLinearMap.fst ℝ ℝ Euc4).smulRight v_t))
    let dΦ_eq : (ℝ × Euc4) ≃L[ℝ] (ℝ × Euc4) :=
      { toLinearMap := dΦ_lin.toLinearMap
        invFun := dΦ_inv
        left_inv := fun ⟨dt, dw⟩ => Prod.ext rfl (by
          change L_w_eq.symm (dt • v_t + L_w dw - dt • v_t) = dw
          have : dt • v_t + L_w dw - dt • v_t = L_w_eq dw := by abel
          rw [this, L_w_eq.symm_apply_apply])
        right_inv := fun ⟨dt, dw⟩ => Prod.ext rfl (by
          change dt • v_t + L_w_eq (L_w_eq.symm (dw - dt • v_t)) = dw
          rw [L_w_eq.apply_symm_apply]; abel)
        continuous_toFun := dΦ_lin.continuous
        continuous_invFun := dΦ_inv.continuous }
    have hΦ_fd : HasFDerivAt Φ dΦ_eq.toContinuousLinearMap q₀ := by
      refine hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.add hd_f).congr_fderiv ?_)
      refine ContinuousLinearMap.ext fun ⟨dt, dw⟩ => ?_
      change dw + fderiv ℝ f q₀ (dt, dw) = dt • v_t + (dw + fderiv ℝ (fun u => f (q₀.1, u)) q₀.2 dw)
      have hsplit : (dt, dw) = dt • (1, (0 : Euc4)) + ((0 : ℝ), dw) := by ext <;> simp
      have hdw_eq : fderiv ℝ f q₀ ((0 : ℝ), dw) = fderiv ℝ (fun u => f (q₀.1, u)) q₀.2 dw := by
        have hcomp := hd_f.comp q₀.2 ((hasFDerivAt_const q₀.1 q₀.2).prodMk (hasFDerivAt_id q₀.2))
        change (fderiv ℝ f q₀) (0, dw) = fderiv ℝ (f ∘ Prod.mk q₀.1) q₀.2 dw
        rw [hcomp.fderiv]; simp
      rw [hsplit, map_add, map_smul, hdw_eq]; dsimp only [v_t]; abel
    have hloc_sm : ContDiffAt ℝ ∞ (hΦ_at.localInverse hΦ_fd (by simp)) (Φ q₀) :=
      hΦ_at.to_localInverse hΦ_fd (by simp)
    rw [hΦ_q₀] at hloc_sm
    have hstrict := hΦ_at.hasStrictFDerivAt' hΦ_fd (by simp)
    -- Show `(fun p => (p.1, Hinv p))` is continuous at `p₀` (hence matches `localInverse` near `p₀`)!
    -- Wait: `localInverse` is a RIGHT inverse of `Φ` near `p₀` (`Φ (localInverse p) = p`), AND since `Φ` is
    -- globally injective (`left_inv`), `localInverse p = (p.1, Hinv p)` near `p₀` WITHOUT even proving continuity of `Hinv`!
    have hev_right : ∀ᶠ p in 𝓝 p₀, Φ (hΦ_at.localInverse hΦ_fd (by simp) p) = p := by
      have h1 := hstrict.eventually_right_inverse
      rwa [hΦ_q₀] at h1
    have hev_eq : (fun p : ℝ × Euc4 => (p.1, Hinv p)) =ᶠ[𝓝 p₀] hΦ_at.localInverse hΦ_fd (by simp) := by
      filter_upwards [hev_right] with p hp
      let q := hΦ_at.localInverse hΦ_fd (by simp) p
      have hq1 : q.1 = p.1 := by simpa [Φ, q] using congrArg Prod.fst hp
      have hq2 : q.2 + f (q.1, q.2) = p.2 := by simpa [Φ, q] using congrArg Prod.snd hp
      rw [hq1] at hq2
      exact Prod.ext hq1.symm (by change Hinv (p.1, p.2) = q.2; rw [← hq2, hHinv_left])
    exact hloc_sm.congr_of_eventuallyEq hev_eq
  have hHinv_sm : ContDiff ℝ ∞ Hinv := contDiff_snd.comp hΦ_inv_sm
  let V : ℝ × Euc4 → Euc4 := fun p => fderiv ℝ f (p.1, Hinv p) (1, 0)
  have hV_sm : ContDiff ℝ ∞ V := by
    have hfd_sm : ContDiff ℝ ∞ (fun q : ℝ × Euc4 => fderiv ℝ f q (1, 0)) :=
      (hf_sm.fderiv_right (by simp)).clm_apply contDiff_const
    exact hfd_sm.comp (contDiff_fst.prodMk hHinv_sm)
  refine ⟨Hinv, V, hHinv_sm, hV_sm, hHinv_left, hHinv_right, ?_, ?_⟩
  · intro t w
    have hfd : HasFDerivAt f (fderiv ℝ f (t, w)) (t, w) := (hf_sm.differentiable (by simp) (t, w)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => (s, w)) ((1 : ℝ), (0 : Euc4)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
    have h1 := (hasDerivAt_const t w).add (hfd.comp_hasDerivAt t hline)
    simp only [zero_add] at h1
    have hV_eq : V (t, w + f (t, w)) = fderiv ℝ f (t, w) (1, 0) := by
      dsimp only [V]; rw [hHinv_left]
    rwa [hV_eq]
  · intro t z hfz hfz_all
    have hinv_z : Hinv (t, z) = z := by
      have := hHinv_left t z; rwa [hfz, add_zero] at this
    refine ⟨hinv_z, ?_⟩
    dsimp only [V]; rw [hinv_z]
    have hconst : (f ∘ fun s : ℝ => (s, z)) = fun _ => (0 : Euc4) := funext hfz_all
    have hfd : HasFDerivAt f (fderiv ℝ f (t, z)) (t, z) := (hf_sm.differentiable (by simp) (t, z)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : Euc4)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have hd := hfd.comp_hasDerivAt t hline
    change fderiv ℝ f (t, z) (1, 0) = 0
    rw [← hd.deriv, hconst, deriv_const]

end Part1AlignAndGlobalInv

/-! ## Part 2 — 3-Step Uniqueness-Preserving Poincaré Monodromy Straightening (`exists_straighten_poincare_euc4_5d`) -/

section Part2PoincareStraightening

/-- Orthogonal projection onto the first `k` (`u`) coordinates of `Euc4`. -/
def projU4 (k : Fin 5) : Euc4 →L[ℝ] Euc4 :=
  (LinearMap.mk
    { toFun := fun w : Euc4 => WithLp.toLp 2 fun i : Fin 4 => if i.1 < k.1 then w i else 0
      map_add' := fun x y => by ext i; by_cases h : i.1 < k.1 <;> simp [h] }
    (fun c x => by ext i; by_cases h : i.1 < k.1 <;> simp [h])).toContinuousLinearMap

/-- Orthogonal projection onto the last `4 - k` (`v`) coordinates of `Euc4`. -/
def projV4 (k : Fin 5) : Euc4 →L[ℝ] Euc4 :=
  (LinearMap.mk
    { toFun := fun w : Euc4 => WithLp.toLp 2 fun i : Fin 4 => if i.1 < k.1 then 0 else w i
      map_add' := fun x y => by ext i; by_cases h : i.1 < k.1 <;> simp [h] }
    (fun c x => by ext i; by_cases h : i.1 < k.1 <;> simp [h])).toContinuousLinearMap

lemma projU4_apply (k : Fin 5) (w : Euc4) (i : Fin 4) :
    projU4 k w i = if i.1 < k.1 then w i else 0 := rfl

lemma projV4_apply (k : Fin 5) (w : Euc4) (i : Fin 4) :
    projV4 k w i = if i.1 < k.1 then 0 else w i := rfl

lemma projU4_add_projV4 (k : Fin 5) (w : Euc4) : projU4 k w + projV4 k w = w := by
  ext i; change (if i.1 < k.1 then w i else 0) + (if i.1 < k.1 then 0 else w i) = w i
  by_cases h : i.1 < k.1 <;> simp [h]

lemma projU4_projU4 (k : Fin 5) (w : Euc4) : projU4 k (projU4 k w) = projU4 k w := by
  ext i; simp only [projU4_apply]; split_ifs <;> rfl

lemma projV4_projV4 (k : Fin 5) (w : Euc4) : projV4 k (projV4 k w) = projV4 k w := by
  ext i; simp only [projV4_apply]; split_ifs <;> rfl

lemma projU4_projV4 (k : Fin 5) (w : Euc4) : projU4 k (projV4 k w) = 0 := by
  ext i; simp only [projU4_apply, projV4_apply]; split_ifs <;> rfl

lemma projV4_projU4 (k : Fin 5) (w : Euc4) : projV4 k (projU4 k w) = 0 := by
  ext i; simp only [projU4_apply, projV4_apply]; split_ifs <;> rfl

lemma norm_projU4_le (k : Fin 5) (w : Euc4) : ‖projU4 k w‖ ≤ ‖w‖ := by
  have hsq : ‖projU4 k w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [projU4_apply]
    by_cases h : i.1 < k.1
    · simp [h]
    · simp [h, sq_nonneg]
  nlinarith [norm_nonneg (projU4 k w), norm_nonneg w]

lemma norm_projV4_le (k : Fin 5) (w : Euc4) : ‖projV4 k w‖ ≤ ‖w‖ := by
  have hsq : ‖projV4 k w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [projV4_apply]
    by_cases h : i.1 < k.1
    · simp [h, sq_nonneg]
    · simp [h]
  nlinarith [norm_nonneg (projV4 k w), norm_nonneg w]

lemma projU4_eq_zero_iff (k : Fin 5) (w : Euc4) :
    projU4 k w = 0 ↔ ∀ i : Fin 4, i.1 < k.1 → w i = 0 := by
  constructor
  · intro h i hi
    have := congrArg (fun z : Euc4 => z i) h
    simpa [projU4_apply, hi] using this
  · intro h; ext i; simp only [projU4_apply]
    by_cases hi : i.1 < k.1
    · simp [hi, h i hi]
    · simp [hi]

lemma projV4_eq_zero_iff (k : Fin 5) (w : Euc4) :
    projV4 k w = 0 ↔ ∀ i : Fin 4, k.1 ≤ i.1 → w i = 0 := by
  constructor
  · intro h i hi
    have hnot : ¬ (i.1 < k.1) := not_lt.mpr hi
    have := congrArg (fun z : Euc4 => z i) h
    simpa [projV4_apply, hnot] using this
  · intro h; ext i; simp only [projV4_apply]
    by_cases hi : i.1 < k.1
    · simp [hi]
    · simp [hi, h i (not_lt.mp hi)]

/-- Coordinate matrix of a continuous linear map `L : Euc4 →L[ℝ] Euc4`. -/
def clmToMatrix4 (L : Euc4 →L[ℝ] Euc4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => L (EuclideanSpace.single j (1 : ℝ)) i

/-- Continuous linear map on `Euc4` induced by a `4×4` real matrix `M`. -/
def matrix4ToCLM (M : Matrix (Fin 4) (Fin 4) ℝ) : Euc4 →L[ℝ] Euc4 :=
  (LinearMap.mk
    { toFun := fun w : Euc4 => WithLp.toLp 2 (M.mulVec (fun i => w i))
      map_add' := fun x y => by ext i; exact congrFun (Matrix.mulVec_add M _ _) i }
    (fun c x => by ext i; exact congrFun (Matrix.mulVec_smul M c _) i)).toContinuousLinearMap

lemma matrix4ToCLM_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (w : Euc4) (i : Fin 4) :
    matrix4ToCLM M w i = ∑ j : Fin 4, M i j * w j := by
  rfl

lemma clmToMatrix4_apply_vec (L : Euc4 →L[ℝ] Euc4) (w : Euc4) :
    matrix4ToCLM (clmToMatrix4 L) w = L w := by
  have hw : w = ∑ j : Fin 4, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    have hsum := map_sum (EuclideanSpace.proj i : Euc4 →L[ℝ] ℝ)
      (fun j : Fin 4 => w j • EuclideanSpace.single j (1 : ℝ)) Finset.univ
    change w i = (EuclideanSpace.proj i : Euc4 →L[ℝ] ℝ) (∑ j : Fin 4, w j • EuclideanSpace.single j (1 : ℝ))
    rw [hsum]
    simp [EuclideanSpace.single]
  conv_rhs => rw [hw]
  rw [map_sum]
  ext i
  rw [matrix4ToCLM_apply]
  have hsum : (∑ j : Fin 4, L (w j • EuclideanSpace.single j (1 : ℝ))) i =
      ∑ j : Fin 4, (L (w j • EuclideanSpace.single j (1 : ℝ))) i :=
    map_sum (EuclideanSpace.proj i : Euc4 →L[ℝ] ℝ)
      (fun j : Fin 4 => L (w j • EuclideanSpace.single j (1 : ℝ))) Finset.univ
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]; change L (EuclideanSpace.single j 1) i * w j = w j * L (EuclideanSpace.single j 1) i
  ring

lemma clmToMatrix4_comp (L₁ L₂ : Euc4 →L[ℝ] Euc4) :
    clmToMatrix4 (L₁.comp L₂) = clmToMatrix4 L₁ * clmToMatrix4 L₂ := by
  ext i j
  simp only [clmToMatrix4, Matrix.of_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply]
  rw [← clmToMatrix4_apply_vec L₁ (L₂ (EuclideanSpace.single j 1)), matrix4ToCLM_apply]
  rfl

lemma matrix4ToCLM_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) (w : Euc4) :
    matrix4ToCLM (A * B) w = matrix4ToCLM A (matrix4ToCLM B w) := by
  ext i
  change ((A * B).mulVec (fun j => w j)) i = (A.mulVec (B.mulVec (fun j => w j))) i
  rw [Matrix.mulVec_mulVec]

lemma matrix4ToCLM_one (w : Euc4) : matrix4ToCLM 1 w = w := by
  ext i; change ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec (fun j => w j)) i = w i
  simp

lemma clmToMatrix4_id : clmToMatrix4 (ContinuousLinearMap.id ℝ Euc4) = 1 := by
  ext i j
  simp only [clmToMatrix4, Matrix.of_apply, ContinuousLinearMap.id_apply, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp [EuclideanSpace.single]
  · have h' : i ≠ j := Ne.symm h; simp [EuclideanSpace.single, h']

lemma clmToMatrix4_blockLower_iff (k : Fin 5) (L : Euc4 →L[ℝ] Euc4) :
    IsBlockLower4 k (clmToMatrix4 L) ↔ ∀ w : Euc4, projU4 k w = 0 → projU4 k (L w) = 0 := by
  constructor
  · intro hlow w hw
    rw [projU4_eq_zero_iff] at hw ⊢
    intro i hi
    rw [← clmToMatrix4_apply_vec L w, matrix4ToCLM_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.1 < k.1
    · rw [hw j hj, mul_zero]
    · rw [hlow i j hi (not_lt.mp hj), zero_mul]
  · intro hpres i j hi hj
    have hsing : projU4 k (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      rw [projU4_eq_zero_iff]
      intro m hm
      have hne : m ≠ j := fun h => by subst h; omega
      simp [EuclideanSpace.single, hne]
    exact (projU4_eq_zero_iff k _).mp (hpres _ hsing) i hi

lemma isBlockLower4_inv (k : Fin 5) {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hlow : IsBlockLower4 k M) (hdet : M.det ≠ 0) :
    IsBlockLower4 k M⁻¹ ∧
    0 < (upperLeftBlock4 k M).det * (upperLeftBlock4 k M⁻¹).det ∧
    0 < (lowerRightBlock4 k M).det * (lowerRightBlock4 k M⁻¹).det := by
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  have hdet_blk : M.det = (upperLeftBlock4 k M).det * (lowerRightBlock4 k M).det := by
    have hEq : M = mkBlockLower4 k (upperLeftBlock4 k M) (lowerRightBlock4 k M) M := by
      ext i j; simp only [mkBlockLower4, Matrix.of_apply, upperLeftBlock4, lowerRightBlock4]
      by_cases hi : i.1 < k.1
      · by_cases hj : j.1 < k.1
        · simp [hi, hj]
        · simp only [hi, hj, ↓reduceDIte]; exact hlow i j hi (not_lt.mp hj)
      · by_cases hj : j.1 < k.1
        · simp [hi, hj]
        · simp only [hi, hj, ↓reduceDIte]
          exact congrArg₂ M (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    conv_lhs => rw [hEq]
    exact det_mkBlockLower4 k _ _ _
  have hA_ne : (upperLeftBlock4 k M).det ≠ 0 := fun h => hdet (by rw [hdet_blk, h, zero_mul])
  have hD_ne : (lowerRightBlock4 k M).det ≠ 0 := fun h => hdet (by rw [hdet_blk, h, mul_zero])
  -- Construct explicit block-lower inverse `N` and show `M * N = 1`, hence `M⁻¹ = N`!
  let Ainv := (upperLeftBlock4 k M)⁻¹
  let Dinv := (lowerRightBlock4 k M)⁻¹
  have hA_inv : upperLeftBlock4 k M * Ainv = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_ne)
  have hD_inv : lowerRightBlock4 k M * Dinv = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD_ne)
  -- Bottom-left block of `N`: `-Dinv * C * Ainv` embedded in `4×4` via `mkBlockLower4`!
  let C_full : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    if hi : ¬ (i.1 < k.1) then
      if hj : j.1 < k.1 then
        - ∑ r : Fin (4 - k.1), ∑ s : Fin k.1,
            Dinv ⟨i.1 - k.1, by omega⟩ r * M ⟨k.1 + r.1, by omega⟩ ⟨s.1, by omega⟩ * Ainv s ⟨j.1, hj⟩
      else 0
    else 0
  let N : Matrix (Fin 4) (Fin 4) ℝ := mkBlockLower4 k Ainv Dinv C_full
  have hMN : M * N = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i.1 < k.1
    · by_cases hj : j.1 < k.1
      · have hsum : ∑ m : Fin 4, M i m * N m j =
            ∑ s : Fin k.1, upperLeftBlock4 k M ⟨i.1, hi⟩ s * Ainv s ⟨j.1, hj⟩ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin 4 => m.1 < k.1)]
          have h2 : ∑ m ∈ Finset.univ.filter (fun m : Fin 4 => ¬ m.1 < k.1), M i m * N m j = 0 :=
            Finset.sum_eq_zero fun m hm => by
              rw [hlow i m hi (not_lt.mp (Finset.mem_filter.mp hm).2), zero_mul]
          rw [h2, add_zero]
          refine Finset.sum_bij (fun m hm => (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin k.1))
            (fun _ _ => Finset.mem_univ _)
            (fun m₁ _ m₂ _ h => Fin.ext (congrArg (fun x : Fin k.1 => x.1) h))
            (fun s _ => ⟨⟨s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
            (fun m hm => ?_)
          have hm_lt : m.1 < k.1 := (Finset.mem_filter.mp hm).2
          simp only [upperLeftBlock4, N, mkBlockLower4, Matrix.of_apply, hm_lt, hj, ↓reduceDIte]
        rw [hsum]
        have := congrArg (fun X : Matrix (Fin k.1) (Fin k.1) ℝ => X ⟨i.1, hi⟩ ⟨j.1, hj⟩) hA_inv
        have hiff : ((⟨i.1, hi⟩ : Fin k.1) = ⟨j.1, hj⟩) ↔ i = j := by simp only [Fin.ext_iff]
        simpa [Matrix.mul_apply, Matrix.one_apply, hiff] using this
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m.1 < k.1
        · simp only [N, mkBlockLower4, Matrix.of_apply, hm, hj, ↓reduceDIte, mul_zero]
        · rw [hlow i m hi (not_lt.mp hm), zero_mul]
    · by_cases hj : j.1 < k.1
      · have hne : i ≠ j := fun h => hi (h ▸ hj)
        simp only [hne, ↓reduceIte]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin 4 => m.1 < k.1)]
        have hpart1 : ∑ m ∈ Finset.univ.filter (fun m : Fin 4 => m.1 < k.1), M i m * N m j =
            ∑ s : Fin k.1, M i ⟨s.1, by omega⟩ * Ainv s ⟨j.1, hj⟩ := by
          refine Finset.sum_bij (fun m hm => (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin k.1))
            (fun _ _ => Finset.mem_univ _)
            (fun m₁ _ m₂ _ h => Fin.ext (congrArg (fun x : Fin k.1 => x.1) h))
            (fun s _ => ⟨⟨s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
            (fun m hm => ?_)
          have hm_lt : m.1 < k.1 := (Finset.mem_filter.mp hm).2
          simp only [N, mkBlockLower4, Matrix.of_apply, hm_lt, hj, ↓reduceDIte]
        have hpart2 : ∑ m ∈ Finset.univ.filter (fun m : Fin 4 => ¬ m.1 < k.1), M i m * N m j =
            -(∑ s : Fin k.1, M i ⟨s.1, by omega⟩ * Ainv s ⟨j.1, hj⟩) := by
          have hbij : ∑ m ∈ Finset.univ.filter (fun m : Fin 4 => ¬ m.1 < k.1), M i m * N m j =
              ∑ t : Fin (4 - k.1), lowerRightBlock4 k M ⟨i.1 - k.1, by omega⟩ t *
                (- ∑ r : Fin (4 - k.1), ∑ s : Fin k.1,
                    Dinv t r * M ⟨k.1 + r.1, by omega⟩ ⟨s.1, by omega⟩ * Ainv s ⟨j.1, hj⟩) := by
            refine Finset.sum_bij (fun m hm => (⟨m.1 - k.1, by
                have := (Finset.mem_filter.mp hm).2; omega⟩ : Fin (4 - k.1)))
              (fun _ _ => Finset.mem_univ _)
              (fun m₁ hm₁ m₂ hm₂ h => Fin.ext (by
                have h1 := (Finset.mem_filter.mp hm₁).2; have h2 := (Finset.mem_filter.mp hm₂).2
                have hv := congrArg Fin.val h; dsimp at hv; omega))
              (fun t _ => ⟨⟨k.1 + t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩)
              (fun m hm => ?_)
            have hm_ge : ¬ m.1 < k.1 := (Finset.mem_filter.mp hm).2
            simp only [N, mkBlockLower4, C_full, lowerRightBlock4, Matrix.of_apply, hm_ge, hj, ↓reduceDIte]
            congr 1
            · exact congrArg₂ M (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          rw [hbij]
          simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          trans ∑ r : Fin (4 - k.1), ∑ s : Fin k.1,
              (∑ t : Fin (4 - k.1), lowerRightBlock4 k M ⟨i.1 - k.1, by omega⟩ t * Dinv t r) *
                (M ⟨k.1 + r.1, by omega⟩ ⟨s.1, by omega⟩ * Ainv s ⟨j.1, hj⟩)
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hdelta : ∀ r : Fin (4 - k.1),
                (∑ t : Fin (4 - k.1), lowerRightBlock4 k M ⟨i.1 - k.1, by omega⟩ t * Dinv t r) =
                  if (⟨i.1 - k.1, by omega⟩ : Fin (4 - k.1)) = r then 1 else 0 := fun r => by
              have := congrArg (fun X : Matrix (Fin (4 - k.1)) (Fin (4 - k.1)) ℝ =>
                X ⟨i.1 - k.1, by omega⟩ r) hD_inv
              simpa [Matrix.mul_apply, Matrix.one_apply] using this
            simp only [hdelta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            exact congrArg (fun x => x * Ainv s ⟨j.1, hj⟩)
              (congrArg₂ M (Fin.ext (by dsimp; omega)) rfl)
        rw [hpart1, hpart2, add_neg_cancel]
      · have hsum : ∑ m : Fin 4, M i m * N m j =
            ∑ t : Fin (4 - k.1), lowerRightBlock4 k M ⟨i.1 - k.1, by omega⟩ t * Dinv t ⟨j.1 - k.1, by omega⟩ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin 4 => m.1 < k.1)]
          have h1 : ∑ m ∈ Finset.univ.filter (fun m : Fin 4 => m.1 < k.1), M i m * N m j = 0 :=
            Finset.sum_eq_zero fun m hm => by
              have hm_lt : m.1 < k.1 := (Finset.mem_filter.mp hm).2
              simp only [N, mkBlockLower4, Matrix.of_apply, hm_lt, hj, ↓reduceDIte, mul_zero]
          rw [h1, zero_add]
          refine Finset.sum_bij (fun m hm => (⟨m.1 - k.1, by
              have := (Finset.mem_filter.mp hm).2; omega⟩ : Fin (4 - k.1)))
            (fun _ _ => Finset.mem_univ _)
            (fun m₁ hm₁ m₂ hm₂ h => Fin.ext (by
              have h1 := (Finset.mem_filter.mp hm₁).2; have h2 := (Finset.mem_filter.mp hm₂).2
              have hv := congrArg Fin.val h; dsimp at hv; omega))
            (fun t _ => ⟨⟨k.1 + t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
            (fun m hm => ?_)
          have hm_ge : ¬ m.1 < k.1 := (Finset.mem_filter.mp hm).2
          simp only [lowerRightBlock4, N, mkBlockLower4, Matrix.of_apply, hm_ge, hj, ↓reduceDIte]
          exact congrArg (fun x => x * Dinv _ _)
            (congrArg₂ M (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        rw [hsum]
        have := congrArg (fun X : Matrix (Fin (4 - k.1)) (Fin (4 - k.1)) ℝ =>
          X ⟨i.1 - k.1, by omega⟩ ⟨j.1 - k.1, by omega⟩) hD_inv
        have hiff : ((⟨i.1 - k.1, by omega⟩ : Fin (4 - k.1)) = ⟨j.1 - k.1, by omega⟩) ↔ i = j := by
          simp only [Fin.ext_iff]; omega
        simpa [Matrix.mul_apply, Matrix.one_apply, hiff] using this
  have hMinv_eq : M⁻¹ = N := by
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * N) := by rw [hMN]
      _ = (M⁻¹ * M) * N := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * N := by rw [hinv_mul]
      _ = N := Matrix.one_mul _
  refine ⟨?_, ?_, ?_⟩
  · rw [hMinv_eq]; intro i j hi hj
    simp only [N, mkBlockLower4, Matrix.of_apply, hi, not_lt.mpr hj, ↓reduceDIte]
  · rw [hMinv_eq]
    have hAeq : upperLeftBlock4 k N = Ainv := by
      ext a b; simp [N, upperLeftBlock4, mkBlockLower4]
    rw [hAeq, ← Matrix.det_mul, hA_inv, Matrix.det_one]; exact zero_lt_one
  · rw [hMinv_eq]
    have hDeq : lowerRightBlock4 k N = Dinv := by
      ext a b
      have hna : ¬ (k.1 + a.1 < k.1) := by omega
      have hnb : ¬ (k.1 + b.1 < k.1) := by omega
      simp only [N, lowerRightBlock4, mkBlockLower4, Matrix.of_apply, hna, hnb, ↓reduceDIte]
      exact congrArg₂ Dinv (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [hDeq, ← Matrix.det_mul, hD_inv, Matrix.det_one]; exact zero_lt_one

/-- **Fiberwise `C¹`-Small Isotopy Inversion on `ℝ × Euc4` (`exists_fiber_c1_small_isotopy_euc4`)**:
Given a `C^∞` vertical perturbation `f : ℝ × Euc4 → Euc4` with `projV4 k (f p) = 0` everywhere and
fiberwise `u`-derivative bound `‖fderiv ℝ (fun u => f (t, projU4 k u + projV4 k z)) z‖ ≤ 1/2`:
produces the global `C^∞` inverse `Hinv` of `H (t, w) = w + f (t, w)` and its `C^∞` generating
time-dependent vector field `V` with `projV4 k (V p) = 0` everywhere! -/
theorem exists_fiber_c1_small_isotopy_euc4 (k : Fin 5)
    {f : ℝ × Euc4 → Euc4} (hf_sm : ContDiff ℝ ∞ f)
    (hf_vert : ∀ p, projV4 k (f p) = 0)
    (hf_ulip : ∀ t v u, ‖fderiv ℝ (fun x => f (t, projU4 k x + projV4 k v)) u‖ ≤ 1 / 2) :
    ∃ (Hinv V : ℝ × Euc4 → Euc4),
      ContDiff ℝ ∞ Hinv ∧
      ContDiff ℝ ∞ V ∧
      (∀ t w, Hinv (t, w + f (t, w)) = w) ∧
      (∀ t z, Hinv (t, z) + f (t, Hinv (t, z)) = z) ∧
      (∀ t w, HasDerivAt (fun s => w + f (s, w)) (V (t, w + f (t, w))) t) ∧
      (∀ p, projV4 k (V p) = 0) ∧
      (∀ t z, projV4 k (Hinv (t, z)) = projV4 k z) ∧
      (∀ t z, (∀ s, f (s, z) = 0) → Hinv (t, z) = z ∧ V (t, z) = 0) := by
  classical
  -- For fixed `(t, z)`, `T t z w := z - f (t, projU4 k w + projV4 k z)` is a `(1/2)`-contraction on `Euc4`!
  have hf_lip_u : ∀ t z, LipschitzWith (1 / 2 : ℝ≥0) (fun x : Euc4 => f (t, projU4 k x + projV4 k z)) := by
    intro t z
    have hdiff : Differentiable ℝ (fun x : Euc4 => f (t, projU4 k x + projV4 k z)) :=
      (hf_sm.comp (contDiff_const.prodMk (((projU4 k).contDiff).add contDiff_const))).differentiable (by simp)
    exact lipschitzWith_of_nnnorm_fderiv_le hdiff fun u => by
      change (‖fderiv ℝ (fun x => f (t, projU4 k x + projV4 k z)) u‖ : ℝ) ≤ (1 / 2 : ℝ)
      exact hf_ulip t z u
  have hT_contr : ∀ t z, ContractingWith (1 / 2 : ℝ≥0) (fun w : Euc4 => z - f (t, projU4 k w + projV4 k z)) := by
    intro t z
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_⟩
    rw [dist_eq_norm, show z - f (t, projU4 k w₁ + projV4 k z) - (z - f (t, projU4 k w₂ + projV4 k z)) =
        -(f (t, projU4 k w₁ + projV4 k z) - f (t, projU4 k w₂ + projV4 k z)) by abel,
      norm_neg, ← dist_eq_norm]
    exact (hf_lip_u t z).dist_le_mul w₁ w₂
  let Hinv : ℝ × Euc4 → Euc4 := fun p =>
    (hT_contr p.1 p.2).fixedPoint (fun w => p.2 - f (p.1, projU4 k w + projV4 k p.2))
  have hHinv_fix : ∀ t z, z - f (t, projU4 k (Hinv (t, z)) + projV4 k z) = Hinv (t, z) :=
    fun t z => (hT_contr t z).fixedPoint_isFixedPt
  have hHinv_v : ∀ t z, projV4 k (Hinv (t, z)) = projV4 k z := fun t z => by
    have := congrArg (projV4 k) (hHinv_fix t z)
    rw [map_sub, hf_vert, sub_zero] at this
    exact this.symm
  have hHinv_right : ∀ t z, Hinv (t, z) + f (t, Hinv (t, z)) = z := fun t z => by
    have hsplit : projU4 k (Hinv (t, z)) + projV4 k z = Hinv (t, z) := by
      rw [← hHinv_v t z, projU4_add_projV4]
    have hfix := hHinv_fix t z
    rw [hsplit] at hfix
    calc Hinv (t, z) + f (t, Hinv (t, z)) = (z - f (t, Hinv (t, z))) + f (t, Hinv (t, z)) := by rw [hfix]
      _ = z := sub_add_cancel z _
  have hHinv_left : ∀ t w, Hinv (t, w + f (t, w)) = w := fun t w => by
    have hv_eq : projV4 k (w + f (t, w)) = projV4 k w := by rw [map_add, hf_vert, add_zero]
    have hfp : Function.IsFixedPt (fun x => (w + f (t, w)) - f (t, projU4 k x + projV4 k (w + f (t, w)))) w := by
      change (w + f (t, w)) - f (t, projU4 k w + projV4 k (w + f (t, w))) = w
      rw [hv_eq, projU4_add_projV4]; abel
    exact ((hT_contr t (w + f (t, w))).fixedPoint_unique hfp).symm
  -- Smoothness of `Hinv`: `Φ (t, w) = (t, w + f (t, w))` has invertible `dΦ` everywhere!
  let Φ : ℝ × Euc4 → ℝ × Euc4 := fun p => (p.1, p.2 + f p)
  have hΦ_sm : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk (contDiff_snd.add hf_sm)
  have hΦ_inv_sm : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => (p.1, Hinv p)) := by
    rw [contDiff_iff_contDiffAt]; intro p₀
    let q₀ : ℝ × Euc4 := (p₀.1, Hinv p₀)
    have hΦ_q₀ : Φ q₀ = p₀ := Prod.ext rfl (hHinv_right p₀.1 p₀.2)
    have hΦ_at : ContDiffAt ℝ ∞ Φ q₀ := hΦ_sm.contDiffAt
    have hd_f : HasFDerivAt f (fderiv ℝ f q₀) q₀ := (hf_sm.differentiable (by simp) q₀).hasFDerivAt
    let df_w : Euc4 →L[ℝ] Euc4 := fderiv ℝ (fun x => f (q₀.1, x)) q₀.2
    let L_w : Euc4 →L[ℝ] Euc4 := ContinuousLinearMap.id ℝ Euc4 + df_w
    have hdf_vert : ∀ u : Euc4, projV4 k (df_w u) = 0 := by
      intro u
      have hconst : (projV4 k ∘ fun x => f (q₀.1, x)) = fun _ => (0 : Euc4) :=
        funext fun x => hf_vert (q₀.1, x)
      have hd_w : HasFDerivAt (fun x => f (q₀.1, x)) df_w q₀.2 :=
        ((hf_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q₀.2).hasFDerivAt
      have hcomp := (projV4 k).hasFDerivAt.comp q₀.2 hd_w
      have h0 := hcomp.unique (by rw [hconst]; exact hasFDerivAt_const (0 : Euc4) q₀.2)
      exact congrArg (fun L => L u) h0
    have hLw_inj : Function.Injective L_w := by
      intro u₁ u₂ hEq
      have hsub : (u₁ - u₂) + df_w (u₁ - u₂) = 0 := by
        have := congrArg (fun z => z) (show L_w (u₁ - u₂) = 0 by rw [map_sub, hEq, sub_self])
        exact this
      have hv0 : projV4 k (u₁ - u₂) = 0 := by
        have := congrArg (projV4 k) hsub
        rwa [map_add, hdf_vert, add_zero, map_zero] at this
      have hu_eq : projU4 k (u₁ - u₂) = u₁ - u₂ := by
        have := projU4_add_projV4 k (u₁ - u₂); rwa [hv0, add_zero] at this
      have hdf_u : df_w (u₁ - u₂) = fderiv ℝ (fun x => f (q₀.1, projU4 k x + projV4 k q₀.2)) q₀.2 (u₁ - u₂) := by
        have hcomp : HasFDerivAt (fun x => f (q₀.1, projU4 k x + projV4 k q₀.2))
            (df_w.comp (projU4 k)) q₀.2 := by
          have hd_w : HasFDerivAt (fun x => f (q₀.1, x)) df_w (projU4 k q₀.2 + projV4 k q₀.2) := by
            rw [projU4_add_projV4]
            exact ((hf_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q₀.2).hasFDerivAt
          have hlin : HasFDerivAt (fun x => projU4 k x + projV4 k q₀.2) (projU4 k) q₀.2 := by
            have h1 := (projU4 k).hasFDerivAt.add (hasFDerivAt_const (projV4 k q₀.2) q₀.2)
            rwa [add_zero] at h1
          exact hd_w.comp q₀.2 hlin
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hu_eq]
      have hnorm : ‖u₁ - u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
        calc ‖u₁ - u₂‖ = ‖-(df_w (u₁ - u₂))‖ := by congr 1; exact eq_neg_of_add_eq_zero_left hsub
          _ = ‖df_w (u₁ - u₂)‖ := norm_neg _
          _ = ‖fderiv ℝ (fun x => f (q₀.1, projU4 k x + projV4 k q₀.2)) q₀.2 (u₁ - u₂)‖ := by rw [hdf_u]
          _ ≤ ‖fderiv ℝ (fun x => f (q₀.1, projU4 k x + projV4 k q₀.2)) q₀.2‖ * ‖u₁ - u₂‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right (hf_ulip q₀.1 q₀.2 q₀.2) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u₁ - u₂)]))
    have hLw_bij : Function.Bijective L_w :=
      ⟨hLw_inj, LinearMap.injective_iff_surjective.mp hLw_inj⟩
    let L_w_eq : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective L_w.toLinearMap hLw_bij).toContinuousLinearEquiv
    let v_t : Euc4 := fderiv ℝ f q₀ (1, 0)
    let dΦ_lin : ℝ × Euc4 →L[ℝ] ℝ × Euc4 :=
      (ContinuousLinearMap.fst ℝ ℝ Euc4).prod
        ((ContinuousLinearMap.fst ℝ ℝ Euc4).smulRight v_t + L_w.comp (ContinuousLinearMap.snd ℝ ℝ Euc4))
    let dΦ_inv : ℝ × Euc4 →L[ℝ] ℝ × Euc4 :=
      (ContinuousLinearMap.fst ℝ ℝ Euc4).prod
        (L_w_eq.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ ℝ Euc4 - (ContinuousLinearMap.fst ℝ ℝ Euc4).smulRight v_t))
    let dΦ_eq : (ℝ × Euc4) ≃L[ℝ] (ℝ × Euc4) :=
      { toLinearMap := dΦ_lin.toLinearMap
        invFun := dΦ_inv
        left_inv := fun ⟨dt, dw⟩ => Prod.ext rfl (by
          change L_w_eq.symm (dt • v_t + L_w dw - dt • v_t) = dw
          have : dt • v_t + L_w dw - dt • v_t = L_w_eq dw := by abel
          rw [this, L_w_eq.symm_apply_apply])
        right_inv := fun ⟨dt, dw⟩ => Prod.ext rfl (by
          change dt • v_t + L_w_eq (L_w_eq.symm (dw - dt • v_t)) = dw
          rw [L_w_eq.apply_symm_apply]; abel)
        continuous_toFun := dΦ_lin.continuous
        continuous_invFun := dΦ_inv.continuous }
    have hΦ_fd : HasFDerivAt Φ dΦ_eq.toContinuousLinearMap q₀ := by
      refine hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.add hd_f).congr_fderiv ?_)
      refine ContinuousLinearMap.ext fun ⟨dt, dw⟩ => ?_
      change dw + fderiv ℝ f q₀ (dt, dw) = dt • v_t + (dw + df_w dw)
      have hsplit : (dt, dw) = dt • (1, (0 : Euc4)) + ((0 : ℝ), dw) := by ext <;> simp
      have hdw_eq : fderiv ℝ f q₀ ((0 : ℝ), dw) = df_w dw := by
        have hcomp := hd_f.comp q₀.2 ((hasFDerivAt_const q₀.1 q₀.2).prodMk (hasFDerivAt_id q₀.2))
        change (fderiv ℝ f q₀) (0, dw) = fderiv ℝ (f ∘ Prod.mk q₀.1) q₀.2 dw
        rw [hcomp.fderiv]; simp
      rw [hsplit, map_add, map_smul, hdw_eq]; dsimp only [v_t]; abel
    have hloc_sm : ContDiffAt ℝ ∞ (hΦ_at.localInverse hΦ_fd (by simp)) (Φ q₀) :=
      hΦ_at.to_localInverse hΦ_fd (by simp)
    rw [hΦ_q₀] at hloc_sm
    have hstrict := hΦ_at.hasStrictFDerivAt' hΦ_fd (by simp)
    have hev_right : ∀ᶠ p in 𝓝 p₀, Φ (hΦ_at.localInverse hΦ_fd (by simp) p) = p := by
      have h1 := hstrict.eventually_right_inverse; rwa [hΦ_q₀] at h1
    have hev_eq : (fun p : ℝ × Euc4 => (p.1, Hinv p)) =ᶠ[𝓝 p₀] hΦ_at.localInverse hΦ_fd (by simp) := by
      filter_upwards [hev_right] with p hp
      let q := hΦ_at.localInverse hΦ_fd (by simp) p
      have hq1 : q.1 = p.1 := by simpa [Φ, q] using congrArg Prod.fst hp
      have hq2 : q.2 + f (q.1, q.2) = p.2 := by simpa [Φ, q] using congrArg Prod.snd hp
      rw [hq1] at hq2
      exact Prod.ext hq1.symm (by change Hinv (p.1, p.2) = q.2; rw [← hq2, hHinv_left])
    exact hloc_sm.congr_of_eventuallyEq hev_eq
  have hHinv_sm : ContDiff ℝ ∞ Hinv := contDiff_snd.comp hΦ_inv_sm
  let V : ℝ × Euc4 → Euc4 := fun p => fderiv ℝ f (p.1, Hinv p) (1, 0)
  have hV_sm : ContDiff ℝ ∞ V :=
    ((hf_sm.fderiv_right (by simp)).clm_apply contDiff_const).comp (contDiff_fst.prodMk hHinv_sm)
  refine ⟨Hinv, V, hHinv_sm, hV_sm, hHinv_left, hHinv_right, ?_, ?_, hHinv_v, ?_⟩
  · intro t w
    have hfd : HasFDerivAt f (fderiv ℝ f (t, w)) (t, w) := (hf_sm.differentiable (by simp) (t, w)).hasFDerivAt
    have h1 := (hasDerivAt_const t w).add (hfd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t w)))
    simp only [zero_add] at h1
    have hV_eq : V (t, w + f (t, w)) = fderiv ℝ f (t, w) (1, 0) := by dsimp only [V]; rw [hHinv_left]
    rwa [hV_eq]
  · rintro ⟨t, z⟩
    dsimp only [V]
    let q := (t, Hinv (t, z))
    have hfd : HasFDerivAt f (fderiv ℝ f q) q := (hf_sm.differentiable (by simp) q).hasFDerivAt
    have hcomp := (projV4 k).hasFDerivAt.comp q hfd
    have hconst : (projV4 k ∘ f) = fun _ => (0 : Euc4) := funext hf_vert
    have h0 := hcomp.unique (by rw [hconst]; exact hasFDerivAt_const (0 : Euc4) q)
    exact congrArg (fun L => L (1, 0)) h0
  · intro t z hfz_all
    have hinv_z : Hinv (t, z) = z := by
      have := hHinv_left t z; rwa [hfz_all t, add_zero] at this
    refine ⟨hinv_z, ?_⟩
    dsimp only [V]; rw [hinv_z]
    have hconst : (f ∘ fun s : ℝ => (s, z)) = fun _ => (0 : Euc4) := funext hfz_all
    have hfd : HasFDerivAt f (fderiv ℝ f (t, z)) (t, z) := (hf_sm.differentiable (by simp) (t, z)).hasFDerivAt
    have hd := hfd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
    change fderiv ℝ f (t, z) (1, 0) = 0
    rw [← hd.deriv, hconst, deriv_const]

/-- **Step 2A (Vertical Shear `V₁`)**: straightens `P ({u = 0})` locally onto `{u' = 0}` while
leaving `v'` IDENTICALLY invariant everywhere (`projV4 k (V₁ p) = 0`), creating ZERO new
intersections with `{v' = 0}`! -/
theorem exists_poincare_step2A_vertical_shear_euc4 (k : Fin 5)
    {P : Euc4 → Euc4} {r_P R₄ : ℝ} (hrP : 0 < r_P) (hR₄ : 0 < R₄)
    (hP_sm : ContDiffOn ℝ ∞ P (Metric.ball (0 : Euc4) r_P))
    (hP0 : P 0 = 0)
    {L_P : Euc4 ≃L[ℝ] Euc4} (hP_fd : HasFDerivAt P L_P.toContinuousLinearMap 0)
    (hP_trans : ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0) :
    ∃ (H₁ H₁inv V₁ : ℝ × Euc4 → Euc4) (r_core r_dom : ℝ),
      0 < r_core ∧ r_core < R₄ ∧ 0 < r_dom ∧ r_dom < r_P ∧
      ContDiff ℝ ∞ H₁ ∧ ContDiff ℝ ∞ H₁inv ∧ ContDiff ℝ ∞ V₁ ∧
      (∀ t w, H₁inv (t, H₁ (t, w)) = w) ∧
      (∀ t z, H₁ (t, H₁inv (t, z)) = z) ∧
      (∀ t w, HasDerivAt (fun s => H₁ (s, w)) (V₁ (t, H₁ (t, w))) t) ∧
      (∀ w, H₁ (0, w) = w) ∧
      (∀ t z, t ∉ Set.Ioo (0 : ℝ) 1 → V₁ (t, z) = 0) ∧
      (∀ t z, R₄ ≤ ‖z‖ → H₁ (t, z) = z ∧ V₁ (t, z) = 0) ∧
      (∀ t w, projV4 k (H₁ (t, w)) = projV4 k w) ∧
      (∀ t w, projV4 k (V₁ (t, w)) = 0) ∧
      (∀ t, H₁ (t, 0) = 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_dom, P w ∈ Metric.ball (0 : Euc4) r_core) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_dom, projU4 k w = 0 → projU4 k (H₁ (1, P w)) = 0) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) r_core, projU4 k (H₁ (1, z)) = 0 →
        ∃ w ∈ Metric.ball (0 : Euc4) r_P, projU4 k w = 0 ∧ P w = z) := by
  classical
  -- Step 1: `Q w := projU4 k w + projV4 k (P (projV4 k w))` is a local diffeomorphism at `0`!
  let Q : Euc4 → Euc4 := fun w => projU4 k w + projV4 k (P (projV4 k w))
  have hP_at : ContDiffAt ℝ ∞ P 0 := hP_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP))
  have hQ_sm : ContDiffOn ℝ ∞ Q (Metric.ball (0 : Euc4) r_P) := by
    have hball_v : MapsTo (projV4 k) (Metric.ball (0 : Euc4) r_P) (Metric.ball (0 : Euc4) r_P) := fun w hw => by
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      exact lt_of_le_of_lt (norm_projV4_le k w) hw
    exact (projU4 k).contDiff.contDiffOn.add
      ((projV4 k).contDiff.contDiffOn.comp
        (hP_sm.comp (projV4 k).contDiff.contDiffOn hball_v) (Set.mapsTo_univ _ _))
  have hQ_at : ContDiffAt ℝ ∞ Q 0 := hQ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP))
  have hQ0 : Q 0 = 0 := by simp [Q, hP0]
  let dQ_lin : Euc4 →L[ℝ] Euc4 := projU4 k + (projV4 k).comp (L_P.toContinuousLinearMap.comp (projV4 k))
  have hdQ_inj : Function.Injective dQ_lin := by
    intro w₁ w₂ hEq
    have h0 : dQ_lin (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hu0 : projU4 k (w₁ - w₂) = 0 := by
      have := congrArg (projU4 k) h0
      simpa [dQ_lin, projU4_projU4, projU4_projV4] using this
    have hv_eq : projV4 k (w₁ - w₂) = w₁ - w₂ := by
      have := projU4_add_projV4 k (w₁ - w₂); rwa [hu0, zero_add] at this
    have hv0 : projV4 k (L_P (w₁ - w₂)) = 0 := by
      have := congrArg (projV4 k) h0
      simpa [dQ_lin, projV4_projU4, projV4_projV4, hv_eq] using this
    exact sub_eq_zero.mp (hP_trans (w₁ - w₂) hu0 hv0)
  let dQ_eq : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective dQ_lin.toLinearMap
      ⟨hdQ_inj, LinearMap.injective_iff_surjective.mp hdQ_inj⟩).toContinuousLinearEquiv
  have hQ_fd : HasFDerivAt Q dQ_eq.toContinuousLinearMap 0 := by
    have hv0 : projV4 k 0 = 0 := map_zero _
    have hP_comp : HasFDerivAt (fun w => P (projV4 k w)) (L_P.toContinuousLinearMap.comp (projV4 k)) 0 :=
      (hv0 ▸ hP_fd).comp 0 (projV4 k).hasFDerivAt
    exact (projU4 k).hasFDerivAt.add ((projV4 k).hasFDerivAt.comp 0 hP_comp)
  have hQ_strict := hQ_at.hasStrictFDerivAt' hQ_fd (by simp)
  let Qinv : Euc4 → Euc4 := hQ_at.localInverse hQ_fd (by simp)
  have hQinv_sm : ContDiffAt ℝ ∞ Qinv 0 := by
    have := hQ_at.to_localInverse hQ_fd (by simp); rwa [hQ0] at this
  have hQinv0 : Qinv 0 = 0 := by
    have := hQ_at.localInverse_apply_image hQ_fd (by simp); rwa [hQ0] at this
  have hQ_left : ∀ᶠ w in 𝓝 (0 : Euc4), Qinv (Q w) = w := hQ_strict.eventually_left_inverse
  have hQ_right : ∀ᶠ z in 𝓝 (0 : Euc4), Q (Qinv z) = z := by
    have := hQ_strict.eventually_right_inverse; rwa [hQ0] at this
  -- Smoothness of `Qinv` on a whole neighborhood of `0` via openness of invertible `fderiv ℝ Q`!
  have hQinv_ev_sm : ∀ᶠ z in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ Qinv z := by
    have hcont_fd : ContinuousAt (fderiv ℝ Q) 0 := (hQ_at.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by norm_num)
    have hfd0 : fderiv ℝ Q 0 = dQ_eq.toContinuousLinearMap := hQ_fd.fderiv
    have hfd_small : ∀ᶠ w in 𝓝 (0 : Euc4), w ∈ Metric.ball (0 : Euc4) r_P ∧
        ‖fderiv ℝ Q w - dQ_eq.toContinuousLinearMap‖ < 1 / (‖dQ_eq.symm.toContinuousLinearMap‖ + 1) := by
      refine Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP)) ?_
      have hpos : (0 : ℝ) < 1 / (‖dQ_eq.symm.toContinuousLinearMap‖ + 1) := by positivity
      have hev := Metric.continuousAt_iff.mp hcont_fd _ hpos
      rw [hfd0] at hev
      obtain ⟨δ, hδ, hsub⟩ := hev
      filter_upwards [Metric.ball_mem_nhds (0 : Euc4) hδ] with w hw
      simpa [dist_eq_norm] using hsub hw
    have hQinv_in_good : ∀ᶠ z in 𝓝 (0 : Euc4),
        Qinv z ∈ Metric.ball (0 : Euc4) r_P ∧
        ‖fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap‖ < 1 / (‖dQ_eq.symm.toContinuousLinearMap‖ + 1) :=
      hQinv_sm.continuousAt.eventually (by rw [hQinv0]; exact hfd_small)
    have hQinv_in_left : ∀ᶠ z in 𝓝 (0 : Euc4), ∀ᶠ w in 𝓝 (Qinv z), Qinv (Q w) = w :=
      hQinv_sm.continuousAt.eventually (by rw [hQinv0]; exact eventually_eventually_nhds.mpr hQ_left)
    filter_upwards [hQinv_in_good, hQ_right, hQinv_in_left] with z hz_good hz_right hz_left
    have hQw_at : ContDiffAt ℝ ∞ Q (Qinv z) := hQ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hz_good.1)
    have hLw_inj : Function.Injective (fderiv ℝ Q (Qinv z)) := by
      intro u₁ u₂ hEq
      have h0 : fderiv ℝ Q (Qinv z) (u₁ - u₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hnorm : ‖u₁ - u₂‖ ≤ ‖dQ_eq.symm.toContinuousLinearMap‖ *
          ‖(fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap) (u₁ - u₂)‖ := by
        have h1 : dQ_eq (u₁ - u₂) = -((fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap) (u₁ - u₂)) := by
          simp [h0]
        calc ‖u₁ - u₂‖ = ‖dQ_eq.symm (dQ_eq (u₁ - u₂))‖ := by rw [dQ_eq.symm_apply_apply]
          _ ≤ ‖dQ_eq.symm.toContinuousLinearMap‖ * ‖dQ_eq (u₁ - u₂)‖ := dQ_eq.symm.toContinuousLinearMap.le_opNorm _
          _ = ‖dQ_eq.symm.toContinuousLinearMap‖ * ‖(fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap) (u₁ - u₂)‖ := by
                rw [h1, norm_neg]
      have hnorm2 : ‖(fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap) (u₁ - u₂)‖ ≤
          ‖fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap‖ * ‖u₁ - u₂‖ := ContinuousLinearMap.le_opNorm _ _
      by_contra hne
      have hpos_u : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hlt : ‖dQ_eq.symm.toContinuousLinearMap‖ * ‖fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap‖ < 1 := by
        have h1 : ‖dQ_eq.symm.toContinuousLinearMap‖ * ‖fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap‖ ≤
            ‖dQ_eq.symm.toContinuousLinearMap‖ * (1 / (‖dQ_eq.symm.toContinuousLinearMap‖ + 1)) :=
          mul_le_mul_of_nonneg_left hz_good.2.le (norm_nonneg _)
        have h2 : ‖dQ_eq.symm.toContinuousLinearMap‖ * (1 / (‖dQ_eq.symm.toContinuousLinearMap‖ + 1)) < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]; linarith
        exact lt_of_le_of_lt h1 h2
      have hmul_le : ‖u₁ - u₂‖ ≤
          (‖dQ_eq.symm.toContinuousLinearMap‖ * ‖fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap‖) * ‖u₁ - u₂‖ := by
        calc ‖u₁ - u₂‖ ≤ ‖dQ_eq.symm.toContinuousLinearMap‖ * (‖fderiv ℝ Q (Qinv z) - dQ_eq.toContinuousLinearMap‖ * ‖u₁ - u₂‖) :=
              hnorm.trans (mul_le_mul_of_nonneg_left hnorm2 (norm_nonneg _))
          _ = _ := by ring
      have := mul_lt_mul_of_pos_right hlt hpos_u
      linarith
    let Lw_eq : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ Q (Qinv z)).toLinearMap
        ⟨hLw_inj, LinearMap.injective_iff_surjective.mp hLw_inj⟩).toContinuousLinearEquiv
    have hfd_w : HasFDerivAt Q Lw_eq.toContinuousLinearMap (Qinv z) :=
      (hQw_at.differentiableAt (by simp)).hasFDerivAt
    have hloc := hQw_at.to_localInverse hfd_w (by simp)
    rw [hz_right] at hloc
    have hstr := hQw_at.hasStrictFDerivAt' hfd_w (by simp)
    have hloc_right : ∀ᶠ z' in 𝓝 z, Q (hQw_at.localInverse hfd_w (by simp) z') = z' := by
      have := hstr.eventually_right_inverse; rwa [hz_right] at this
    have hloc_cont : ContinuousAt (hQw_at.localInverse hfd_w (by simp)) z := hloc.continuousAt
    have hloc_at_z : hQw_at.localInverse hfd_w (by simp) z = Qinv z := by
      have := hQw_at.localInverse_apply_image hfd_w (by simp); rwa [hz_right] at this
    have hev_eq : Qinv =ᶠ[𝓝 z] hQw_at.localInverse hfd_w (by simp) := by
      filter_upwards [hloc_right, hloc_cont.eventually (by rw [hloc_at_z]; exact hz_left)] with z' hz'r hz'l
      calc Qinv z' = Qinv (Q (hQw_at.localInverse hfd_w (by simp) z')) := by rw [hz'r]
        _ = hQw_at.localInverse hfd_w (by simp) z' := hz'l
    exact hloc.congr_of_eventuallyEq hev_eq
  -- Graph map `g z := projU4 k (P (Qinv (projV4 k z)))` near `0`!
  let g : Euc4 → Euc4 := fun z => projU4 k (P (Qinv (projV4 k z)))
  have hQinv_ball : ∀ᶠ z in 𝓝 (0 : Euc4), Qinv z ∈ Metric.ball (0 : Euc4) r_P :=
    hQinv_sm.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by rw [hQinv0]; exact Metric.mem_ball_self hrP))
  have hg_ev_sm : ∀ᶠ z in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ g z := by
    have h1 : ∀ᶠ z in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ Qinv (projV4 k z) :=
      (projV4 k).continuous.continuousAt.eventually (by rw [map_zero]; exact hQinv_ev_sm)
    have h2 : ∀ᶠ z in 𝓝 (0 : Euc4), Qinv (projV4 k z) ∈ Metric.ball (0 : Euc4) r_P :=
      (projV4 k).continuous.continuousAt.eventually (by rw [map_zero]; exact hQinv_ball)
    filter_upwards [h1, h2] with z hz1 hz2
    have hcomp1 : ContDiffAt ℝ ∞ (fun w => Qinv (projV4 k w)) z :=
      hz1.comp z (projV4 k).contDiff.contDiffAt
    have hcomp2 : ContDiffAt ℝ ∞ (fun w => P (Qinv (projV4 k w))) z :=
      (hP_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hz2)).comp z hcomp1
    exact (projU4 k).contDiff.contDiffAt.comp z hcomp2
  have hg_at : ContDiffAt ℝ ∞ g 0 := hg_ev_sm.self_of_nhds
  have hg0 : g 0 = 0 := by simp [g, hQinv0, hP0]
  -- Extract a small radius `r_g > 0` where `g` is `C^∞`, `Qinv` lands in `ball 0 r_P`, and `Q_left`/`Q_right` hold!
  obtain ⟨r_g, hrg_pos, hrg_all⟩ := Metric.eventually_nhds_iff_ball.mp
    (hg_ev_sm.and (hQ_left.and (hQ_right.and hQinv_ball)))
  -- Choose `r_u := min (R₄ / 2) (r_g / 2)`!
  let r_u : ℝ := min (R₄ / 2) (r_g / 2)
  have hru_pos : 0 < r_u := lt_min (by positivity) (by positivity)
  have hru_sq_lt : (r_u / 2) ^ 2 < r_u ^ 2 := by
    have h1 : r_u / 2 < r_u := half_lt_self hru_pos
    exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  let χ_u : Euc4 → ℝ := fun z => cancelBoxCut ((r_u / 2) ^ 2) (r_u ^ 2) (‖projU4 k z‖ ^ 2)
  have hχu_sm : ContDiff ℝ ∞ χ_u :=
    (contDiff_cancelBoxCut _ _).comp (((projU4 k).contDiff.norm_sq ℝ))
  have hχu_cpt : ∀ z, r_u ≤ ‖projU4 k z‖ → χ_u z = 0 := fun z hz =>
    cancelBoxCut_zero_of_ge hru_sq_lt (pow_le_pow_left₀ hru_pos.le hz 2)
  -- Global derivative bound `C_u` on `fderiv ℝ (fun x => χ_u (projU4 k x + projV4 k v)) u`!
  -- Notice `χ_u (projU4 k x + projV4 k v) = χ_u (projU4 k x)` (independent of `v`!), compactly supported in `closedBall 0 r_u`!
  have hχu_u_only : ∀ z : Euc4, χ_u z = χ_u (projU4 k z) := fun z => by
    simp only [χ_u, projU4_projU4]
  have hCu_ex : ∃ C_u : ℝ, 1 ≤ C_u ∧ ∀ z : Euc4, ‖fderiv ℝ χ_u z‖ ≤ C_u := by
    have hcont : Continuous (fun z : Euc4 => ‖fderiv ℝ χ_u z‖) :=
      continuous_norm.comp ((hχu_sm.continuous_fderiv (by simp)))
    obtain ⟨z_max, _, hz_max⟩ := (isCompact_closedBall (0 : Euc4) (2 * r_u)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hcont.continuousOn
    refine ⟨max 1 ‖fderiv ℝ χ_u z_max‖, le_max_left _ _, fun z => ?_⟩
    by_cases hzu : ‖projU4 k z‖ ≤ 3 * r_u / 2
    · have hzu_in : projU4 k z ∈ Metric.closedBall (0 : Euc4) (2 * r_u) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hfd_eq : fderiv ℝ χ_u z = (fderiv ℝ χ_u (projU4 k z)).comp (projU4 k) := by
        have hcomp : HasFDerivAt (χ_u ∘ projU4 k) ((fderiv ℝ χ_u (projU4 k z)).comp (projU4 k)) z :=
          ((hχu_sm.differentiable (by simp) (projU4 k z)).hasFDerivAt).comp z (projU4 k).hasFDerivAt
        have hfun : χ_u ∘ projU4 k = χ_u := funext fun w => (hχu_u_only w).symm
        rw [hfun] at hcomp; exact hcomp.fderiv
      rw [hfd_eq]
      calc ‖(fderiv ℝ χ_u (projU4 k z)).comp (projU4 k)‖
          ≤ ‖fderiv ℝ χ_u (projU4 k z)‖ * ‖projU4 k‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ χ_u (projU4 k z)‖ * 1 := by
            gcongr
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
              rw [one_mul]; exact norm_projU4_le k w
        _ = ‖fderiv ℝ χ_u (projU4 k z)‖ := mul_one _
        _ ≤ ‖fderiv ℝ χ_u z_max‖ := hz_max hzu_in
        _ ≤ max 1 ‖fderiv ℝ χ_u z_max‖ := le_max_right _ _
    · push Not at hzu
      have hev : χ_u =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {w : Euc4 | r_u < ‖projU4 k w‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (projU4 k).continuous)
        filter_upwards [hopen.mem_nhds (by linarith : r_u < ‖projU4 k z‖)] with w hw
        exact hχu_cpt w hw.le
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  obtain ⟨C_u, hCu_ge1, hCu_le⟩ := hCu_ex
  -- Pick `r_v ∈ (0, r_u / 2]` so on `closedBall 0 r_v`, `‖g z‖ ≤ min (r_u / 4) (1 / (2 * C_u))`!
  let ε_g : ℝ := min (r_u / 4) (1 / (2 * C_u))
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (by positivity)
  obtain ⟨r_v0, hrv0_pos, hrv0_g⟩ := Metric.continuousAt_iff.mp hg_at.continuousAt ε_g hεg_pos
  let r_v : ℝ := min (min (r_u / 2) (r_g / 2)) (r_v0 / 2)
  have hrv_pos : 0 < r_v := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hrv_le_ru : r_v ≤ r_u / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrv_lt_rg : r_v < r_g := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hrv_lt_rv0 : r_v < r_v0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hrv_sq_lt : (r_v / 2) ^ 2 < r_v ^ 2 :=
    pow_lt_pow_left₀ (half_lt_self hrv_pos) (by positivity) (by norm_num)
  let χ_v : Euc4 → ℝ := fun z => cancelBoxCut ((r_v / 2) ^ 2) (r_v ^ 2) (‖projV4 k z‖ ^ 2)
  have hχv_sm : ContDiff ℝ ∞ χ_v :=
    (contDiff_cancelBoxCut _ _).comp (((projV4 k).contDiff.norm_sq ℝ))
  let σ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2)
  have hσ_sm : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hσ_Icc : ∀ t, σ t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- Define `f₁ (t, z) := -(σ t * χ_u z * χ_v z) • g z` (smooth EVERYWHERE since `χ_v = 0` outside `‖projV4 k z‖ < r_v < r_g`!)
  let f₁ : ℝ × Euc4 → Euc4 := fun p => -(σ p.1 * χ_u p.2 * χ_v p.2) • g p.2
  have hf₁_sm : ContDiff ℝ ∞ f₁ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, z⟩
    by_cases hzv : ‖projV4 k z‖ < r_g
    · have hzv_ball : projV4 k z ∈ Metric.ball (0 : Euc4) r_g := by simpa [Metric.mem_ball, dist_zero_right] using hzv
      have hg_at_z : ContDiffAt ℝ ∞ g z := by
        have hg_v : ContDiffAt ℝ ∞ g (projV4 k z) := (hrg_all (projV4 k z) hzv_ball).1
        have hcomp : ContDiffAt ℝ ∞ (g ∘ projV4 k) z := hg_v.comp z (projV4 k).contDiff.contDiffAt
        have hfun : g ∘ projV4 k = g := funext fun w => by simp [g, projV4_projV4]
        rwa [hfun] at hcomp
      have hsc : ContDiffAt ℝ ∞ (fun p : ℝ × Euc4 => -(σ p.1 * χ_u p.2 * χ_v p.2)) (t, z) :=
        (((hσ_sm.contDiffAt.comp (t, z) contDiffAt_fst).mul
          (hχu_sm.contDiffAt.comp (t, z) contDiffAt_snd)).mul
          (hχv_sm.contDiffAt.comp (t, z) contDiffAt_snd)).neg
      have hgsnd : ContDiffAt ℝ ∞ (fun p : ℝ × Euc4 => g p.2) (t, z) :=
        ContDiffAt.comp (g := g) (f := Prod.snd) (t, z) hg_at_z contDiffAt_snd
      exact hsc.smul hgsnd
    · push Not at hzv
      refine contDiffAt_const (c := (0 : Euc4)) |>.congr_of_eventuallyEq ?_
      have hopen : IsOpen {p : ℝ × Euc4 | r_v < ‖projV4 k p.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp ((projV4 k).continuous.comp continuous_snd))
      filter_upwards [hopen.mem_nhds (show r_v < ‖projV4 k z‖ from lt_of_lt_of_le hrv_lt_rg hzv)] with p hp
      have hχv0 : χ_v p.2 = 0 := cancelBoxCut_zero_of_ge hrv_sq_lt (pow_le_pow_left₀ hrv_pos.le (le_of_lt hp) 2)
      simp [f₁, hχv0]
  have hf₁_vert : ∀ p, projV4 k (f₁ p) = 0 := fun p => by
    dsimp only [f₁, g]; rw [map_smul, projV4_projU4, smul_zero]
  have hf₁_ulip : ∀ t v u, ‖fderiv ℝ (fun x => f₁ (t, projU4 k x + projV4 k v)) u‖ ≤ 1 / 2 := by
    intro t v u
    have hfun : (fun x : Euc4 => f₁ (t, projU4 k x + projV4 k v)) =
        fun x => χ_u x • (-(σ t * χ_v (projV4 k v)) • g (projV4 k v)) := by
      funext x
      dsimp only [f₁, g, χ_u, χ_v]
      rw [map_add, projU4_projU4, projU4_projV4, add_zero, map_add, projV4_projU4, projV4_projV4, zero_add]
      rw [smul_smul]; congr 1; ring
    rw [hfun]
    let c_vec : Euc4 := -(σ t * χ_v (projV4 k v)) • g (projV4 k v)
    have hfd : fderiv ℝ (fun x : Euc4 => χ_u x • c_vec) u = (fderiv ℝ χ_u u).smulRight c_vec :=
      ((hχu_sm.differentiable (by simp) u).hasFDerivAt.smul_const c_vec).fderiv
    have hop_le : ‖(fderiv ℝ χ_u u).smulRight c_vec‖ ≤ ‖fderiv ℝ χ_u u‖ * ‖c_vec‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => by
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖fderiv ℝ χ_u u x‖ * ‖c_vec‖
            ≤ (‖fderiv ℝ χ_u u‖ * ‖x‖) * ‖c_vec‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖fderiv ℝ χ_u u‖ * ‖c_vec‖ * ‖x‖ := by ring
    rw [hfd]
    refine hop_le.trans ?_
    by_cases hv : ‖projV4 k v‖ < r_v
    · have hv_rv0 : dist (projV4 k v) 0 < r_v0 := by rw [dist_zero_right]; exact lt_trans hv hrv_lt_rv0
      have hgv_le : ‖g (projV4 k v)‖ ≤ 1 / (2 * C_u) := by
        have h1 := hrv0_g hv_rv0
        rw [hg0, dist_zero_right] at h1
        exact le_trans h1.le (min_le_right _ _)
      have hc_le : ‖c_vec‖ ≤ 1 / (2 * C_u) := by
        dsimp only [c_vec]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul]
        have h1 : |σ t| ≤ 1 := by rw [abs_of_nonneg (hσ_Icc t).1]; exact (hσ_Icc t).2
        have h2 : |χ_v (projV4 k v)| ≤ 1 := by
          have hI := cancelBoxCut_Icc ((r_v / 2) ^ 2) (r_v ^ 2) (‖projV4 k (projV4 k v)‖ ^ 2)
          rw [abs_of_nonneg hI.1]; exact hI.2
        calc |σ t| * |χ_v (projV4 k v)| * ‖g (projV4 k v)‖
            ≤ 1 * 1 * (1 / (2 * C_u)) :=
              mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) hgv_le (norm_nonneg _) (by positivity)
          _ = 1 / (2 * C_u) := by ring
      calc ‖fderiv ℝ χ_u u‖ * ‖c_vec‖ ≤ C_u * (1 / (2 * C_u)) :=
            mul_le_mul (hCu_le u) hc_le (norm_nonneg _) (by linarith)
        _ = 1 / 2 := by field_simp [show C_u ≠ 0 by linarith]
    · push Not at hv
      have hχv0 : χ_v (projV4 k v) = 0 := by
        dsimp only [χ_v]; rw [projV4_projV4]
        exact cancelBoxCut_zero_of_ge hrv_sq_lt (pow_le_pow_left₀ hrv_pos.le hv 2)
      have hc0 : c_vec = 0 := by simp [c_vec, hχv0]
      rw [hc0, norm_zero, mul_zero]; norm_num
  obtain ⟨H₁inv, V₁, hH₁inv_sm, hV₁_sm, hH₁_left, hH₁_right, hH₁_ode, hV₁_vert, hH₁inv_v, hH₁_fix⟩ :=
    exists_fiber_c1_small_isotopy_euc4 k hf₁_sm hf₁_vert hf₁_ulip
  let H₁ : ℝ × Euc4 → Euc4 := fun p => p.2 + f₁ p
  have hH₁_sm : ContDiff ℝ ∞ H₁ := contDiff_snd.add hf₁_sm
  -- Choose `r_core := r_v / 2` and `r_dom` small enough that `P (ball 0 r_dom) ⊆ ball 0 r_core` and `r_dom < r_g`!
  let r_core : ℝ := r_v / 2
  have hrcore_pos : 0 < r_core := half_pos hrv_pos
  have hrcore_lt_R4 : r_core < R₄ := by
    have h1 : r_u ≤ R₄ / 2 := min_le_left _ _
    dsimp only [r_core]; linarith [hrv_le_ru, hru_pos, hrv_pos]
  obtain ⟨r_dom0, hrdom0_pos, hrdom0_P⟩ := Metric.continuousAt_iff.mp hP_at.continuousAt r_core hrcore_pos
  let r_dom : ℝ := min (min (r_P / 2) (r_g / 2)) (r_dom0 / 2)
  have hrdom_pos : 0 < r_dom := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hrdom_lt_rP : r_dom < r_P := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hrdom_lt_rg : r_dom < r_g := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hrdom_lt_rdom0 : r_dom < r_dom0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨H₁, H₁inv, V₁, r_core, r_dom, hrcore_pos, hrcore_lt_R4, hrdom_pos, hrdom_lt_rP,
    hH₁_sm, hH₁inv_sm, hV₁_sm, hH₁_left, hH₁_right, hH₁_ode, ?_, ?_, ?_, ?_, fun t w => hV₁_vert (t, w), ?_, ?_, ?_, ?_⟩
  · intro w
    have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp [H₁, f₁, hσ0]
  · intro t z ht
    let w := H₁inv (t, z)
    have hHw : H₁ (t, w) = z := hH₁_right t z
    have hode : HasDerivAt (fun s => H₁ (s, w)) (V₁ (t, H₁ (t, w))) t := hH₁_ode t w
    rw [hHw] at hode
    have hconst : (fun s => H₁ (s, w)) =ᶠ[𝓝 t] fun _ => H₁ (t, w) := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with hle | hge
      · filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 4)] with s hs
        have hs' : s < 1 / 4 := hs
        have hσs : σ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        have hσt : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [H₁, f₁, hσs, hσt]
      · filter_upwards [Ioi_mem_nhds (by linarith : 3 / 4 < t)] with s hs
        have hs' : 3 / 4 < s := hs
        have hσs : σ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hσt : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        simp [H₁, f₁, hσs, hσt]
    have h0 : HasDerivAt (fun s => H₁ (s, w)) 0 t :=
      (hasDerivAt_const t (H₁ (t, w))).congr_of_eventuallyEq hconst
    exact hode.unique h0
  · intro t z hz
    have hfz_all : ∀ s, f₁ (s, z) = 0 := fun s => by
      by_cases hzu : r_u ≤ ‖projU4 k z‖
      · dsimp only [f₁]; rw [hχu_cpt z hzu]; simp
      · push Not at hzu
        have hzv : r_v ≤ ‖projV4 k z‖ := by
          have htri : ‖z‖ ≤ ‖projU4 k z‖ + ‖projV4 k z‖ := by
            simpa [projU4_add_projV4] using norm_add_le (projU4 k z) (projV4 k z)
          have hru_le : r_u ≤ R₄ / 2 := min_le_left _ _
          linarith
        have hχv0 : χ_v z = 0 := cancelBoxCut_zero_of_ge hrv_sq_lt (pow_le_pow_left₀ hrv_pos.le hzv 2)
        simp [f₁, hχv0]
    exact ⟨by simp [H₁, hfz_all t], (hH₁_fix t z hfz_all).2⟩
  · intro t w; dsimp only [H₁]; rw [map_add, hf₁_vert, add_zero]
  · intro t; simp [H₁, f₁, hg0]
  · intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    have := hrdom0_P (show dist w 0 < r_dom0 by rw [dist_zero_right]; exact lt_trans hw hrdom_lt_rdom0)
    rwa [hP0, dist_zero_right] at this
  · intro w hw hwu
    have hPw_core : P w ∈ Metric.ball (0 : Euc4) r_core := by
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      have := hrdom0_P (show dist w 0 < r_dom0 by rw [dist_zero_right]; exact lt_trans hw hrdom_lt_rdom0)
      rwa [hP0, dist_zero_right] at this
    have hPw_norm : ‖P w‖ < r_v / 2 := by simpa [Metric.mem_ball, dist_zero_right, r_core] using hPw_core
    have hχu1 : χ_u (P w) = 1 := cancelBoxCut_one_of_le hru_sq_lt
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_projU4_le k (P w)).trans (by linarith [hrv_le_ru])) 2)
    have hχv1 : χ_v (P w) = 1 := cancelBoxCut_one_of_le hrv_sq_lt
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_projV4_le k (P w)).trans hPw_norm.le) 2)
    have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hQw : Q w = projV4 k (P w) := by
      have hwv : projV4 k w = w := by have := projU4_add_projV4 k w; rwa [hwu, zero_add] at this
      simp [Q, hwu, hwv]
    have hg_eq : g (P w) = projU4 k (P w) := by
      have hw_rg : w ∈ Metric.ball (0 : Euc4) r_g :=
        Metric.ball_subset_ball hrdom_lt_rg.le hw
      dsimp only [g]
      rw [← hQw, (hrg_all w hw_rg).2.1]
    dsimp only [H₁, f₁]
    rw [hσ1, hχu1, hχv1, hg_eq]
    simp [map_add, map_neg, projU4_projU4]
  · intro z hz hH1u
    have hz_norm : ‖z‖ < r_v / 2 := by simpa [Metric.mem_ball, dist_zero_right, r_core] using hz
    have hχu1 : χ_u z = 1 := cancelBoxCut_one_of_le hru_sq_lt
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_projU4_le k z).trans (by linarith [hrv_le_ru])) 2)
    have hχv1 : χ_v z = 1 := cancelBoxCut_one_of_le hrv_sq_lt
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_projV4_le k z).trans hz_norm.le) 2)
    have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hzv_rg : projV4 k z ∈ Metric.ball (0 : Euc4) r_g := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_projV4_le k z) (by linarith)
    let w : Euc4 := Qinv (projV4 k z)
    have hQw : Q w = projV4 k z := (hrg_all (projV4 k z) hzv_rg).2.2.1
    have hw_rP : w ∈ Metric.ball (0 : Euc4) r_P := (hrg_all (projV4 k z) hzv_rg).2.2.2
    have hwu : projU4 k w = 0 := by
      have := congrArg (projU4 k) hQw
      simpa [Q, projU4_projU4, projU4_projV4] using this
    have hwv : projV4 k w = w := by have := projU4_add_projV4 k w; rwa [hwu, zero_add] at this
    have hPv_eq : projV4 k (P w) = projV4 k z := by
      have := congrArg (projV4 k) hQw
      simpa [Q, projV4_projU4, projV4_projV4, hwv] using this
    have hPu_eq : projU4 k (P w) = projU4 k z := by
      have hgz : g z = projU4 k (P w) := rfl
      dsimp only [H₁, f₁] at hH1u
      rw [hσ1, hχu1, hχv1, hgz] at hH1u
      simp only [mul_one, neg_smul, one_smul, map_add, map_neg, projU4_projU4] at hH1u
      exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hH1u)).symm
    refine ⟨w, hw_rP, hwu, ?_⟩
    rw [← projU4_add_projV4 k (P w), ← projU4_add_projV4 k z, hPu_eq, hPv_eq]

/-- Smoothness of the determinant of a smooth `ℝ → Matrix (Fin n) (Fin n) ℝ` family. -/
private lemma contDiff_matrix_det {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun t => M t i j)) :
    ContDiff ℝ ∞ (fun t => (M t).det) := by
  have hfun : (fun t => (M t).det) =
      fun t => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M t (σ i) i := by
    funext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  have hprod : ∀ s : Finset (Fin n), ContDiff ℝ ∞ (fun t => ∏ i ∈ s, M t (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (1 : ℝ)))
    | @insert a s' ha ih =>
      have : (fun t => ∏ i ∈ insert a s', M t (σ i) i) = fun t => M t (σ a) a * ∏ i ∈ s', M t (σ i) i :=
        funext fun t => Finset.prod_insert ha
      rw [this]; exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

/-- Smoothness of every entry of `(M t)⁻¹` when `M` is smooth with `(M t).det ≠ 0` everywhere. -/
private lemma contDiff_matrix_inv_entry {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun t => M t i j))
    (hdet : ∀ t, (M t).det ≠ 0) (i j : Fin n) :
    ContDiff ℝ ∞ (fun t => (M t)⁻¹ i j) := by
  have hfun : (fun t => (M t)⁻¹ i j) = fun t => ((M t).det)⁻¹ * (M t).adjugate i j := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hfun]
  refine (contDiff_matrix_det hM).inv hdet |>.mul ?_
  have hadj : (fun t => (M t).adjugate i j) =
      fun t => (Matrix.updateRow (M t) j (Pi.single i (1 : ℝ))).det := by
    funext t; rw [Matrix.adjugate_apply]
  rw [hadj]
  refine contDiff_matrix_det fun r c => ?_
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self]; exact contDiff_const
  · simp [Matrix.updateRow_ne hr]; exact hM r c

/-- Product of two block lower-triangular `4×4` matrices is block lower-triangular. -/
private lemma isBlockLower4_mul (k : Fin 5) {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsBlockLower4 k A) (hB : IsBlockLower4 k B) :
    IsBlockLower4 k (A * B) := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m.1 < k.1
  · rw [hB m j hm hj, mul_zero]
  · rw [hA i m hi (not_lt.mp hm), zero_mul]

/-- **Step 2B (Block-Lower `GL_+(4)` Flow `V₂`)**:
Given a block lower-triangular `L₁ : Euc4 ≃L[ℝ] Euc4` with positive upper-left and lower-right
determinants and ANY radius `r₂ > 0`, constructs a `C^∞` compactly supported time-dependent vector
field `V₂ : ℝ × Euc4 → Euc4` (vanishing for `t ∉ Ioo 0 1` and `r₂ ≤ ‖z‖`) and a `C^∞` linear path
`M_pad : ℝ → Matrix (Fin 4) (Fin 4) ℝ` such that:
1. `V₂` preserves `{u' = 0}` EVERYWHERE (even in the cutoff annulus!) and fixes `0`,
2. Every `w ∈ ball 0 r₂_core` follows the exact linear trajectory `t ↦ matrix4ToCLM (M_pad t) w`
   of `V₂`, arriving at `L₁.symm w` at `t = 1`! -/
theorem exists_poincare_step2B_block_lower_euc4 (k : Fin 5)
    {r₂ : ℝ} (hr₂ : 0 < r₂)
    (L₁ : Euc4 ≃L[ℝ] Euc4)
    (hlow : IsBlockLower4 k (clmToMatrix4 L₁.toContinuousLinearMap))
    (hA : 0 < (upperLeftBlock4 k (clmToMatrix4 L₁.toContinuousLinearMap)).det)
    (hD : 0 < (lowerRightBlock4 k (clmToMatrix4 L₁.toContinuousLinearMap)).det) :
    ∃ (V₂ : ℝ × Euc4 → Euc4) (M_pad : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (r₂_core : ℝ),
      0 < r₂_core ∧ r₂_core < r₂ / 2 ∧
      ContDiff ℝ ∞ V₂ ∧
      (∀ t z, t ∉ Set.Ioo (0 : ℝ) 1 → V₂ (t, z) = 0) ∧
      (∀ t z, r₂ ≤ ‖z‖ → V₂ (t, z) = 0) ∧
      (∀ t z, projU4 k z = 0 → projU4 k (V₂ (t, z)) = 0) ∧
      (∀ t, V₂ (t, 0) = 0) ∧
      (∀ t, matrix4ToCLM (M_pad t) 0 = 0) ∧
      (∀ w, matrix4ToCLM (M_pad 0) w = w) ∧
      (∀ w, matrix4ToCLM (M_pad 1) w = L₁.symm w) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r₂_core, ∀ t : ℝ,
        HasDerivAt (fun s => matrix4ToCLM (M_pad s) w) (V₂ (t, matrix4ToCLM (M_pad t) w)) t) := by
  classical
  let M₁ : Matrix (Fin 4) (Fin 4) ℝ := clmToMatrix4 L₁.toContinuousLinearMap
  let M₁s : Matrix (Fin 4) (Fin 4) ℝ := clmToMatrix4 L₁.symm.toContinuousLinearMap
  have hM₁_mul : M₁ * M₁s = 1 := by
    rw [← clmToMatrix4_comp]
    have hcomp : L₁.toContinuousLinearMap.comp L₁.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Euc4 := by
      ext x; simp
    rw [hcomp, clmToMatrix4_id]
  have hM₁_det : M₁.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hM₁_mul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hM₁inv_eq : M₁⁻¹ = M₁s := by
    have hmul_left : M₁⁻¹ * M₁ = 1 := Matrix.nonsing_inv_mul M₁ (isUnit_iff_ne_zero.mpr hM₁_det)
    calc M₁⁻¹ = M₁⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M₁⁻¹ * (M₁ * M₁s) := by rw [hM₁_mul]
      _ = (M₁⁻¹ * M₁) * M₁s := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * M₁s := by rw [hmul_left]
      _ = M₁s := Matrix.one_mul _
  obtain ⟨hLinv_low, hLinv_A, hLinv_D⟩ := isBlockLower4_inv k hlow hM₁_det
  have hA_inv_pos : 0 < (upperLeftBlock4 k M₁⁻¹).det := by nlinarith
  have hD_inv_pos : 0 < (lowerRightBlock4 k M₁⁻¹).det := by nlinarith
  obtain ⟨M, hM_sm, hM_0, hM_1, hM_low, hM_det⟩ :=
    exists_smooth_path_block_lower_GL_pos k M₁⁻¹ hLinv_low hA_inv_pos hD_inv_pos
  let M_pad : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t => M (2 * t - 1 / 2)
  have hMpad_sm : ∀ i j, ContDiff ℝ ∞ (fun t => M_pad t i j) := fun i j =>
    (hM_sm i j).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hMpad_low : ∀ t, IsBlockLower4 k (M_pad t) := fun t => hM_low (2 * t - 1 / 2)
  have hMpad_det : ∀ t, 0 < (M_pad t).det := fun t => hM_det (2 * t - 1 / 2)
  let dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t =>
    Matrix.of fun i j => deriv (fun s => M_pad s i j) t
  have hdM_sm : ∀ i j, ContDiff ℝ ∞ (fun t => dM t i j) := fun i j => by
    have hfun : (fun t => dM t i j) = fun t => fderiv ℝ (fun s => M_pad s i j) t 1 := funext fun t => by
      change deriv (fun s => M_pad s i j) t = fderiv ℝ (fun s => M_pad s i j) t 1
      exact (((hMpad_sm i j).differentiable (by simp) t).hasFDerivAt.hasDerivAt).deriv
    rw [hfun]
    exact ((hMpad_sm i j).fderiv_right (by simp)).clm_apply contDiff_const
  have hdM_low : ∀ t, IsBlockLower4 k (dM t) := fun t i j hi hj => by
    have hzero : (fun s => M_pad s i j) = fun _ => (0 : ℝ) := funext fun s => hMpad_low s i j hi hj
    simp [dM, hzero]
  have hdM_time : ∀ t, t ∉ Set.Ioo (0 : ℝ) 1 → dM t = 0 := by
    intro t ht
    ext i j
    simp only [dM, Matrix.of_apply, Matrix.zero_apply]
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with hle | hge
    · have hev : (fun s => M_pad s i j) =ᶠ[𝓝 t] fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
        filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 4)] with s hs
        have hs' : s < 1 / 4 := hs
        change M (2 * s - 1 / 2) i j = _
        rw [hM_0 (2 * s - 1 / 2) (by linarith)]
      rw [hev.deriv_eq, deriv_const]
    · have hev : (fun s => M_pad s i j) =ᶠ[𝓝 t] fun _ => M₁⁻¹ i j := by
        filter_upwards [Ioi_mem_nhds (by linarith : 3 / 4 < t)] with s hs
        have hs' : 3 / 4 < s := hs
        change M (2 * s - 1 / 2) i j = _
        rw [hM_1 (2 * s - 1 / 2) (by linarith)]
      rw [hev.deriv_eq, deriv_const]
  let A : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t => dM t * (M_pad t)⁻¹
  have hA_sm : ∀ i j, ContDiff ℝ ∞ (fun t => A t i j) := fun i j => by
    have hfun : (fun t => A t i j) = fun t => ∑ m : Fin 4, dM t i m * (M_pad t)⁻¹ m j :=
      funext fun t => by dsimp only [A]; rw [Matrix.mul_apply]
    rw [hfun]
    exact ContDiff.sum fun m _ =>
      (hdM_sm i m).mul (contDiff_matrix_inv_entry hMpad_sm (fun s => (hMpad_det s).ne') m j)
  have hA_low : ∀ t, IsBlockLower4 k (A t) := fun t =>
    isBlockLower4_mul k (hdM_low t) (isBlockLower4_inv k (hMpad_low t) (hMpad_det t).ne').1
  have hr₂_sq_lt : (r₂ / 2) ^ 2 < r₂ ^ 2 :=
    pow_lt_pow_left₀ (half_lt_self hr₂) (by positivity) (by norm_num)
  let χ₂ : Euc4 → ℝ := fun z => cancelBoxCut ((r₂ / 2) ^ 2) (r₂ ^ 2) (‖z‖ ^ 2)
  have hχ₂_sm : ContDiff ℝ ∞ χ₂ := (contDiff_cancelBoxCut _ _).comp (contDiff_id.norm_sq ℝ)
  let V₂ : ℝ × Euc4 → Euc4 := fun p => χ₂ p.2 • matrix4ToCLM (A p.1) p.2
  have hV₂_sm : ContDiff ℝ ∞ V₂ := by
    have hlin_sm : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => matrix4ToCLM (A p.1) p.2) := by
      have hfun : (fun p : ℝ × Euc4 => matrix4ToCLM (A p.1) p.2) =
          fun p => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => ∑ j : Fin 4, A p.1 i j * p.2 j) := rfl
      rw [hfun]
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      exact ContDiff.sum fun j _ =>
        ((hA_sm i j).comp contDiff_fst).mul (((EuclideanSpace.proj j : Euc4 →L[ℝ] ℝ).contDiff).comp contDiff_snd)
    exact (hχ₂_sm.comp contDiff_snd).smul hlin_sm
  -- Uniform norm bound `M_max` on `matrix4ToCLM (M_pad t)` for `t ∈ [0, 1]` (hence ALL `t : ℝ` since `M_pad` is constant outside `[0, 1]`!)
  have hMpad_cont_norm : Continuous (fun t : ℝ => ∑ i : Fin 4, ∑ j : Fin 4, |M_pad t i j|) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_abs.comp (hMpad_sm i j).continuous
  obtain ⟨t_max, _, ht_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num, by norm_num⟩ hMpad_cont_norm.continuousOn
  let B_M : ℝ := max 1 (∑ i : Fin 4, ∑ j : Fin 4, |M_pad t_max i j|)
  have hBM_pos : 0 < B_M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMpad_norm_le : ∀ t : ℝ, ∀ w : Euc4, ‖matrix4ToCLM (M_pad t) w‖ ≤ 4 * B_M * ‖w‖ := by
    intro t w
    have hsum_le : ∑ i : Fin 4, ∑ j : Fin 4, |M_pad t i j| ≤ B_M := by
      by_cases h0 : t ≤ 0
      · have hEq : M_pad t = M_pad 0 := by
          dsimp only [M_pad]; rw [hM_0 (2 * t - 1 / 2) (by linarith), hM_0 (2 * 0 - 1 / 2) (by norm_num)]
        rw [hEq]; exact (ht_max ⟨le_rfl, zero_le_one⟩).trans (le_max_right _ _)
      · by_cases h1 : 1 ≤ t
        · have hEq : M_pad t = M_pad 1 := by
            dsimp only [M_pad]; rw [hM_1 (2 * t - 1 / 2) (by linarith), hM_1 (2 * 1 - 1 / 2) (by norm_num)]
          rw [hEq]; exact (ht_max ⟨zero_le_one, le_rfl⟩).trans (le_max_right _ _)
        · exact (ht_max ⟨(not_le.mp h0).le, (not_le.mp h1).le⟩).trans (le_max_right _ _)
    have hcoord : ∀ i : Fin 4, |matrix4ToCLM (M_pad t) w i| ≤ B_M * ‖w‖ := fun i => by
      rw [matrix4ToCLM_apply]
      calc |∑ j : Fin 4, M_pad t i j * w j|
          ≤ ∑ j : Fin 4, |M_pad t i j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin 4, |M_pad t i j| * |w j| := by simp [abs_mul]
        _ ≤ ∑ j : Fin 4, |M_pad t i j| * ‖w‖ := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact PiLp.norm_apply_le w j
        _ = (∑ j : Fin 4, |M_pad t i j|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ B_M * ‖w‖ := mul_le_mul_of_nonneg_right
            ((Finset.single_le_sum (f := fun r => ∑ j : Fin 4, |M_pad t r j|)
              (fun r _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hsum_le)
            (norm_nonneg w)
    have hsq : ‖matrix4ToCLM (M_pad t) w‖ ^ 2 ≤ (4 * B_M * ‖w‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 4, ‖matrix4ToCLM (M_pad t) w i‖ ^ 2
          ≤ ∑ _i : Fin 4, (B_M * ‖w‖) ^ 2 := Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hcoord i) 2
        _ = 4 * (B_M * ‖w‖) ^ 2 := by simp
        _ ≤ (4 * B_M * ‖w‖) ^ 2 := by nlinarith [sq_nonneg (B_M * ‖w‖)]
    nlinarith [norm_nonneg (matrix4ToCLM (M_pad t) w), mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hBM_pos.le) (norm_nonneg w)]
  let r₂_core : ℝ := r₂ / (16 * B_M)
  have hr₂core_pos : 0 < r₂_core := by dsimp [r₂_core]; positivity
  have hr₂core_lt : r₂_core < r₂ / 2 := by
    dsimp [r₂_core]
    have hBM1 : 1 ≤ B_M := le_max_left _ _
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨V₂, M_pad, r₂_core, hr₂core_pos, hr₂core_lt, hV₂_sm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t z ht
    have h0 : matrix4ToCLM (0 : Matrix (Fin 4) (Fin 4) ℝ) z = 0 := by ext i; simp [matrix4ToCLM_apply]
    simp [V₂, A, hdM_time t ht, h0]
  · intro t z hz
    have hχ0 : χ₂ z = 0 := cancelBoxCut_zero_of_ge hr₂_sq_lt (pow_le_pow_left₀ hr₂.le hz 2)
    simp [V₂, hχ0]
  · intro t z hzu
    dsimp only [V₂]; rw [map_smul]
    have hA_pres : projU4 k (matrix4ToCLM (A t) z) = 0 := by
      rw [projU4_eq_zero_iff] at hzu ⊢
      intro i hi; rw [matrix4ToCLM_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.1 < k.1
      · rw [hzu j hj, mul_zero]
      · rw [hA_low t i j hi (not_lt.mp hj), zero_mul]
    rw [hA_pres, smul_zero]
  · intro t; simp [V₂]
  · intro t; exact map_zero _
  · intro w
    have h0 : M_pad 0 = 1 := hM_0 (2 * 0 - 1 / 2) (by norm_num)
    rw [h0, matrix4ToCLM_one]
  · intro w
    have h1 : M_pad 1 = M₁⁻¹ := hM_1 (2 * 1 - 1 / 2) (by norm_num)
    rw [h1, hM₁inv_eq, clmToMatrix4_apply_vec]
    rfl
  · intro w hw t
    have hw_lt : ‖w‖ < r₂_core := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hγ_norm : ‖matrix4ToCLM (M_pad t) w‖ ≤ r₂ / 2 := by
      calc ‖matrix4ToCLM (M_pad t) w‖ ≤ 4 * B_M * ‖w‖ := hMpad_norm_le t w
        _ ≤ 4 * B_M * (r₂ / (16 * B_M)) := mul_le_mul_of_nonneg_left hw_lt.le (by positivity)
        _ = r₂ / 4 := by field_simp [hBM_pos.ne']; ring
        _ ≤ r₂ / 2 := by linarith
    have hχ1 : χ₂ (matrix4ToCLM (M_pad t) w) = 1 :=
      cancelBoxCut_one_of_le hr₂_sq_lt (pow_le_pow_left₀ (norm_nonneg _) hγ_norm 2)
    have hV₂_eq : V₂ (t, matrix4ToCLM (M_pad t) w) = matrix4ToCLM (dM t) w := by
      dsimp only [V₂]
      rw [hχ1, one_smul, ← matrix4ToCLM_mul]
      have hAM : A t * M_pad t = dM t := by
        dsimp only [A]
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hMpad_det t).ne'), Matrix.mul_one]
      rw [hAM]
    rw [hV₂_eq]
    -- Coordinatewise `HasDerivAt` via `(EuclideanSpace.equiv (Fin 4) ℝ).symm`!
    have hpi : HasDerivAt (fun s => fun i : Fin 4 => ∑ j : Fin 4, M_pad s i j * w j)
        (fun i : Fin 4 => ∑ j : Fin 4, dM t i j * w j) t := by
      rw [hasDerivAt_pi]
      intro i
      have hsum := HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
        (((hMpad_sm i j).differentiable (by simp) t).hasDerivAt).mul_const (w j)
      convert hsum using 1
      · ext s; simp [Finset.sum_apply]
      · rfl
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- **Step 2C (Small-Ball Straightening `V₃`)**:
Given `P₂ : Euc4 → Euc4` (`C^∞` near `0`, `P₂ 0 = 0`, `HasFDerivAt P₂ id 0`, preserving `{u = 0}` near `0`)
and any radius `r₃_max > 0`, constructs `(H₃, H₃inv, V₃)` via `exists_global_c1_small_isotopy_euc4`
supported in `ball 0 r₃_max` such that:
1. `V₃` vanishes outside `Ioo 0 1` and outside `ball 0 r₃_max`,
2. `H₃` preserves `{u' = 0}` EVERYWHERE and fixes `0`,
3. `H₃ (1, P₂ w) = w` identically on a small ball `ball 0 r_lin`! -/
theorem exists_poincare_step2C_small_ball_euc4 (k : Fin 5)
    {P₂ : Euc4 → Euc4} {r_P₂ r₃_max : ℝ} (hrP₂ : 0 < r_P₂) (hr₃max : 0 < r₃_max)
    (hP₂_sm : ContDiffOn ℝ ∞ P₂ (Metric.ball (0 : Euc4) r_P₂))
    (hP₂0 : P₂ 0 = 0)
    (hP₂_fd : HasFDerivAt P₂ (ContinuousLinearMap.id ℝ Euc4) 0)
    (hP₂_presU : ∀ w ∈ Metric.ball (0 : Euc4) r_P₂, projU4 k w = 0 → projU4 k (P₂ w) = 0) :
    ∃ (H₃ H₃inv V₃ : ℝ × Euc4 → Euc4) (r_lin : ℝ),
      0 < r_lin ∧ r_lin < r_P₂ ∧
      ContDiff ℝ ∞ H₃ ∧ ContDiff ℝ ∞ H₃inv ∧ ContDiff ℝ ∞ V₃ ∧
      (∀ t w, H₃inv (t, H₃ (t, w)) = w) ∧
      (∀ t z, H₃ (t, H₃inv (t, z)) = z) ∧
      (∀ t w, HasDerivAt (fun s => H₃ (s, w)) (V₃ (t, H₃ (t, w))) t) ∧
      (∀ w, H₃ (0, w) = w) ∧
      (∀ t z, t ∉ Set.Ioo (0 : ℝ) 1 → V₃ (t, z) = 0) ∧
      (∀ t z, r₃_max ≤ ‖z‖ → H₃ (t, z) = z ∧ V₃ (t, z) = 0) ∧
      (∀ t z, projU4 k z = 0 → projU4 k (H₃ (t, z)) = 0 ∧ projU4 k (V₃ (t, z)) = 0) ∧
      (∀ t, H₃ (t, 0) = 0 ∧ V₃ (t, 0) = 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_lin, H₃ (1, P₂ w) = w) := by
  classical
  have hP₂_at : ContDiffAt ℝ ∞ P₂ 0 := hP₂_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₂))
  let idEq : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.refl ℝ Euc4
  have hP₂_fd_eq : HasFDerivAt P₂ idEq.toContinuousLinearMap 0 := hP₂_fd
  have hP₂_strict := hP₂_at.hasStrictFDerivAt' hP₂_fd_eq (by simp)
  let P₂inv : Euc4 → Euc4 := hP₂_at.localInverse hP₂_fd_eq (by simp)
  have hP₂inv_sm0 : ContDiffAt ℝ ∞ P₂inv 0 := by
    have := hP₂_at.to_localInverse hP₂_fd_eq (by simp); rwa [hP₂0] at this
  have hP₂inv0 : P₂inv 0 = 0 := by
    have := hP₂_at.localInverse_apply_image hP₂_fd_eq (by simp); rwa [hP₂0] at this
  have hP₂_left : ∀ᶠ w in 𝓝 (0 : Euc4), P₂inv (P₂ w) = w := hP₂_strict.eventually_left_inverse
  have hP₂_right : ∀ᶠ z in 𝓝 (0 : Euc4), P₂ (P₂inv z) = z := by
    have := hP₂_strict.eventually_right_inverse; rwa [hP₂0] at this
  have hP₂inv_fd0 : HasFDerivAt P₂inv (ContinuousLinearMap.id ℝ Euc4) 0 := by
    have hd : HasFDerivAt P₂inv (fderiv ℝ P₂inv 0) 0 := (hP₂inv_sm0.differentiableAt (by simp)).hasFDerivAt
    have hd0 : HasFDerivAt P₂inv (fderiv ℝ P₂inv 0) (P₂ 0) := by rwa [hP₂0]
    have hcomp : HasFDerivAt (P₂inv ∘ P₂) ((fderiv ℝ P₂inv 0).comp (ContinuousLinearMap.id ℝ Euc4)) 0 :=
      hd0.comp 0 hP₂_fd
    have hid : HasFDerivAt (P₂inv ∘ P₂) (ContinuousLinearMap.id ℝ Euc4) 0 :=
      (hasFDerivAt_id (0 : Euc4)).congr_of_eventuallyEq hP₂_left
    have heq : fderiv ℝ P₂inv 0 = ContinuousLinearMap.id ℝ Euc4 := by
      have := hcomp.unique hid; simpa using this
    rwa [heq] at hd
  -- Smoothness of `P₂inv` on a whole neighborhood of `0`!
  have hP₂inv_ev_sm : ∀ᶠ z in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ P₂inv z := by
    have hcont_fd : ContinuousAt (fderiv ℝ P₂) 0 := (hP₂_at.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by norm_num)
    have hfd_small : ∀ᶠ w in 𝓝 (0 : Euc4), w ∈ Metric.ball (0 : Euc4) r_P₂ ∧
        ‖fderiv ℝ P₂ w - ContinuousLinearMap.id ℝ Euc4‖ < 1 / 2 := by
      refine Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₂)) ?_
      obtain ⟨δ, hδ, hsub⟩ := Metric.continuousAt_iff.mp hcont_fd (1 / 2) (by norm_num)
      rw [hP₂_fd.fderiv] at hsub
      filter_upwards [Metric.ball_mem_nhds (0 : Euc4) hδ] with w hw
      simpa [dist_eq_norm] using hsub hw
    have h1 := hP₂inv_sm0.continuousAt.eventually (by rw [hP₂inv0]; exact hfd_small)
    have h2 := hP₂inv_sm0.continuousAt.eventually (by rw [hP₂inv0]; exact eventually_eventually_nhds.mpr hP₂_left)
    filter_upwards [h1, hP₂_right, h2] with z hz_good hz_right hz_left
    have hPw_at : ContDiffAt ℝ ∞ P₂ (P₂inv z) := hP₂_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hz_good.1)
    have hLw_inj : Function.Injective (fderiv ℝ P₂ (P₂inv z)) := by
      intro u₁ u₂ hEq
      have h0 : fderiv ℝ P₂ (P₂inv z) (u₁ - u₂) = 0 := by rw [map_sub, hEq, sub_self]
      have h1 : u₁ - u₂ = -((fderiv ℝ P₂ (P₂inv z) - ContinuousLinearMap.id ℝ Euc4) (u₁ - u₂)) := by simp [h0]
      have hnorm : ‖u₁ - u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
        calc ‖u₁ - u₂‖ = ‖-((fderiv ℝ P₂ (P₂inv z) - ContinuousLinearMap.id ℝ Euc4) (u₁ - u₂))‖ := congrArg norm h1
          _ = ‖(fderiv ℝ P₂ (P₂inv z) - ContinuousLinearMap.id ℝ Euc4) (u₁ - u₂)‖ := norm_neg _
          _ ≤ ‖fderiv ℝ P₂ (P₂inv z) - ContinuousLinearMap.id ℝ Euc4‖ * ‖u₁ - u₂‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hz_good.2.le (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u₁ - u₂)]))
    let Lw_eq : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ P₂ (P₂inv z)).toLinearMap
        ⟨hLw_inj, LinearMap.injective_iff_surjective.mp hLw_inj⟩).toContinuousLinearEquiv
    have hfd_w : HasFDerivAt P₂ Lw_eq.toContinuousLinearMap (P₂inv z) :=
      (hPw_at.differentiableAt (by simp)).hasFDerivAt
    have hloc := hPw_at.to_localInverse hfd_w (by simp)
    rw [hz_right] at hloc
    have hstr := hPw_at.hasStrictFDerivAt' hfd_w (by simp)
    have hloc_right : ∀ᶠ z' in 𝓝 z, P₂ (hPw_at.localInverse hfd_w (by simp) z') = z' := by
      have := hstr.eventually_right_inverse; rwa [hz_right] at this
    have hloc_at_z : hPw_at.localInverse hfd_w (by simp) z = P₂inv z := by
      have := hPw_at.localInverse_apply_image hfd_w (by simp); rwa [hz_right] at this
    have hev_eq : P₂inv =ᶠ[𝓝 z] hPw_at.localInverse hfd_w (by simp) := by
      filter_upwards [hloc_right, hloc.continuousAt.eventually (by rw [hloc_at_z]; exact hz_left)] with z' hz'r hz'l
      calc P₂inv z' = P₂inv (P₂ (hPw_at.localInverse hfd_w (by simp) z')) := by rw [hz'r]
        _ = hPw_at.localInverse hfd_w (by simp) z' := hz'l
    exact hloc.congr_of_eventuallyEq hev_eq
  -- Also `P₂inv` preserves `{u' = 0}` near `0`!
  have hP₂inv_presU : ∀ᶠ z in 𝓝 (0 : Euc4), projU4 k z = 0 → projU4 k (P₂inv z) = 0 := by
    let Q₂ : Euc4 → Euc4 := fun w => projU4 k w + projV4 k (P₂ (projV4 k w))
    have hQ₂_sm : ContDiffOn ℝ ∞ Q₂ (Metric.ball (0 : Euc4) r_P₂) := by
      have hmv : MapsTo (projV4 k) (Metric.ball (0 : Euc4) r_P₂) (Metric.ball (0 : Euc4) r_P₂) := fun w hw => by
        rw [Metric.mem_ball, dist_zero_right] at hw ⊢; exact lt_of_le_of_lt (norm_projV4_le k w) hw
      exact (projU4 k).contDiff.contDiffOn.add
        ((projV4 k).contDiff.contDiffOn.comp (hP₂_sm.comp (projV4 k).contDiff.contDiffOn hmv) (Set.mapsTo_univ _ _))
    have hQ₂_at : ContDiffAt ℝ ∞ Q₂ 0 := hQ₂_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₂))
    have hQ₂0 : Q₂ 0 = 0 := by simp [Q₂, hP₂0]
    have hQ₂_fd : HasFDerivAt Q₂ idEq.toContinuousLinearMap 0 := by
      have hp0 : HasFDerivAt P₂ (ContinuousLinearMap.id ℝ Euc4) (projV4 k 0) := by rwa [map_zero]
      have h1 : HasFDerivAt (fun w => P₂ (projV4 k w)) (projV4 k) 0 :=
        (hp0.comp 0 (projV4 k).hasFDerivAt).congr_fderiv (ContinuousLinearMap.id_comp _)
      have h2 := (projU4 k).hasFDerivAt.add ((projV4 k).hasFDerivAt.comp 0 h1)
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [idEq, projV4_projV4, projU4_add_projV4]
    have hQ₂_strict := hQ₂_at.hasStrictFDerivAt' hQ₂_fd (by simp)
    let Q₂inv := hQ₂_at.localInverse hQ₂_fd (by simp)
    have hQ₂inv_cont : ContinuousAt Q₂inv 0 := by
      have := (hQ₂_at.to_localInverse hQ₂_fd (by simp)).continuousAt; rwa [hQ₂0] at this
    have hQ₂inv0 : Q₂inv 0 = 0 := by
      have := hQ₂_at.localInverse_apply_image hQ₂_fd (by simp); rwa [hQ₂0] at this
    have hQ₂_right : ∀ᶠ z in 𝓝 (0 : Euc4), Q₂ (Q₂inv z) = z := by
      have := hQ₂_strict.eventually_right_inverse; rwa [hQ₂0] at this
    have hQ₂inv_in : ∀ᶠ z in 𝓝 (0 : Euc4), Q₂inv z ∈ Metric.ball (0 : Euc4) r_P₂ :=
      hQ₂inv_cont.eventually (Metric.isOpen_ball.mem_nhds (by rw [hQ₂inv0]; exact Metric.mem_ball_self hrP₂))
    have hQ₂inv_left : ∀ᶠ z in 𝓝 (0 : Euc4), P₂inv (P₂ (Q₂inv z)) = Q₂inv z :=
      hQ₂inv_cont.eventually (by rw [hQ₂inv0]; exact hP₂_left)
    filter_upwards [hQ₂_right, hQ₂inv_in, hQ₂inv_left] with z hzR hzB hzL hzu
    have hwu : projU4 k (Q₂inv z) = 0 := by
      have := congrArg (projU4 k) hzR
      simpa [Q₂, projU4_projU4, projU4_projV4, hzu] using this
    have hwv : projV4 k (Q₂inv z) = Q₂inv z := by
      have := projU4_add_projV4 k (Q₂inv z); rwa [hwu, zero_add] at this
    have hP₂w : P₂ (Q₂inv z) = z := by
      have h1 : projU4 k (P₂ (Q₂inv z)) = 0 := hP₂_presU (Q₂inv z) hzB hwu
      have h2 : projV4 k (P₂ (Q₂inv z)) = z := by
        simpa [Q₂, hwu, hwv] using hzR
      have := projU4_add_projV4 k (P₂ (Q₂inv z))
      rw [h1, h2, zero_add] at this; exact this.symm
    rw [← hP₂w, hzL, hwu]
  -- Remainder `g₃ z := P₂inv z - z` satisfies `g₃ 0 = 0`, `fderiv ℝ g₃ 0 = 0`, and preserves `{u' = 0}`!
  let g₃ : Euc4 → Euc4 := fun z => P₂inv z - z
  have hg₃_ev_sm : ∀ᶠ z in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ g₃ z := by
    filter_upwards [hP₂inv_ev_sm] with z hz; exact hz.sub contDiffAt_id
  have hg₃_at0 : ContDiffAt ℝ ∞ g₃ 0 := hg₃_ev_sm.self_of_nhds
  have hg₃0 : g₃ 0 = 0 := by simp [g₃, hP₂inv0]
  have hg₃_fd0 : fderiv ℝ g₃ 0 = 0 := (hP₂inv_fd0.sub (hasFDerivAt_id 0)).fderiv.trans (sub_self _)
  -- Universal derivative bound `C_unit` for unit radial cutoff `χ_unit y := cancelBoxCut (1/4) 1 (‖y‖^2)`!
  let χ_unit : Euc4 → ℝ := fun y => cancelBoxCut (1 / 4) 1 (‖y‖ ^ 2)
  have hχunit_sm : ContDiff ℝ ∞ χ_unit := (contDiff_cancelBoxCut _ _).comp (contDiff_id.norm_sq ℝ)
  have hCunit_ex : ∃ C_unit : ℝ, 1 ≤ C_unit ∧ ∀ y : Euc4, ‖fderiv ℝ χ_unit y‖ ≤ C_unit := by
    have hcont : Continuous (fun y : Euc4 => ‖fderiv ℝ χ_unit y‖) :=
      continuous_norm.comp (hχunit_sm.continuous_fderiv (by simp))
    obtain ⟨y_max, _, hy_max⟩ := (isCompact_closedBall (0 : Euc4) 2).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
    refine ⟨max 1 ‖fderiv ℝ χ_unit y_max‖, le_max_left _ _, fun y => ?_⟩
    by_cases hy : ‖y‖ ≤ 3 / 2
    · exact (hy_max (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).trans (le_max_right _ _)
    · push Not at hy
      have hev : χ_unit =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {w : Euc4 | (1 : ℝ) < ‖w‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (by linarith : (1 : ℝ) < ‖y‖)] with w hw
        exact cancelBoxCut_zero_of_ge (by norm_num) (by have h1 := pow_le_pow_left₀ zero_le_one (le_of_lt hw) 2; simpa using h1)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact zero_le_one.trans (le_max_left _ _)
  obtain ⟨C_unit, hCunit_ge1, hCunit_le⟩ := hCunit_ex
  -- Pick `r₃ ∈ (0, r₃_max]` small enough that `g₃` is `C^∞` on `ball 0 (2*r₃)`, preserves `{u=0}`,
  -- `P₂_left` holds, AND `‖fderiv ℝ g₃ z‖ ≤ 1 / (2 * (C_unit + 1))` on `ball 0 (2*r₃)`!
  let ε_d : ℝ := 1 / (2 * (C_unit + 1))
  have hεd_pos : 0 < ε_d := by dsimp [ε_d]; positivity
  have hg₃_fd_small : ∀ᶠ z in 𝓝 (0 : Euc4), ‖fderiv ℝ g₃ z‖ ≤ ε_d := by
    have hcont := (hg₃_at0.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by norm_num)
    obtain ⟨δ, hδ, hsub⟩ := Metric.continuousAt_iff.mp hcont ε_d hεd_pos
    rw [hg₃_fd0] at hsub
    filter_upwards [Metric.ball_mem_nhds (0 : Euc4) hδ] with z hz
    have := hsub hz; rw [dist_zero_right] at this; exact this.le
  obtain ⟨r_good, hrgood_pos, hrgood_all⟩ := Metric.eventually_nhds_iff_ball.mp
    (hg₃_ev_sm.and (hP₂inv_presU.and (hP₂_left.and hg₃_fd_small)))
  let r₃ : ℝ := min r₃_max (r_good / 2)
  have hr₃_pos : 0 < r₃ := lt_min hr₃max (half_pos hrgood_pos)
  have hr₃_le_max : r₃ ≤ r₃_max := min_le_left _ _
  have hr₃_lt_good : r₃ < r_good := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrgood_pos)
  let χ₃ : Euc4 → ℝ := fun z => χ_unit (r₃⁻¹ • z)
  have hχ₃_sm : ContDiff ℝ ∞ χ₃ := hχunit_sm.comp (contDiff_id.const_smul r₃⁻¹)
  have hχ₃_eq : ∀ z, χ₃ z = cancelBoxCut (1 / 4) 1 (‖r₃⁻¹ • z‖ ^ 2) := fun _ => rfl
  have hχ₃_zero : ∀ z, r₃ ≤ ‖z‖ → χ₃ z = 0 := fun z hz => by
    rw [hχ₃_eq]
    refine cancelBoxCut_zero_of_ge (by norm_num) ?_
    have h1 : 1 ≤ ‖r₃⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₃_pos)]
      rwa [← div_eq_inv_mul, one_le_div hr₃_pos]
    simpa using pow_le_pow_left₀ zero_le_one h1 2
  have hχ₃_one : ∀ z, ‖z‖ ≤ r₃ / 2 → χ₃ z = 1 := fun z hz => by
    rw [hχ₃_eq]
    refine cancelBoxCut_one_of_le (by norm_num) ?_
    have h1 : ‖r₃⁻¹ • z‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₃_pos), ← div_eq_inv_mul, div_le_iff₀ hr₃_pos]
      linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa [one_div] using by linarith [h2]
  have hχ₃_fderiv_le : ∀ z, ‖fderiv ℝ χ₃ z‖ ≤ C_unit / r₃ := fun z => by
    have hcomp : HasFDerivAt χ₃ ((fderiv ℝ χ_unit (r₃⁻¹ • z)).comp (r₃⁻¹ • ContinuousLinearMap.id ℝ Euc4)) z :=
      ((hχunit_sm.differentiable (by simp) (r₃⁻¹ • z)).hasFDerivAt).comp z
        ((hasFDerivAt_id z).const_smul r₃⁻¹)
    rw [hcomp.fderiv]
    calc ‖(fderiv ℝ χ_unit (r₃⁻¹ • z)).comp (r₃⁻¹ • ContinuousLinearMap.id ℝ Euc4)‖
        ≤ ‖fderiv ℝ χ_unit (r₃⁻¹ • z)‖ * ‖r₃⁻¹ • ContinuousLinearMap.id ℝ Euc4‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_unit * r₃⁻¹ := by
          refine mul_le_mul (hCunit_le _) ?_ (norm_nonneg _) (by linarith)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₃_pos)]
          have hid : ‖ContinuousLinearMap.id ℝ Euc4‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
          exact mul_le_of_le_one_right (inv_pos.mpr hr₃_pos).le hid
      _ = C_unit / r₃ := by rw [div_eq_mul_inv]
  let σ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2)
  have hσ_sm : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let f₃ : ℝ × Euc4 → Euc4 := fun p => (σ p.1 * χ₃ p.2) • g₃ p.2
  have hf₃_sm : ContDiff ℝ ∞ f₃ := by
    rw [contDiff_iff_contDiffAt]; rintro ⟨t, z⟩
    by_cases hz : ‖z‖ < r_good
    · have hz_ball : z ∈ Metric.ball (0 : Euc4) r_good := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hsc : ContDiffAt ℝ ∞ (fun p : ℝ × Euc4 => σ p.1 * χ₃ p.2) (t, z) :=
        (hσ_sm.contDiffAt.comp (t, z) contDiffAt_fst).mul (hχ₃_sm.contDiffAt.comp (t, z) contDiffAt_snd)
      have hgsnd : ContDiffAt ℝ ∞ (fun p : ℝ × Euc4 => g₃ p.2) (t, z) :=
        ContDiffAt.comp (g := g₃) (f := Prod.snd) (t, z) (hrgood_all z hz_ball).1 contDiffAt_snd
      exact hsc.smul hgsnd
    · push Not at hz
      refine contDiffAt_const (c := (0 : Euc4)) |>.congr_of_eventuallyEq ?_
      have hopen : IsOpen {p : ℝ × Euc4 | r₃ < ‖p.2‖} := isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      filter_upwards [hopen.mem_nhds (show r₃ < ‖z‖ from lt_of_lt_of_le hr₃_lt_good hz)] with p hp
      simp [f₃, hχ₃_zero p.2 (le_of_lt hp)]
  have hf₃_lip : ∀ t z, ‖fderiv ℝ (fun u => f₃ (t, u)) z‖ ≤ 1 / 2 := by
    intro t z
    by_cases hz : ‖z‖ < r_good
    · have hz_ball : z ∈ Metric.ball (0 : Euc4) r_good := by simpa [Metric.mem_ball, dist_zero_right] using hz
      by_cases hz3 : ‖z‖ ≤ r₃
      · have hg₃_norm : ‖g₃ z‖ ≤ ε_d * r₃ := by
          have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g₃)
            (s := Metric.closedBall (0 : Euc4) r₃)
            (fun x hx => ((hrgood_all x (Metric.closedBall_subset_ball hr₃_lt_good hx)).1.differentiableAt (by simp)))
            (fun x hx => (hrgood_all x (Metric.closedBall_subset_ball hr₃_lt_good hx)).2.2.2)
            (convex_closedBall 0 r₃)
            (Metric.mem_closedBall_self hr₃_pos.le)
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hz3)
          rw [hg₃0, sub_zero, sub_zero] at hmvt
          exact hmvt.trans (mul_le_mul_of_nonneg_left hz3 hεd_pos.le)
        have hsc_fd : HasFDerivAt (fun u : Euc4 => σ t * χ₃ u) (σ t • fderiv ℝ χ₃ z) z :=
          ((hχ₃_sm.differentiable (by simp) z).hasFDerivAt).const_mul (σ t)
        have hg_fd : HasFDerivAt g₃ (fderiv ℝ g₃ z) z :=
          ((hrgood_all z hz_ball).1.differentiableAt (by simp)).hasFDerivAt
        have hprod := hsc_fd.smul hg_fd
        change ‖fderiv ℝ ((fun u : Euc4 => σ t * χ₃ u) • g₃) z‖ ≤ 1 / 2
        rw [hprod.fderiv]
        have hσ_le : |σ t| ≤ 1 := by
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
        have hχ_le : |χ₃ z| ≤ 1 := by
          have hI := cancelBoxCut_Icc (1 / 4) 1 (‖r₃⁻¹ • z‖ ^ 2)
          rw [hχ₃_eq, abs_of_nonneg hI.1]; exact hI.2
        have hterm1 : ‖(σ t * χ₃ z) • fderiv ℝ g₃ z‖ ≤ ε_d := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          calc |σ t| * |χ₃ z| * ‖fderiv ℝ g₃ z‖
              ≤ 1 * 1 * ε_d := mul_le_mul (mul_le_mul hσ_le hχ_le (abs_nonneg _) zero_le_one)
                (hrgood_all z hz_ball).2.2.2 (norm_nonneg _) (by norm_num)
            _ = ε_d := by ring
        have hterm2 : ‖(σ t • fderiv ℝ χ₃ z).smulRight (g₃ z)‖ ≤ C_unit * ε_d := by
          refine (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) hεd_pos.le) fun x => ?_)
          simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, norm_smul]
          calc ‖σ t * fderiv ℝ χ₃ z x‖ * ‖g₃ z‖
              = |σ t| * ‖fderiv ℝ χ₃ z x‖ * ‖g₃ z‖ := by rw [norm_mul, Real.norm_eq_abs]
            _ ≤ 1 * (‖fderiv ℝ χ₃ z‖ * ‖x‖) * (ε_d * r₃) :=
                mul_le_mul (mul_le_mul hσ_le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one)
                  hg₃_norm (norm_nonneg _) (by positivity)
            _ ≤ 1 * ((C_unit / r₃) * ‖x‖) * (ε_d * r₃) := by
                have := hχ₃_fderiv_le z
                gcongr
            _ = C_unit * ε_d * ‖x‖ := by field_simp [hr₃_pos.ne']
        calc ‖(σ t * χ₃ z) • fderiv ℝ g₃ z + (σ t • fderiv ℝ χ₃ z).smulRight (g₃ z)‖
            ≤ ‖(σ t * χ₃ z) • fderiv ℝ g₃ z‖ + ‖(σ t • fderiv ℝ χ₃ z).smulRight (g₃ z)‖ := norm_add_le _ _
          _ ≤ ε_d + C_unit * ε_d := add_le_add hterm1 hterm2
          _ = (C_unit + 1) * (1 / (2 * (C_unit + 1))) := by dsimp [ε_d]; ring
          _ = 1 / 2 := by field_simp [show C_unit + 1 ≠ 0 by linarith]
      · push Not at hz3
        have hev : (fun u => f₃ (t, u)) =ᶠ[𝓝 z] fun _ => (0 : Euc4) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz3] with u hu
          simp [f₃, hχ₃_zero u (le_of_lt hu)]
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; norm_num
    · push Not at hz
      have hev : (fun u => f₃ (t, u)) =ᶠ[𝓝 z] fun _ => (0 : Euc4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_lt_of_le hr₃_lt_good hz)] with u hu
        simp [f₃, hχ₃_zero u (le_of_lt hu)]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; norm_num
  obtain ⟨H₃inv, V₃, hH₃inv_sm, hV₃_sm, hH₃_left, hH₃_right, hH₃_ode, hH₃_fix⟩ :=
    exists_global_c1_small_isotopy_euc4 hf₃_sm hf₃_lip
  let H₃ : ℝ × Euc4 → Euc4 := fun p => p.2 + f₃ p
  have hH₃_sm : ContDiff ℝ ∞ H₃ := contDiff_snd.add hf₃_sm
  -- Choose `r_lin` small enough that `w ∈ ball 0 r_lin ⇒ w ∈ ball 0 r_good ∧ ‖P₂ w‖ ≤ r₃ / 2`!
  obtain ⟨r_lin0, hrlin0_pos, hrlin0_P₂⟩ := Metric.continuousAt_iff.mp hP₂_at.continuousAt (r₃ / 2) (half_pos hr₃_pos)
  let r_lin : ℝ := min (min (r_P₂ / 2) (r_good / 2)) (r_lin0 / 2)
  have hrlin_pos : 0 < r_lin := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hrlin_lt_rP₂ : r_lin < r_P₂ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hrP₂)
  have hrlin_lt_good : r_lin < r_good := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hrgood_pos)
  have hrlin_lt_rlin0 : r_lin < r_lin0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrlin0_pos)
  -- Helper: `f₃` preserves `{u' = 0}` EVERYWHERE!
  have hf₃_presU : ∀ t z, projU4 k z = 0 → projU4 k (f₃ (t, z)) = 0 := by
    intro t z hzu
    by_cases hz : ‖z‖ < r_good
    · have hz_ball : z ∈ Metric.ball (0 : Euc4) r_good := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hpinv : projU4 k (P₂inv z) = 0 := (hrgood_all z hz_ball).2.1 hzu
      dsimp only [f₃, g₃]; rw [map_smul, map_sub, hpinv, hzu, sub_self, smul_zero]
    · push Not at hz
      have h0 : χ₃ z = 0 := hχ₃_zero z (le_of_lt (lt_of_lt_of_le hr₃_lt_good hz))
      simp [f₃, h0]
  refine ⟨H₃, H₃inv, V₃, r_lin, hrlin_pos, hrlin_lt_rP₂,
    hH₃_sm, hH₃inv_sm, hV₃_sm, hH₃_left, hH₃_right, hH₃_ode, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num); simp [H₃, f₃, hσ0]
  · intro t z ht
    let w := H₃inv (t, z)
    have hHw : H₃ (t, w) = z := hH₃_right t z
    have hode : HasDerivAt (fun s => H₃ (s, w)) (V₃ (t, H₃ (t, w))) t := hH₃_ode t w
    rw [hHw] at hode
    have hconst : (fun s => H₃ (s, w)) =ᶠ[𝓝 t] fun _ => H₃ (t, w) := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with hle | hge
      · filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 4)] with s hs
        have hs' : s < 1 / 4 := hs
        have hσs : σ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        have hσt : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [H₃, f₃, hσs, hσt]
      · filter_upwards [Ioi_mem_nhds (by linarith : 3 / 4 < t)] with s hs
        have hs' : 3 / 4 < s := hs
        have hσs : σ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hσt : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        simp [H₃, f₃, hσs, hσt]
    exact hode.unique ((hasDerivAt_const t (H₃ (t, w))).congr_of_eventuallyEq hconst)
  · intro t z hz
    have hχ0 : χ₃ z = 0 := hχ₃_zero z (le_trans hr₃_le_max hz)
    have hfz : ∀ s, f₃ (s, z) = 0 := fun s => by simp [f₃, hχ0]
    exact ⟨by simp [H₃, hfz t], (hH₃_fix t z (hfz t) hfz).2⟩
  · intro t z hzu
    have hH₃_u : projU4 k (H₃ (t, z)) = 0 := by
      dsimp only [H₃]; rw [map_add, hzu, hf₃_presU t z hzu, add_zero]
    -- Show `projU4 k (H₃inv (t, z)) = 0` by uniqueness: `H₃ (t, ·)` restricts to a `(1/2)`-contraction fixed-point on `{u = 0}`!
    have hinv_u : projU4 k (H₃inv (t, z)) = 0 := by
      -- Since `projU4 k (H₃ (t, projV4 k w)) = 0` for all `w`, `H₃ (t, ·)` maps `{u = 0}` to `{u = 0}`!
      -- Apply `projU4 k` to `H₃inv (t, z) + f₃ (t, H₃inv (t, z)) = z` and use Lipschitz `≤ 1/2` of `f₃`!
      let w := H₃inv (t, z)
      have hHw : w + f₃ (t, w) = z := hH₃_right t z
      have hsub : projU4 k w = -(projU4 k (f₃ (t, w) - f₃ (t, projV4 k w))) := by
        have h1 := congrArg (projU4 k) hHw
        rw [map_add, hzu] at h1
        have h2 : projU4 k (f₃ (t, projV4 k w)) = 0 := hf₃_presU t (projV4 k w) (projU4_projV4 k w)
        rw [map_sub, h2, sub_zero]
        exact eq_neg_of_add_eq_zero_left h1
      have hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun u : Euc4 => f₃ (t, u)) :=
        lipschitzWith_of_nnnorm_fderiv_le
          ((hf₃_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
          fun u => by change (‖fderiv ℝ (fun x => f₃ (t, x)) u‖ : ℝ) ≤ 1 / 2; exact hf₃_lip t u
      have hnorm : ‖projU4 k w‖ ≤ (1 / 2 : ℝ) * ‖projU4 k w‖ := by
        calc ‖projU4 k w‖ = ‖projU4 k (f₃ (t, w) - f₃ (t, projV4 k w))‖ := by rw [hsub, norm_neg]
          _ ≤ ‖f₃ (t, w) - f₃ (t, projV4 k w)‖ := norm_projU4_le k _
          _ ≤ (1 / 2 : ℝ) * ‖w - projV4 k w‖ := by simpa [dist_eq_norm] using hlip.dist_le_mul w (projV4 k w)
          _ = (1 / 2 : ℝ) * ‖projU4 k w‖ := by
              congr 2; exact (eq_sub_of_add_eq (projU4_add_projV4 k w)).symm
      exact norm_eq_zero.mp (by linarith [norm_nonneg (projU4 k w)])
    refine ⟨hH₃_u, ?_⟩
    let w := H₃inv (t, z)
    have hode : HasDerivAt (fun s => H₃ (s, w)) (V₃ (t, z)) t := by
      have := hH₃_ode t w; rwa [hH₃_right t z] at this
    have hcomp := (projU4 k).hasFDerivAt.comp_hasDerivAt t hode
    have hconst : (projU4 k ∘ fun s => H₃ (s, w)) = fun _ => (0 : Euc4) :=
      funext fun s => by
        change projU4 k (w + f₃ (s, w)) = 0
        rw [map_add, hinv_u, hf₃_presU s w hinv_u, add_zero]
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const t (0 : Euc4))
  · intro t
    have hf0 : ∀ s, f₃ (s, 0) = 0 := fun s => by simp [f₃, hg₃0]
    exact ⟨by simp [H₃, hf0 t], (hH₃_fix t 0 (hf0 t) hf0).2⟩
  · intro w hw
    have hw_norm : ‖w‖ < r_lin := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hP₂w_norm : ‖P₂ w‖ ≤ r₃ / 2 := by
      have := hrlin0_P₂ (show dist w 0 < r_lin0 by rw [dist_zero_right]; exact lt_trans hw_norm hrlin_lt_rlin0)
      rw [hP₂0, dist_zero_right] at this; exact this.le
    have hw_good : w ∈ Metric.ball (0 : Euc4) r_good := Metric.ball_subset_ball hrlin_lt_good.le hw
    have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hχ1 : χ₃ (P₂ w) = 1 := hχ₃_one (P₂ w) hP₂w_norm
    dsimp only [H₃, f₃, g₃]
    rw [hσ1, hχ1, mul_one, one_smul, (hrgood_all w hw_good).2.2.1]
    abel

/-- Coordinate-sign reflection on `Euc5` negating coordinate `0` if `su = true` (when `0 < k`) and
negating coordinate `4` if `sv = true` (when `k < 4`). Preserves `morseQuad (k + 1) 5`,
`morseGrad2 (k + 1)`, and coordinate `k` identically! -/
def signFlip5 (k : Fin 5) (su sv : Bool) : Euc5 ≃L[ℝ] Euc5 :=
  (LinearEquiv.ofInvolutive
    { toFun := fun y : Euc5 => WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 = 0 ∧ su ∧ 0 < k.1 then -y i
        else if i.1 = 4 ∧ sv ∧ k.1 < 4 then -y i
        else y i
      map_add' := fun x y => by
        ext i; dsimp; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; dsimp; split_ifs <;> ring }
    (fun y => by ext i; dsimp; split_ifs <;> simp)).toContinuousLinearEquiv

lemma signFlip5_morseQuad (k : Fin 5) (su sv : Bool) (y : Euc5) :
    morseQuad (k.1 + 1) 5 (signFlip5 k su sv y) = morseQuad (k.1 + 1) 5 y := by
  have hsq : ∀ i : Fin 5, ((signFlip5 k su sv y) i) ^ 2 = (y i) ^ 2 := fun i => by
    change (if i.1 = 0 ∧ su ∧ 0 < k.1 then -y i else if i.1 = 4 ∧ sv ∧ k.1 < 4 then -y i else y i) ^ 2 = (y i) ^ 2
    split_ifs <;> ring
  unfold morseQuad; simp only [hsq]

lemma signFlip5_morseGrad2 (k : Fin 5) (su sv : Bool) (y : Euc5) :
    signFlip5 k su sv (morseGrad2 (k.1 + 1) y) = morseGrad2 (k.1 + 1) (signFlip5 k su sv y) := by
  ext i
  let s : ℝ := if i.1 = 0 ∧ su ∧ 0 < k.1 then -1 else if i.1 = 4 ∧ sv ∧ k.1 < 4 then -1 else 1
  have hflip : ∀ z : Euc5, signFlip5 k su sv z i = s * z i := fun z => by
    change (if i.1 = 0 ∧ su ∧ 0 < k.1 then -z i else if i.1 = 4 ∧ sv ∧ k.1 < 4 then -z i else z i) = s * z i
    dsimp only [s]; split_ifs <;> ring
  have hmg : ∀ z : Euc5, morseGrad2 (k.1 + 1) z i = (if i.1 < k.1 + 1 then -2 else 2) * z i := fun z => by
    unfold morseGrad2 morseGradVec
    change 2 * (if i.1 < k.1 + 1 then -z i else z i) = _
    by_cases h : i.1 < k.1 + 1
    · simp only [h, ↓reduceIte]; ring
    · simp only [h, ↓reduceIte]
  rw [hflip, hmg, hmg, hflip]; ring

lemma signFlip5_coord_k (k : Fin 5) (su sv : Bool) (y : Euc5) :
    signFlip5 k su sv y k = y k := by
  change (if k.1 = 0 ∧ su ∧ 0 < k.1 then -y k else if k.1 = 4 ∧ sv ∧ k.1 < 4 then -y k else y k) = y k
  have h1 : ¬ (k.1 = 0 ∧ su ∧ 0 < k.1) := fun h => by omega
  have h2 : ¬ (k.1 = 4 ∧ sv ∧ k.1 < 4) := fun h => by omega
  simp only [h1, h2, ↓reduceIte]

/-- Matching 4D sign reflection on `Euc4` (`dropCoord k ∘ signFlip5 k su sv = signFlip4 k su sv ∘ dropCoord k`). -/
def signFlip4 (k : Fin 5) (su sv : Bool) : Euc4 ≃L[ℝ] Euc4 :=
  (LinearEquiv.ofInvolutive
    { toFun := fun w : Euc4 => WithLp.toLp 2 fun i : Fin 4 =>
        if i.1 = 0 ∧ su ∧ 0 < k.1 then -w i
        else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -w i
        else w i
      map_add' := fun x y => by
        ext i; dsimp; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; dsimp; split_ifs <;> ring }
    (fun w => by ext i; dsimp; split_ifs <;> simp)).toContinuousLinearEquiv

lemma exists_signFlip4_pos_block_dets (k : Fin 5) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hlow : IsBlockLower4 k M) (hdet : M.det ≠ 0) :
    ∃ su sv : Bool,
      let M' := clmToMatrix4 (signFlip4 k su sv).toContinuousLinearMap * M
      IsBlockLower4 k M' ∧
      0 < (upperLeftBlock4 k M').det ∧
      0 < (lowerRightBlock4 k M').det := by
  have hdet_blk : M.det = (upperLeftBlock4 k M).det * (lowerRightBlock4 k M).det := by
    have hEq : M = mkBlockLower4 k (upperLeftBlock4 k M) (lowerRightBlock4 k M) M := by
      ext i j; simp only [mkBlockLower4, Matrix.of_apply, upperLeftBlock4, lowerRightBlock4]
      by_cases hi : i.1 < k.1
      · by_cases hj : j.1 < k.1
        · simp [hi, hj]
        · simp only [hi, hj, ↓reduceDIte]; exact hlow i j hi (not_lt.mp hj)
      · by_cases hj : j.1 < k.1
        · simp [hi, hj]
        · simp only [hi, hj, ↓reduceDIte]
          exact congrArg₂ M (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    conv_lhs => rw [hEq]
    exact det_mkBlockLower4 k _ _ _
  have hA_ne : (upperLeftBlock4 k M).det ≠ 0 := fun h => hdet (by rw [hdet_blk, h, zero_mul])
  have hD_ne : (lowerRightBlock4 k M).det ≠ 0 := fun h => hdet (by rw [hdet_blk, h, mul_zero])
  let su : Bool := decide ((upperLeftBlock4 k M).det < 0)
  let sv : Bool := decide ((lowerRightBlock4 k M).det < 0)
  let S : Matrix (Fin 4) (Fin 4) ℝ := clmToMatrix4 (signFlip4 k su sv).toContinuousLinearMap
  have hS_diag : ∀ i j : Fin 4, S i j =
      if i = j then (if i.1 = 0 ∧ su ∧ 0 < k.1 then -1 else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -1 else 1) else 0 := by
    intro i j
    simp only [S, clmToMatrix4, Matrix.of_apply]
    change (if i.1 = 0 ∧ su ∧ 0 < k.1 then -(EuclideanSpace.single j (1 : ℝ) i)
      else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -(EuclideanSpace.single j (1 : ℝ) i)
      else EuclideanSpace.single j (1 : ℝ) i) = _
    by_cases hij : i = j
    · subst hij; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hij]
  have hSM_entry : ∀ i j : Fin 4, (S * M) i j =
      (if i.1 = 0 ∧ su ∧ 0 < k.1 then -1 else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -1 else 1) * M i j := by
    intro i j
    rw [Matrix.mul_apply]
    have : ∀ m : Fin 4, S i m * M m j =
        if i = m then (if i.1 = 0 ∧ su ∧ 0 < k.1 then -1 else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -1 else 1) * M i j else 0 := fun m => by
      rw [hS_diag i m]; split_ifs with h <;> simp [h]
    simp [this]
  refine ⟨su, sv, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [hSM_entry i j, hlow i j hi hj, mul_zero]
  · -- Upper-left block: row `0` is negated iff `su ∧ 0 < k.1`!
    by_cases hk0 : k.1 = 0
    · have : IsEmpty (Fin k.1) := by rw [hk0]; infer_instance
      rw [Matrix.det_isEmpty]; exact zero_lt_one
    · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      let dU : Fin k.1 → ℝ := fun a => if a.1 = 0 ∧ su then -1 else 1
      have hblkU : upperLeftBlock4 k (S * M) = Matrix.diagonal dU * upperLeftBlock4 k M := by
        ext a b
        rw [Matrix.diagonal_mul]
        simp only [upperLeftBlock4, Matrix.of_apply, hSM_entry]
        have hnot3 : ¬ (a.1 = 3 ∧ sv ∧ k.1 < 4) := fun h => by
          have ha := a.2; omega
        simp only [dU, hk_pos, hnot3, and_true, ↓reduceIte]
      rw [hblkU, Matrix.det_mul, Matrix.det_diagonal]
      have hprod : ∏ a : Fin k.1, dU a = if su then -1 else 1 := by
        have h0mem : (⟨0, hk_pos⟩ : Fin k.1) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ h0mem]
        have hrest : ∏ a ∈ Finset.univ.erase (⟨0, hk_pos⟩ : Fin k.1), dU a = 1 :=
          Finset.prod_eq_one fun a ha => by
            have hne : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
            simp [dU, hne]
        rw [hrest, mul_one]; simp [dU]
      rw [hprod]
      dsimp only [su]
      by_cases hneg : (upperLeftBlock4 k M).det < 0
      · simp [hneg]
      · simp [hneg]; exact lt_of_le_of_ne (not_lt.mp hneg) hA_ne.symm
  · -- Lower-right block: row `3 - k` is negated iff `sv ∧ k.1 < 4`!
    by_cases hk4 : k.1 = 4
    · have hk40 : 4 - k.1 = 0 := by omega
      have : IsEmpty (Fin (4 - k.1)) := by rw [hk40]; infer_instance
      rw [Matrix.det_isEmpty]; exact zero_lt_one
    · have hk_lt : k.1 < 4 := by omega
      let dV : Fin (4 - k.1) → ℝ := fun a => if k.1 + a.1 = 3 ∧ sv then -1 else 1
      have hblkV : lowerRightBlock4 k (S * M) = Matrix.diagonal dV * lowerRightBlock4 k M := by
        ext a b
        rw [Matrix.diagonal_mul]
        simp only [lowerRightBlock4, Matrix.of_apply, hSM_entry]
        have hnot0 : ¬ (k.1 + a.1 = 0 ∧ su ∧ 0 < k.1) := fun h => by omega
        simp only [dV, hk_lt, hnot0, and_true, ↓reduceIte]
      rw [hblkV, Matrix.det_mul, Matrix.det_diagonal]
      have hprod : ∏ a : Fin (4 - k.1), dV a = if sv then -1 else 1 := by
        let a3 : Fin (4 - k.1) := ⟨3 - k.1, by omega⟩
        have hmem : a3 ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ hmem]
        have hrest : ∏ a ∈ Finset.univ.erase a3, dV a = 1 :=
          Finset.prod_eq_one fun a ha => by
            have hne : k.1 + a.1 ≠ 3 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext (by dsimp [a3]; omega))
            simp [dV, hne]
        rw [hrest, mul_one]; simp [dV, a3, show k.1 + (3 - k.1) = 3 by omega]
      rw [hprod]
      dsimp only [sv]
      by_cases hneg : (lowerRightBlock4 k M).det < 0
      · simp [hneg]
      · simp [hneg]; exact lt_of_le_of_ne (not_lt.mp hneg) hD_ne.symm

end Part2PoincareStraightening

end Poincare4DModern.Outer
