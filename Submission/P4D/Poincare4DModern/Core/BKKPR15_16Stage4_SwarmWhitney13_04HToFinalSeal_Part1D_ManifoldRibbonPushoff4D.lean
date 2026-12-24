import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1C_RibbonPushoffAndFill4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10B1_SubdiscPipeAndPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 1D) — Transverse Graph Straightening & Local Ribbon Filling Homotopies

Provides:
1. **Section 1 — Local Transverse Graph Extraction & `v`-Preserving Straightening (`swarmW13_exists_straighten_graph_euc4`, `swarmW13_exists_local_graph_of_transverse`)**:
   - Extracts a local `C^∞` transverse graph `u = g v` via IFT whenever a smooth 2-disc meets
     a regular framed disc core `M_B.core` transversely at `(p₀, 0)`.
   - Straightens `(g v, v) ↦ (p₀, v)` on `‖v‖ ≤ ρ_v / 2` via a globally `C^∞`, `v`-preserving
     compactly supported shear diffeomorphism `S : Euc4 ≃ₜ Euc4` proved bijective via Banach's
     contraction theorem (`ContractingWith.exists_fixedPoint`)!
2. **Section 2 — Local Ribbon Filling Homotopies (`swarmW13_sym_ribbonB_homotopy`, `swarmW13_sym_ribbonA_homotopy`)**:
   - Packages `symCore_ribbon{B,A}_segHomotopy` (Part 1C) + punctured `S²` homotopy + convex
     `M_{B,A}.framing` contraction directly into `SwarmW09BParallelHomotopyData` for every `±M_{B,A}`
     opposite-sign intersection pair created by piping into `SwarmW13SymContractionSphere`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Local Transverse Graph Extraction & `v`-Preserving Straightening Diffeomorphism -/

section GraphStraightening

private lemma euc4FstCLM_apply_prod (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
  ext i; fin_cases i <;> rfl

private lemma euc4SndCLM_apply_prod (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
  ext i; fin_cases i <;> rfl

/-- Radial `C^∞` plateau bump on `Euc 2`: equals `1` on `‖x - c‖ ≤ r/2`, `0` on `‖x - c‖ ≥ r`,
and takes values in `[0, 1]`. -/
def symRadBump2D (c : Euc 2) (r : ℝ) (x : Euc 2) : ℝ :=
  Real.smoothTransition ((r ^ 2 - ‖x - c‖ ^ 2) / (3 / 4 * r ^ 2))

lemma contDiff_symRadBump2D (c : Euc 2) (r : ℝ) : ContDiff ℝ ∞ (symRadBump2D c r) := by
  have hsq : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x - c‖ ^ 2) := by
    have heq : (fun x : Euc 2 => ‖x - c‖ ^ 2) = fun x => (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := by
      funext x
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsq).div_const _)

lemma symRadBump2D_mem_Icc (c : Euc 2) (r : ℝ) (x : Euc 2) :
    0 ≤ symRadBump2D c r x ∧ symRadBump2D c r x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma symRadBump2D_eq_one {c x : Euc 2} {r : ℝ} (hr : 0 < r) (hx : ‖x - c‖ ≤ r / 2) :
    symRadBump2D c r x = 1 := by
  unfold symRadBump2D
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity)]
  have hsq : ‖x - c‖ ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [norm_nonneg (x - c)]
  nlinarith

lemma symRadBump2D_eq_zero {c x : Euc 2} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x - c‖) :
    symRadBump2D c r x = 0 := by
  unfold symRadBump2D
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - c)]) (by positivity)

lemma symRadBump2D_fderiv_bounded (c : Euc 2) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Euc 2, ‖fderiv ℝ (symRadBump2D c r) x‖ ≤ B := by
  have hcd := contDiff_symRadBump2D c r
  have hcont : Continuous (fun x : Euc 2 => ‖fderiv ℝ (symRadBump2D c r) x‖) :=
    (hcd.continuous_fderiv (by simp)).norm
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall c (r + 1)).exists_isMaxOn
    ⟨c, mem_closedBall_self (by linarith)⟩ hcont.continuousOn
  refine ⟨max ‖fderiv ℝ (symRadBump2D c r) x₀‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  by_cases hmem : x ∈ Metric.closedBall c (r + 1)
  · exact (hx₀ hmem).trans (le_max_left _ _)
  · have hgt : r < ‖x - c‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem; linarith
    have hev : symRadBump2D c r =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt] with y hy
      exact symRadBump2D_eq_zero hr (le_of_lt hy)
    rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- **Global `C^∞` `v`-Preserving Graph-Straightening Diffeomorphism (`swarmW13_exists_straighten_graph_euc4`)**:
Given any `g : Euc 2 → Euc 2` smooth on `Metric.ball 0 ρ_g` with `g 0 = p₀`, and any
`δ_u > 0`, `ρ_max > 0`, chooses `ρ_v ∈ (0, min (ρ_g / 2) ρ_max]` and builds a global `C^∞`
diffeomorphism `S : Euc4 ≃ₜ Euc4` that:
- preserves `v` identically (`euc4SndCLM (S z) = euc4SndCLM z`),
- straightens `(g v, v) ↦ (p₀, v)` for ALL `‖v‖ ≤ ρ_v / 2`,
- equals `id` pointwise whenever `δ_u ≤ ‖u - p₀‖` OR `ρ_v ≤ ‖v‖`! -/
theorem swarmW13_exists_straighten_graph_euc4
    {g : Euc 2 → Euc 2} {p₀ : Euc 2} {ρ_g δ_u ρ_max : ℝ}
    (hρg : 0 < ρ_g) (hδu : 0 < δ_u) (hρmax : 0 < ρ_max)
    (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) ρ_g))
    (hg0 : g 0 = p₀) :
    ∃ (ρ_v : ℝ) (S : Euc4 ≃ₜ Euc4),
      0 < ρ_v ∧ ρ_v ≤ min (ρ_g / 2) ρ_max ∧
      ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ S.symm ∧
      (∀ z : Euc4, euc4SndCLM (S z) = euc4SndCLM z ∧ euc4SndCLM (S.symm z) = euc4SndCLM z) ∧
      (∀ v : Euc 2, ‖v‖ ≤ ρ_v / 2 → S (euc2ProdToEuc4 (g v, v)) = euc2ProdToEuc4 (p₀, v)) ∧
      (∀ u v : Euc 2, (δ_u ≤ ‖u - p₀‖ ∨ ρ_v ≤ ‖v‖) →
        S (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) ∧
        S.symm (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) := by
  obtain ⟨B, hB_pos, hB⟩ := symRadBump2D_fderiv_bounded p₀ hδu
  have hg_cont0 : ContinuousAt g 0 :=
    hg_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρg))
  have hm_pos : 0 < min (δ_u / 2) (1 / (4 * B)) := lt_min (by positivity) (by positivity)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_spec⟩ := Metric.continuousAt_iff.mp hg_cont0 (min (δ_u / 2) (1 / (4 * B))) hm_pos
  let ρ_v : ℝ := min (min (ρ_g / 2) ρ_max) (ρ₁ / 2)
  have hρv_pos : 0 < ρ_v := lt_min (lt_min (by positivity) hρmax) (by positivity)
  have hρv_le : ρ_v ≤ min (ρ_g / 2) ρ_max := min_le_left _ _
  have hρv_lt_g : 5 / 4 * ρ_v < ρ_g := by
    have : ρ_v ≤ ρ_g / 2 := hρv_le.trans (min_le_left _ _); linarith
  have hρv_lt_1 : ρ_v < ρ₁ := by
    have : ρ_v ≤ ρ₁ / 2 := min_le_right _ _; linarith
  -- Globally `C^∞` truncated displacement `h(v) = symRadBump2D 0 ρ_v v • (g v - p₀)`:
  let h : Euc 2 → Euc 2 := fun v =>
    if ‖v‖ < 5 / 4 * ρ_v then symRadBump2D 0 ρ_v v • (g v - p₀) else 0
  have hh_zero : ∀ v : Euc 2, ρ_v ≤ ‖v‖ → h v = 0 := fun v hv => by
    dsimp only [h]
    split_ifs with hlt
    · rw [symRadBump2D_eq_zero hρv_pos (by simpa using hv), zero_smul]
    · rfl
  have hh_cd : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : ‖v‖ < 5 / 4 * ρ_v
    · have hball : Metric.ball (0 : Euc 2) (5 / 4 * ρ_v) ∈ 𝓝 v :=
        Metric.isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff] using hv)
      have hev : h =ᶠ[𝓝 v] fun w => symRadBump2D 0 ρ_v w • (g w - p₀) := by
        filter_upwards [hball] with w hw
        dsimp only [h]; rw [ite_eq_left (mem_ball_zero_iff.mp hw)]
      have hg_at : ContDiffAt ℝ ∞ g v :=
        hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by
          rw [mem_ball_zero_iff]; linarith))
      exact ((contDiff_symRadBump2D 0 ρ_v).contDiffAt.smul (hg_at.sub contDiffAt_const)).congr_of_eventuallyEq hev
    · push Not at hv
      have hopen : IsOpen {w : Euc 2 | ρ_v < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hmem : v ∈ {w : Euc 2 | ρ_v < ‖w‖} := by change ρ_v < ‖v‖; linarith
      have hev : h =ᶠ[𝓝 v] fun _ => (0 : Euc 2) := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        exact hh_zero w (le_of_lt hw)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hh_bound : ∀ v : Euc 2, ‖h v‖ ≤ 1 / (4 * B) := fun v => by
    by_cases hv : ‖v‖ < ρ_v
    · have hlt5 : ‖v‖ < 5 / 4 * ρ_v := by linarith
      have h1 : ‖g v - p₀‖ < 1 / (4 * B) := by
        have hdv := hρ₁_spec (by rw [dist_zero_right]; linarith : dist v 0 < ρ₁)
        rw [hg0, dist_eq_norm] at hdv
        exact lt_of_lt_of_le hdv (min_le_right _ _)
      dsimp only [h]; rw [ite_eq_left hlt5, norm_smul, Real.norm_of_nonneg (symRadBump2D_mem_Icc _ _ _).1]
      have hb1 := (symRadBump2D_mem_Icc 0 ρ_v v).2
      nlinarith [norm_nonneg (g v - p₀)]
    · rw [hh_zero v (not_lt.mp hv), norm_zero]; positivity
  -- Define `F(u, v) = (u - symRadBump2D p₀ δ_u u • h v, v)`:
  let F : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z - symRadBump2D p₀ δ_u (euc4FstCLM z) • h (euc4SndCLM z), euc4SndCLM z)
  have hF_cd : ContDiff ℝ ∞ F :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((euc4FstCLM.contDiff.sub
        (((contDiff_symRadBump2D p₀ δ_u).comp euc4FstCLM.contDiff).smul
          (hh_cd.comp euc4SndCLM.contDiff))).prodMk euc4SndCLM.contDiff)
  have hF_snd : ∀ z : Euc4, euc4SndCLM (F z) = euc4SndCLM z := fun z =>
    euc4SndCLM_apply_prod _ _
  -- For fixed `v`, `φ_v(u) = symRadBump2D p₀ δ_u u • h v` is `(1/4)`-Lipschitz!
  have hφ_lip : ∀ v : Euc 2,
      LipschitzWith (⟨1 / 4, by norm_num⟩ : NNReal) (fun u : Euc 2 => symRadBump2D p₀ δ_u u • h v) := fun v => by
    refine lipschitzWith_of_nnnorm_fderiv_le
      (((contDiff_symRadBump2D p₀ δ_u).smul contDiff_const).differentiable (by simp)) fun u => ?_
    change ‖fderiv ℝ (fun u : Euc 2 => symRadBump2D p₀ δ_u u • h v) u‖ ≤ 1 / 4
    have hfd : HasFDerivAt (fun u : Euc 2 => symRadBump2D p₀ δ_u u • h v)
        ((fderiv ℝ (symRadBump2D p₀ δ_u) u).smulRight (h v)) u :=
      ((contDiff_symRadBump2D p₀ δ_u).differentiable (by simp) u).hasFDerivAt.smul_const (h v)
    rw [hfd.fderiv]
    have hnorm : ‖(fderiv ℝ (symRadBump2D p₀ δ_u) u).smulRight (h v)‖ ≤
        ‖fderiv ℝ (symRadBump2D p₀ δ_u) u‖ * ‖h v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
      change ‖(fderiv ℝ (symRadBump2D p₀ δ_u) u w) • h v‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      have hop : |fderiv ℝ (symRadBump2D p₀ δ_u) u w| ≤ ‖fderiv ℝ (symRadBump2D p₀ δ_u) u‖ * ‖w‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ (symRadBump2D p₀ δ_u) u) w
      calc |fderiv ℝ (symRadBump2D p₀ δ_u) u w| * ‖h v‖
          ≤ (‖fderiv ℝ (symRadBump2D p₀ δ_u) u‖ * ‖w‖) * ‖h v‖ :=
            mul_le_mul_of_nonneg_right hop (norm_nonneg _)
        _ = ‖fderiv ℝ (symRadBump2D p₀ δ_u) u‖ * ‖h v‖ * ‖w‖ := by ring
    calc ‖(fderiv ℝ (symRadBump2D p₀ δ_u) u).smulRight (h v)‖
        ≤ ‖fderiv ℝ (symRadBump2D p₀ δ_u) u‖ * ‖h v‖ := hnorm
      _ ≤ B * (1 / (4 * B)) := mul_le_mul (hB u) (hh_bound v) (norm_nonneg _) hB_pos.le
      _ = 1 / 4 := by field_simp [hB_pos.ne']
  have hF_inj : Function.Injective F := by
    intro z₁ z₂ hEq
    have hsnd : euc4SndCLM z₁ = euc4SndCLM z₂ := by
      have := congrArg euc4SndCLM hEq; rwa [hF_snd, hF_snd] at this
    have hfst : euc4FstCLM z₁ - symRadBump2D p₀ δ_u (euc4FstCLM z₁) • h (euc4SndCLM z₁) =
        euc4FstCLM z₂ - symRadBump2D p₀ δ_u (euc4FstCLM z₂) • h (euc4SndCLM z₁) := by
      have h1 := congrArg euc4FstCLM hEq
      dsimp only [F] at h1
      rw [euc4FstCLM_apply_prod, euc4FstCLM_apply_prod, ← hsnd] at h1
      exact h1
    have hdiff : euc4FstCLM z₁ - euc4FstCLM z₂ =
        symRadBump2D p₀ δ_u (euc4FstCLM z₁) • h (euc4SndCLM z₁) -
        symRadBump2D p₀ δ_u (euc4FstCLM z₂) • h (euc4SndCLM z₁) := by
      calc euc4FstCLM z₁ - euc4FstCLM z₂
          = (euc4FstCLM z₁ - symRadBump2D p₀ δ_u (euc4FstCLM z₁) • h (euc4SndCLM z₁)) -
            (euc4FstCLM z₂ - symRadBump2D p₀ δ_u (euc4FstCLM z₂) • h (euc4SndCLM z₁)) +
            (symRadBump2D p₀ δ_u (euc4FstCLM z₁) • h (euc4SndCLM z₁) -
             symRadBump2D p₀ δ_u (euc4FstCLM z₂) • h (euc4SndCLM z₁)) := by abel
        _ = _ := by rw [hfst, sub_self, zero_add]
    have hle : ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ ≤ (1 / 4 : ℝ) * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ := by
      have hd := (hφ_lip (euc4SndCLM z₁)).dist_le_mul (euc4FstCLM z₁) (euc4FstCLM z₂)
      rw [dist_eq_norm, dist_eq_norm, ← hdiff] at hd
      exact hd
    have hfst_eq : euc4FstCLM z₁ = euc4FstCLM z₂ :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (euc4FstCLM z₁ - euc4FstCLM z₂)]))
    calc z₁ = euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) := (euc2ProdToEuc4_euc4ToEuc2Prod z₁).symm
      _ = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂) := by rw [hfst_eq, hsnd]
      _ = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
  have hF_surj : Function.Surjective F := by
    intro y
    let T : Euc 2 → Euc 2 := fun u => euc4FstCLM y + symRadBump2D p₀ δ_u u • h (euc4SndCLM y)
    have hT_contr : ContractingWith (⟨1 / 4, by norm_num⟩ : NNReal) T := by
      refine ⟨by exact_mod_cast (by norm_num : (1 / 4 : ℝ) < 1), ?_⟩
      intro u₁ u₂
      have hd := (hφ_lip (euc4SndCLM y)) u₁ u₂
      simpa [T, edist_eq_enorm_sub, add_sub_add_left_eq_sub] using hd
    obtain ⟨u_fix, hfix, _, _⟩ := hT_contr.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨euc2ProdToEuc4 (u_fix, euc4SndCLM y), ?_⟩
    dsimp only [F]
    rw [euc4FstCLM_apply_prod, euc4SndCLM_apply_prod]
    have hsub : u_fix - symRadBump2D p₀ δ_u u_fix • h (euc4SndCLM y) = euc4FstCLM y := by
      have h1 : u_fix = euc4FstCLM y + symRadBump2D p₀ δ_u u_fix • h (euc4SndCLM y) := hfix.symm
      rw [sub_eq_iff_eq_add]; exact h1
    rw [hsub]
    exact euc2ProdToEuc4_euc4ToEuc2Prod y
  have hF_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ F z) := fun z => by
    suffices hinj_df : Function.Injective (fderiv ℝ F z).toLinearMap by
      exact ⟨hinj_df, LinearMap.injective_iff_surjective.mp hinj_df⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw0 : fderiv ℝ F z w = 0 := hw
    have hSnd_eq : (euc4SndCLM : Euc4 → Euc 2) ∘ F = (euc4SndCLM : Euc4 → Euc 2) := funext hF_snd
    have h2 := (euc4SndCLM.hasFDerivAt.comp z (hF_cd.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [hSnd_eq, ContinuousLinearMap.fderiv] at h2
    have hw_snd : euc4SndCLM w = 0 := by
      have h3 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L w) h2
      simpa [hw0] using h3
    let du : Euc 2 := euc4FstCLM w
    have hw_eq : w = euc2ProdToEuc4 (du, 0) := by
      have h1 := euc2ProdToEuc4_euc4ToEuc2Prod w
      have h2' : euc4ToEuc2Prod w = (du, 0) := Prod.ext rfl hw_snd
      rw [h2'] at h1; exact h1.symm
    let fib : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, euc4SndCLM z)
    have hfib_fd : HasFDerivAt fib (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) (euc4FstCLM z) :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    have hfib_z : fib (euc4FstCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hcomp_fd : HasFDerivAt (fun u : Euc 2 => euc4FstCLM (F (fib u)))
        ((euc4FstCLM.comp (fderiv ℝ F z)).comp
          (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)))) (euc4FstCLM z) := by
      have h1 : HasFDerivAt ((euc4FstCLM : Euc4 → Euc 2) ∘ F) (euc4FstCLM.comp (fderiv ℝ F z)) (fib (euc4FstCLM z)) := by
        rw [hfib_z]
        exact euc4FstCLM.hasFDerivAt.comp z (hF_cd.differentiable (by simp) z).hasFDerivAt
      exact h1.comp (euc4FstCLM z) hfib_fd
    have hval_eq : (fun u : Euc 2 => euc4FstCLM (F (fib u))) =
        fun u => u - symRadBump2D p₀ δ_u u • h (euc4SndCLM z) := by
      funext u; dsimp only [F, fib]
      rw [euc4FstCLM_apply_prod, euc4FstCLM_apply_prod, euc4SndCLM_apply_prod]
    have hval_fd : HasFDerivAt (fun u : Euc 2 => u - symRadBump2D p₀ δ_u u • h (euc4SndCLM z))
        (ContinuousLinearMap.id ℝ (Euc 2) -
          (fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z)).smulRight (h (euc4SndCLM z))) (euc4FstCLM z) :=
      (hasFDerivAt_id _).sub
        (((contDiff_symRadBump2D p₀ δ_u).differentiable (by simp) _).hasFDerivAt.smul_const _)
    rw [hval_eq] at hcomp_fd
    have huniq := hcomp_fd.unique hval_fd
    have happ := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L du) huniq
    have hlhs : ((euc4FstCLM.comp (fderiv ℝ F z)).comp
        (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)))) du = 0 := by
      change euc4FstCLM (fderiv ℝ F z (euc2ProdToEuc4 (du, 0))) = 0
      rw [← hw_eq, hw0, map_zero]
    rw [hlhs] at happ
    have hdu_eq : du = (fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z) du) • h (euc4SndCLM z) := by
      have : 0 = du - (fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z) du) • h (euc4SndCLM z) := by
        simpa using happ
      exact sub_eq_zero.mp this.symm
    have hdu_le : ‖du‖ ≤ (1 / 4 : ℝ) * ‖du‖ := by
      have hop : |fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z) du| ≤
          ‖fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z)‖ * ‖du‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z)) du
      calc ‖du‖ = ‖(fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z) du) • h (euc4SndCLM z)‖ := congrArg norm hdu_eq
        _ = |fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z) du| * ‖h (euc4SndCLM z)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (‖fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z)‖ * ‖du‖) * ‖h (euc4SndCLM z)‖ :=
            mul_le_mul_of_nonneg_right hop (norm_nonneg _)
        _ = (‖fderiv ℝ (symRadBump2D p₀ δ_u) (euc4FstCLM z)‖ * ‖h (euc4SndCLM z)‖) * ‖du‖ := by ring
        _ ≤ (B * (1 / (4 * B))) * ‖du‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul (hB _) (hh_bound _) (norm_nonneg _) hB_pos.le) (norm_nonneg _)
        _ = (1 / 4 : ℝ) * ‖du‖ := by field_simp [hB_pos.ne']
    have hdu0 : du = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg du])
    rw [hw_eq, hdu0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  let eF : Euc4 ≃ Euc4 := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩
  have hinv_cd : ContDiff ℝ ∞ eF.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    set x := eF.symm y
    have hFx : F x = y := eF.apply_symm_apply y
    let L : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap (hF_bij x)).toContinuousLinearEquiv
    have hcd_x : ContDiffAt ℝ ∞ F x := hF_cd.contDiffAt
    have hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) x := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F x := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcd_x.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd_x.toOpenPartialHomeomorph F hfd (by simp)
    have hy_tgt : y ∈ ph.target := by
      rw [← hFx]; exact ph.map_source (hcd_x.mem_toOpenPartialHomeomorph_source hfd (by simp))
    have hph_cd : ContDiffAt ℝ ∞ ph.symm y := by
      have hx_eq : ph.symm y = x := by
        have hmem := hcd_x.mem_toOpenPartialHomeomorph_source hfd (by simp)
        have h1 : ph x = y := hFx
        rw [← h1, ph.left_inv hmem]
      exact ph.contDiffAt_symm hy_tgt (by rw [hx_eq]; exact hfd) (by rw [hx_eq]; exact hcd_x)
    have hev : eF.symm =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with y' hy'
      have h1 : F (ph.symm y') = y' := ph.right_inv hy'
      exact hF_inj ((eF.apply_symm_apply y').trans h1.symm)
    exact hph_cd.congr_of_eventuallyEq hev
  let S : Euc4 ≃ₜ Euc4 := {
    toEquiv := eF
    continuous_toFun := hF_cd.continuous
    continuous_invFun := hinv_cd.continuous }
  have hS_out : ∀ u v : Euc 2, (δ_u ≤ ‖u - p₀‖ ∨ ρ_v ≤ ‖v‖) →
      F (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v huv => by
    dsimp only [F]
    rw [euc4FstCLM_apply_prod, euc4SndCLM_apply_prod]
    rcases huv with hu | hv
    · rw [symRadBump2D_eq_zero hδu hu, zero_smul, sub_zero]
    · rw [hh_zero v hv, smul_zero, sub_zero]
  refine ⟨ρ_v, S, hρv_pos, hρv_le, hF_cd, hinv_cd, fun z => ⟨hF_snd z, ?_⟩, fun v hv => ?_,
    fun u v huv => ⟨hS_out u v huv, hF_inj ((S.apply_symm_apply _).trans (hS_out u v huv).symm)⟩⟩
  · have h1 := hF_snd (S.symm z)
    have h2 : F (S.symm z) = z := S.apply_symm_apply z
    rw [h2] at h1; exact h1.symm
  · change F (euc2ProdToEuc4 (g v, v)) = euc2ProdToEuc4 (p₀, v)
    dsimp only [F]
    rw [euc4FstCLM_apply_prod, euc4SndCLM_apply_prod]
    have hgv : ‖g v - p₀‖ ≤ δ_u / 2 := by
      have hdv := hρ₁_spec (by rw [dist_zero_right]; linarith : dist v 0 < ρ₁)
      rw [hg0, dist_eq_norm] at hdv
      exact le_of_lt (lt_of_lt_of_le hdv (min_le_left _ _))
    have hbu : symRadBump2D p₀ δ_u (g v) = 1 := symRadBump2D_eq_one hδu hgv
    have hbv : symRadBump2D 0 ρ_v v = 1 := symRadBump2D_eq_one hρv_pos (by simpa using hv)
    have hh_eq : h v = g v - p₀ := by
      dsimp only [h]; rw [ite_eq_left (by linarith), hbv, one_smul]
    rw [hbu, one_smul, hh_eq, sub_sub_cancel]

/-- Smooth local inverse (`ContDiffOn ℝ ∞` on `ph.target`) around any regular point `z₀ ∈ Ω`
of a `ContDiffOn ℝ ∞` self-map `f : Euc n → Euc n` on an open set `Ω`. -/
private lemma exists_smooth_local_inverse_on {n : ℕ} {f : Euc n → Euc n} {Ω : Set (Euc n)}
    (hΩ : IsOpen Ω) (hf_cd : ContDiffOn ℝ ∞ f Ω) {z₀ : Euc n} (hz₀ : z₀ ∈ Ω)
    (hf_bij : Function.Bijective (fderiv ℝ f z₀)) :
    ∃ ph : OpenPartialHomeomorph (Euc n) (Euc n),
      z₀ ∈ ph.source ∧ ph.source ⊆ Ω ∧ (∀ z, ph z = f z) ∧
      ContDiffOn ℝ ∞ ph.symm ph.target := by
  let L₀ : Euc n ≃L[ℝ] Euc n :=
    (LinearEquiv.ofBijective (fderiv ℝ f z₀).toLinearMap hf_bij).toContinuousLinearEquiv
  have hf_at : ContDiffAt ℝ ∞ f z₀ := hf_cd.contDiffAt (hΩ.mem_nhds hz₀)
  have hf_fd : HasFDerivAt f (L₀ : Euc n →L[ℝ] Euc n) z₀ := by
    have hLeq : (L₀ : Euc n →L[ℝ] Euc n) = fderiv ℝ f z₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hf_at.differentiableAt (by simp)).hasFDerivAt
  let ph₀ := hf_at.toOpenPartialHomeomorph f hf_fd (by simp)
  have hz₀_ph₀ : z₀ ∈ ph₀.source := hf_at.mem_toOpenPartialHomeomorph_source hf_fd (by simp)
  have hdf_cont : ContinuousOn (fderiv ℝ f) Ω :=
    (hf_cd.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn
  let c : ℝ := (‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  let U_reg : Set (Euc n) := Ω ∩ fderiv ℝ f ⁻¹' Metric.ball (L₀ : Euc n →L[ℝ] Euc n) c
  have hU_open : IsOpen U_reg := hdf_cont.isOpen_inter_preimage hΩ Metric.isOpen_ball
  have hz₀_U : z₀ ∈ U_reg := ⟨hz₀, by
    have hLeq : fderiv ℝ f z₀ = (L₀ : Euc n →L[ℝ] Euc n) := hf_fd.fderiv
    change fderiv ℝ f z₀ ∈ Metric.ball (L₀ : Euc n →L[ℝ] Euc n) c
    rw [Metric.mem_ball, hLeq, dist_self]; exact hc_pos⟩
  have hU_bij : ∀ z ∈ U_reg, Function.Bijective (fderiv ℝ f z) := fun z hz => by
    suffices hinj : Function.Injective (fderiv ℝ f z).toLinearMap by
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv0 : fderiv ℝ f z v = 0 := hv
    have hdiff : ((L₀ : Euc n →L[ℝ] Euc n) - fderiv ℝ f z) v = L₀ v := by
      simp [hv0]
    have hv_eq : v = L₀.symm (((L₀ : Euc n →L[ℝ] Euc n) - fderiv ℝ f z) v) := by
      rw [hdiff]; exact (L₀.symm_apply_apply v).symm
    have hdist : ‖(L₀ : Euc n →L[ℝ] Euc n) - fderiv ℝ f z‖ < c := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz.2
    have hle : ‖v‖ ≤ ‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ * (‖(L₀ : Euc n →L[ℝ] Euc n) - fderiv ℝ f z‖ * ‖v‖) := by
      calc ‖v‖ = ‖L₀.symm (((L₀ : Euc n →L[ℝ] Euc n) - fderiv ℝ f z) v)‖ := by rw [← hv_eq]
        _ ≤ ‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ * ‖((L₀ : Euc n →L[ℝ] Euc n) - fderiv ℝ f z) v‖ :=
            (L₀.symm : Euc n →L[ℝ] Euc n).le_opNorm _
        _ ≤ ‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ * (‖(L₀ : Euc n →L[ℝ] Euc n) - fderiv ℝ f z‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    have hlt1 : ‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ * c < 1 := by
      dsimp only [c]
      rw [mul_inv_lt_iff₀ (by linarith [norm_nonneg (L₀.symm : Euc n →L[ℝ] Euc n)])]
      linarith
    have hvn : ‖v‖ = 0 := by
      by_contra hne
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne)
      have h1 : ‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ * ‖(L₀ : Euc n →L[ℝ] Euc n) - fderiv ℝ f z‖ ≤
          ‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ * c :=
        mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
      nlinarith
    exact norm_eq_zero.mp hvn
  let V : Set (Euc n) := ph₀.source ∩ U_reg
  have hV_open : IsOpen V := ph₀.open_source.inter hU_open
  let ph := ph₀.restrOpen V hV_open
  have hph_src : ph.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
  refine ⟨ph, by rw [hph_src]; exact ⟨hz₀_ph₀, hz₀_U⟩, by rw [hph_src]; exact fun _ h => h.2.1,
    fun _ => rfl, ?_⟩
  intro y hy
  have hz_src : ph.symm y ∈ V := by rw [← hph_src]; exact ph.map_target hy
  have hz_cd : ContDiffAt ℝ ∞ ph (ph.symm y) := hf_cd.contDiffAt (hΩ.mem_nhds hz_src.2.1)
  let Lz : Euc n ≃L[ℝ] Euc n :=
    (LinearEquiv.ofBijective (fderiv ℝ f (ph.symm y)).toLinearMap (hU_bij _ hz_src.2)).toContinuousLinearEquiv
  have hLz_fd : HasFDerivAt ph (Lz : Euc n →L[ℝ] Euc n) (ph.symm y) := by
    have hLeq : (Lz : Euc n →L[ℝ] Euc n) = fderiv ℝ f (ph.symm y) := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hz_cd.differentiableAt (by simp)).hasFDerivAt
  exact (ph.contDiffAt_symm hy hLz_fd hz_cd).contDiffWithinAt

/-- **IFT Local Transverse Graph Extraction (`swarmW13_exists_local_graph_of_transverse`)**:
Given a regular `M_B : CInfFramedDisc b_B` and a smooth map `W_map : Euc 2 → M` intersecting
`M_B.core` transversely at `W_map t₀ = discCoreMap4D M_B p₀` (`p₀ ∈ OpenD2`), extracts an open
neighborhood `U_t` of `t₀`, radii `δ_u, ρ_g > 0`, and a smooth graph `g : Euc 2 → Euc 2`
(`ContDiffOn ℝ ∞ g (ball 0 ρ_g)`, `g 0 = p₀`) such that:
1. For every `t ∈ U_t` and `u, v : Euc 2`, if `‖u - p₀‖ < δ_u`, `‖v‖ < ρ_g`, and
   `M_B.extMap (euc2ProdToEuc4 (u, v)) = W_map t`, then `u = g v`!
2. Conversely, for every `v ∈ Metric.ball 0 ρ_g`, `M_B.extMap (euc2ProdToEuc4 (g v, v)) ∈ W_map '' U_t`! -/
theorem swarmW13_exists_local_graph_of_transverse
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (M_B : CInfFramedDisc b_B)
    (hMB_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (M_B.extMap (handleToEuc4 p)) ∘ M_B.extMap) (handleToEuc4 p)))
    {W_map : Euc 2 → M} {t₀ p₀ : Euc 2}
    (hp₀ : p₀ ∈ OpenD2)
    (hW_md : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W_map)
    (hEq : W_map t₀ = discCoreMap4D M_B p₀)
    (hTr : IsManifoldTransverseAt 4 W_map (discCoreMap4D M_B) t₀ p₀) :
    ∃ (U_t : Set (Euc 2)) (δ_u ρ_g : ℝ) (g : Euc 2 → Euc 2),
      IsOpen U_t ∧ t₀ ∈ U_t ∧ 0 < δ_u ∧ 0 < ρ_g ∧
      ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) ρ_g) ∧ g 0 = p₀ ∧
      (∀ t ∈ U_t, ∀ u v : Euc 2, ‖u - p₀‖ < δ_u → ‖v‖ < ρ_g →
        M_B.extMap (euc2ProdToEuc4 (u, v)) = W_map t → u = g v) ∧
      (∀ v : Euc 2, ‖v‖ < ρ_g → M_B.extMap (euc2ProdToEuc4 (g v, v)) ∈ W_map '' U_t) := by
  let p_std : StandardHandle := (⟨p₀, ball_subset_closedBall hp₀⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  let z₀ : Euc4 := handleToEuc4 p_std
  let e := chartAt Euc4 (M_B.extMap z₀)
  have hz₀_src : M_B.extMap z₀ ∈ e.source := mem_chart_source Euc4 _
  let Ω_M : Set Euc4 := M_B.extMap ⁻¹' e.source
  have hΩM_open : IsOpen Ω_M := e.open_source.preimage M_B.contMDiff_extMap.continuous
  have hM_cdOn : ContDiffOn ℝ ∞ (e ∘ M_B.extMap) Ω_M := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hz).comp z
        M_B.contMDiff_extMap.contMDiffAt)).contDiffWithinAt
  have hM_cd : ContDiffAt ℝ ∞ (e ∘ M_B.extMap) z₀ := hM_cdOn.contDiffAt (hΩM_open.mem_nhds hz₀_src)
  let L_M : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ M_B.extMap) z₀).toLinearMap (hMB_bij p_std)).toContinuousLinearEquiv
  have hM_fd : HasFDerivAt (e ∘ M_B.extMap) (L_M : Euc4 →L[ℝ] Euc4) z₀ := by
    have hLeq : (L_M : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ M_B.extMap) z₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hM_cd.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨phM, hz₀_phM, hphM_sub, hphM_apply, hphM_symm_cdOn⟩ :=
    exists_smooth_local_inverse_on hΩM_open hM_cdOn hz₀_src (hMB_bij p_std)
  have hy₀_phM : e (M_B.extMap z₀) ∈ phM.target := by
    simpa [hphM_apply] using phM.map_source hz₀_phM
  have hphM_symm_cd : ContDiffAt ℝ ∞ phM.symm (e (M_B.extMap z₀)) :=
    hphM_symm_cdOn.contDiffAt (phM.open_target.mem_nhds hy₀_phM)
  -- Local chart representation `L_W := phM.symm ∘ e ∘ W_map : Euc 2 → Euc4` on open `Ω_W`:
  have hWt₀ : W_map t₀ = M_B.extMap z₀ := by rw [hEq]; rfl
  let Ω_W : Set (Euc 2) := W_map ⁻¹' (e.source ∩ e ⁻¹' phM.target)
  have hopenM : IsOpen (e.source ∩ e ⁻¹' phM.target) :=
    e.continuousOn.isOpen_inter_preimage e.open_source phM.open_target
  have hΩW_open : IsOpen Ω_W := hopenM.preimage hW_md.continuous
  have ht₀_ΩW : t₀ ∈ Ω_W := ⟨hWt₀.symm ▸ hz₀_src, hWt₀.symm ▸ hy₀_phM⟩
  have heW_cdOn : ContDiffOn ℝ ∞ (e ∘ W_map) Ω_W := fun t ht =>
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) ht.1).comp t
        hW_md.contMDiffAt)).contDiffWithinAt
  have heW_cd : ContDiffAt ℝ ∞ (e ∘ W_map) t₀ := heW_cdOn.contDiffAt (hΩW_open.mem_nhds ht₀_ΩW)
  let L_W : Euc 2 → Euc4 := fun t => phM.symm (e (W_map t))
  have hLW_t₀ : L_W t₀ = z₀ := by
    change phM.symm (e (W_map t₀)) = z₀
    rw [hWt₀]
    change phM.symm ((e ∘ M_B.extMap) z₀) = z₀
    rw [← hphM_apply]; exact phM.left_inv hz₀_phM
  have hLW_cdOn : ContDiffOn ℝ ∞ L_W Ω_W := hphM_symm_cdOn.comp heW_cdOn fun _ ht => ht.2
  have hLW_cd : ContDiffAt ℝ ∞ L_W t₀ := hLW_cdOn.contDiffAt (hΩW_open.mem_nhds ht₀_ΩW)
  let π₂ : Euc 2 → Euc 2 := fun t => euc4SndCLM (L_W t)
  have hπ₂_t₀ : π₂ t₀ = 0 := by
    simp [π₂, hLW_t₀, z₀, handleToEuc4, p_std, euc4SndCLM_apply_prod]
  have hπ₂_cdOn : ContDiffOn ℝ ∞ π₂ Ω_W := euc4SndCLM.contDiff.comp_contDiffOn hLW_cdOn
  have hπ₂_bij : Function.Bijective (fderiv ℝ π₂ t₀) := by
    suffices hsurj : Function.Surjective (fderiv ℝ π₂ t₀).toLinearMap by
      exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    have htr' := hTr hEq
    have he_eq : chartAt Euc4 (W_map t₀) = e := by rw [hWt₀]
    rw [he_eq] at htr'
    have hphM_symm_fd : HasFDerivAt phM.symm (L_M.symm : Euc4 →L[ℝ] Euc4) (e (M_B.extMap z₀)) := by
      have h1 : HasFDerivAt (phM.symm ∘ (e ∘ M_B.extMap)) (ContinuousLinearMap.id ℝ Euc4) z₀ := by
        have hev : (phM.symm ∘ (e ∘ M_B.extMap)) =ᶠ[𝓝 z₀] id := by
          filter_upwards [phM.open_source.mem_nhds hz₀_phM] with z hz
          simpa [hphM_apply] using phM.left_inv hz
        exact (hasFDerivAt_id z₀).congr_of_eventuallyEq hev
      have h2 := (hphM_symm_cd.differentiableAt (by simp)).hasFDerivAt.comp z₀ hM_fd
      have huniq := h2.unique h1
      have hEqL : fderiv ℝ phM.symm (e (M_B.extMap z₀)) = (L_M.symm : Euc4 →L[ℝ] Euc4) :=
        ContinuousLinearMap.ext fun v => by
          have h3 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (L_M.symm v)) huniq
          simpa using h3
      rw [← hEqL]; exact (hphM_symm_cd.differentiableAt (by simp)).hasFDerivAt
    have hcore_fd : HasFDerivAt (e ∘ discCoreMap4D M_B)
        ((L_M : Euc4 →L[ℝ] Euc4).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)))) p₀ := by
      have h1 : (e ∘ discCoreMap4D M_B) = (e ∘ M_B.extMap) ∘ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) := rfl
      rw [h1]
      exact hM_fd.comp p₀ (euc2ProdToEuc4CLM.hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const _ p₀)))
    have hπ₂_fd : HasFDerivAt π₂
        (euc4SndCLM.comp ((L_M.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ W_map) t₀))) t₀ := by
      have hphM' : HasFDerivAt phM.symm (L_M.symm : Euc4 →L[ℝ] Euc4) ((e ∘ W_map) t₀) := by
        simpa [Function.comp_apply, hWt₀] using hphM_symm_fd
      have h1 := hphM'.comp t₀ (heW_cd.differentiableAt (by simp)).hasFDerivAt
      have h2 := euc4SndCLM.hasFDerivAt.comp t₀ h1
      simpa [π₂, L_W, Function.comp_def, ContinuousLinearMap.comp_assoc] using h2
    intro v
    let y : Euc4 := L_M (euc2ProdToEuc4 (0, v))
    have hy_top : y ∈ LinearMap.range (fderiv ℝ (e ∘ W_map) t₀).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D M_B) p₀).toLinearMap := by
      rw [htr']; trivial
    obtain ⟨y₁, ⟨a, ha⟩, y₂, ⟨b, hb⟩, hsum⟩ := Submodule.mem_sup.mp hy_top
    refine ⟨a, ?_⟩
    change fderiv ℝ π₂ t₀ a = v
    rw [hπ₂_fd.fderiv]
    have hy₂_eq : y₂ = L_M (euc2ProdToEuc4 (b, 0)) := by
      rw [← hb]; change fderiv ℝ (e ∘ discCoreMap4D M_B) p₀ b = _; rw [hcore_fd.fderiv]; rfl
    have hy₁_eq : y₁ = y - L_M (euc2ProdToEuc4 (b, 0)) := by rw [← hsum, hy₂_eq, add_sub_cancel_right]
    change euc4SndCLM (L_M.symm (fderiv ℝ (e ∘ W_map) t₀ a)) = v
    have ha' : fderiv ℝ (e ∘ W_map) t₀ a = y₁ := ha
    rw [ha', hy₁_eq, map_sub]
    simp [y, euc4SndCLM_apply_prod]
  -- Apply smooth local inverse to `π₂` on `Ω_W` at `t₀`:
  obtain ⟨ph₂, ht₀_ph₂, hph₂_sub, hph₂_apply, hph₂_symm_cdOn⟩ :=
    exists_smooth_local_inverse_on hΩW_open hπ₂_cdOn ht₀_ΩW hπ₂_bij
  have h0_ph₂ : (0 : Euc 2) ∈ ph₂.target := by
    simpa [hph₂_apply, hπ₂_t₀] using ph₂.map_source ht₀_ph₂
  -- Define `g(v) := euc4FstCLM (L_W (ph₂.symm v))` (globally `ContDiffOn ℝ ∞` on `ph₂.target`!):
  let g : Euc 2 → Euc 2 := fun v => euc4FstCLM (L_W (ph₂.symm v))
  have hg0 : g 0 = p₀ := by
    have hinv : ph₂.symm 0 = t₀ := by
      have h1 : ph₂ t₀ = 0 := (hph₂_apply t₀).trans hπ₂_t₀
      rw [← h1]; exact ph₂.left_inv ht₀_ph₂
    simp [g, hinv, hLW_t₀, z₀, handleToEuc4, p_std, euc4FstCLM_apply_prod]
  have hg_cdOn : ContDiffOn ℝ ∞ g ph₂.target :=
    euc4FstCLM.contDiff.comp_contDiffOn (hLW_cdOn.comp hph₂_symm_cdOn fun _ hv => hph₂_sub (ph₂.map_target hv))
  -- Choose small open neighborhoods `U_t ⊆ ph₂.source`, `δ_u > 0`, `ρ_g > 0`:
  have hopen_src : IsOpen (phM.source ∩ M_B.extMap ⁻¹' e.source) :=
    phM.open_source.inter (e.open_source.preimage M_B.contMDiff_extMap.continuous)
  have hz₀_in_src : z₀ ∈ phM.source ∩ M_B.extMap ⁻¹' e.source := ⟨hz₀_phM, hz₀_src⟩
  obtain ⟨r_z, hr_z_pos, hr_z_sub⟩ := Metric.isOpen_iff.mp hopen_src z₀ hz₀_in_src
  let U_t : Set (Euc 2) := ph₂.source ∩ L_W ⁻¹' (M_B.extMap ⁻¹' e.source)
  have hUt_open : IsOpen U_t :=
    (hLW_cdOn.continuousOn.mono hph₂_sub).isOpen_inter_preimage ph₂.open_source
      (e.open_source.preimage M_B.contMDiff_extMap.continuous)
  have ht₀_Ut : t₀ ∈ U_t := ⟨ht₀_ph₂, by
    change M_B.extMap (L_W t₀) ∈ e.source; rw [hLW_t₀]; exact hz₀_src⟩
  have hV_open : IsOpen (ph₂.target ∩ ph₂.symm ⁻¹' U_t) :=
    ph₂.continuousOn_symm.isOpen_inter_preimage ph₂.open_target hUt_open
  have h0_V : (0 : Euc 2) ∈ ph₂.target ∩ ph₂.symm ⁻¹' U_t :=
    ⟨h0_ph₂, by
      have hinv : ph₂.symm 0 = t₀ := by
        have h1 : ph₂ t₀ = 0 := (hph₂_apply t₀).trans hπ₂_t₀
        rw [← h1]; exact ph₂.left_inv ht₀_ph₂
      change ph₂.symm 0 ∈ U_t; rwa [hinv]⟩
  obtain ⟨r_v, hr_v_pos, hr_v_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0_V
  let δ_u : ℝ := r_z / 2
  let ρ_g : ℝ := min (r_z / 2) r_v
  have hδu_pos : 0 < δ_u := by positivity
  have hρg_pos : 0 < ρ_g := lt_min (by positivity) hr_v_pos
  have hball_sub_src : ∀ u v : Euc 2, ‖u - p₀‖ < δ_u → ‖v‖ < ρ_g →
      euc2ProdToEuc4 (u, v) ∈ phM.source ∩ M_B.extMap ⁻¹' e.source := fun u v hu hv => by
    refine hr_z_sub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : euc2ProdToEuc4 (u, v) - z₀ = euc2ProdToEuc4 (u - p₀, v) := by
      ext i; fin_cases i <;> simp [z₀, handleToEuc4, p_std, euc2ProdToEuc4]
    rw [hdiff]
    have hnsq_eq : ‖euc2ProdToEuc4 (u - p₀, v)‖ ^ 2 = ‖u - p₀‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, mkEuc4]; ring
    have hnsq : ‖euc2ProdToEuc4 (u - p₀, v)‖ ^ 2 < r_z ^ 2 := by
      rw [hnsq_eq]
      have hu' : ‖u - p₀‖ < r_z / 2 := hu
      have h1 : ‖u - p₀‖ ^ 2 < (r_z / 2) ^ 2 := by nlinarith [norm_nonneg (u - p₀)]
      have h2 : ‖v‖ ^ 2 < (r_z / 2) ^ 2 := by
        have hv' : ‖v‖ < r_z / 2 := lt_of_lt_of_le hv (min_le_left _ _)
        nlinarith [norm_nonneg v]
      nlinarith
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - p₀, v))]
  refine ⟨U_t, δ_u, ρ_g, g, hUt_open, ht₀_Ut, hδu_pos, hρg_pos,
    hg_cdOn.mono fun v hv => (hr_v_sub (Metric.ball_subset_ball (min_le_right _ _) hv)).1, hg0, ?_, ?_⟩
  · intro t ht u v hu hv hMeq
    have hz_in := hball_sub_src u v hu hv
    have hLW_eq : L_W t = euc2ProdToEuc4 (u, v) := by
      change phM.symm (e (W_map t)) = euc2ProdToEuc4 (u, v)
      rw [← hMeq]
      change phM.symm ((e ∘ M_B.extMap) (euc2ProdToEuc4 (u, v))) = euc2ProdToEuc4 (u, v)
      rw [← hphM_apply]
      exact phM.left_inv hz_in.1
    have hπ₂_eq : ph₂ t = v := by
      rw [hph₂_apply]; simp [π₂, hLW_eq, euc4SndCLM_apply_prod]
    have ht_eq : ph₂.symm v = t := by
      rw [← hπ₂_eq]; exact ph₂.left_inv ht.1
    change u = euc4FstCLM (L_W (ph₂.symm v))
    rw [ht_eq, hLW_eq, euc4FstCLM_apply_prod]
  · intro v hv
    have hv' := hr_v_sub (Metric.ball_subset_ball (min_le_right _ _) (mem_ball_zero_iff.mpr hv))
    let t := ph₂.symm v
    have ht_Ut : t ∈ U_t := hv'.2
    have ht_ΩW : t ∈ Ω_W := hph₂_sub ht_Ut.1
    refine ⟨t, ht_Ut, ?_⟩
    have hπ₂_t : π₂ t = v := (hph₂_apply t).symm.trans (ph₂.right_inv hv'.1)
    have hLW_t : L_W t = euc2ProdToEuc4 (g v, v) := by
      calc L_W t = euc2ProdToEuc4 (euc4FstCLM (L_W t), euc4SndCLM (L_W t)) :=
            (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
        _ = euc2ProdToEuc4 (g v, v) := congrArg euc2ProdToEuc4 (Prod.ext rfl hπ₂_t)
    rw [← hLW_t]
    have he_eq : e (M_B.extMap (L_W t)) = e (W_map t) := by
      change (e ∘ M_B.extMap) (L_W t) = e (W_map t)
      rw [← hphM_apply]
      exact phM.right_inv ht_ΩW.2
    exact (e.injOn ht_Ut.2 ht_ΩW.1 he_eq).symm

end GraphStraightening

/-! ## Section 2: Local Ribbon Filling Homotopies for `±M_B` and `±M_A` Pairs on `SwarmW13SymContractionSphere` -/

section LocalRibbonHomotopyManifold

/-- Canonical cap-B point on `SphereS2` projecting to `u ∈ ClosedD2` on `M_B` (`symCapArgB`). -/
def symCapBPoint (u : ClosedD2) (signPos : Bool) : SphereS2 :=
  ⟨WithLp.toLp 2 ![u.1 0 / 8, u.1 1 / 8,
      (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)], by
    have hu := mem_closedBall_zero_iff.mp u.2
    have hsq2 : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
      have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hrad : 0 ≤ 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
    rw [mem_sphere_zero_iff_norm]
    have hnsq : ‖(WithLp.toLp 2 ![u.1 0 / 8, u.1 1 / 8,
        (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      cases signPos
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, Real.norm_eq_abs, abs_neg, sq_abs,
          Real.sq_sqrt hrad]; ring
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ↓reduceIte, one_mul, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hrad]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![u.1 0 / 8, u.1 1 / 8,
      (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)] : Euc 3)]⟩

/-- Canonical cap-A point on `SphereS2` projecting to `u ∈ ClosedD2` on `M_A` (`symCapArgA`). -/
def symCapAPoint (u : ClosedD2) (signPos : Bool) : SphereS2 :=
  ⟨WithLp.toLp 2 ![u.1 0 / 8,
      (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2),
      u.1 1 / 8], by
    have hu := mem_closedBall_zero_iff.mp u.2
    have hsq2 : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
      have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hrad : 0 ≤ 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
    rw [mem_sphere_zero_iff_norm]
    have hnsq : ‖(WithLp.toLp 2 ![u.1 0 / 8,
        (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2),
        u.1 1 / 8] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      cases signPos
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, Real.norm_eq_abs, abs_neg, sq_abs,
          Real.sq_sqrt hrad]; ring
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ↓reduceIte, one_mul, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hrad]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![u.1 0 / 8,
      (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2),
      u.1 1 / 8] : Euc 3)]⟩

lemma continuous_symCapBPoint (signPos : Bool) : Continuous (fun u : ClosedD2 => symCapBPoint u signPos) := by
  refine Continuous.subtype_mk ?_ _
  have hc0 : Continuous (fun u : ClosedD2 => u.1 0 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).div_const 8
  have hc1 : Continuous (fun u : ClosedD2 => u.1 1 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).div_const 8
  have hc2 : Continuous (fun u : ClosedD2 =>
      (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)) :=
    continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub (hc0.pow 2)).sub (hc1.pow 2)))
  change Continuous (fun u : ClosedD2 => (symCapBPoint u signPos).1)
  have heq : (fun u : ClosedD2 => (symCapBPoint u signPos).1) =
      fun u => WithLp.toLp 2 (fun i : Fin 3 => ![fun u : ClosedD2 => u.1 0 / 8,
        fun u : ClosedD2 => u.1 1 / 8,
        fun u : ClosedD2 => (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)] i u) := by
    funext u; ext i; fin_cases i <;> rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => by
    fin_cases i; exact hc0; exact hc1; exact hc2)

lemma continuous_symCapAPoint (signPos : Bool) : Continuous (fun u : ClosedD2 => symCapAPoint u signPos) := by
  refine Continuous.subtype_mk ?_ _
  have hc0 : Continuous (fun u : ClosedD2 => u.1 0 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).div_const 8
  have hc1 : Continuous (fun u : ClosedD2 => u.1 1 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).div_const 8
  have hc2 : Continuous (fun u : ClosedD2 =>
      (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)) :=
    continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub (hc0.pow 2)).sub (hc1.pow 2)))
  change Continuous (fun u : ClosedD2 => (symCapAPoint u signPos).1)
  have heq : (fun u : ClosedD2 => (symCapAPoint u signPos).1) =
      fun u => WithLp.toLp 2 (fun i : Fin 3 => ![fun u : ClosedD2 => u.1 0 / 8,
        fun u : ClosedD2 => (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2),
        fun u : ClosedD2 => u.1 1 / 8] i u) := by
    funext u; ext i; fin_cases i <;> rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => by
    fin_cases i; exact hc0; exact hc2; exact hc1)

lemma symCapBPoint_ne_hitPole (u : ClosedD2) (signPos : Bool) :
    symCapBPoint u signPos ≠ symHitPole := by
  intro h
  have h0 : u.1 0 / 8 = 1 := by
    simpa [symCapBPoint, symHitPole] using congrArg (fun q : SphereS2 => q.1 0) h
  have hu : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2)
  linarith [(abs_le.mp hu).2]

lemma symCapAPoint_ne_hitPole (u : ClosedD2) (signPos : Bool) :
    symCapAPoint u signPos ≠ symHitPole := by
  intro h
  have h0 : u.1 0 / 8 = 1 := by
    simpa [symCapAPoint, symHitPole] using congrArg (fun q : SphereS2 => q.1 0) h
  have hu : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2)
  linarith [(abs_le.mp hu).2]

/-- Boundary entry point `u_bdy = (-3/4, 0) ∈ ClosedD2`. -/
def symRibEntryU : ClosedD2 :=
  ⟨WithLp.toLp 2 ![-3 / 4, 0], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![-3 / 4, 0] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_toLp2]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-3 / 4, 0] : Euc 2)]⟩

/-- Normal fiber offset `(0, ±ε / η_M) ∈ ClosedD2` for `±M_B` / `±M_A` parallel sheets. -/
def symSheetOffset {ε η_M : ℝ} (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (signPos : Bool) : ClosedD2 :=
  ⟨WithLp.toLp 2 ![0, (if signPos then (1 : ℝ) else -1) * (ε / η_M)], by
    rw [mem_closedBall_zero_iff]
    have hdiv : ε / η_M ≤ 1 / 2 := (div_le_iff₀ hηM).mpr (by linarith)
    have hpos : 0 ≤ ε / η_M := div_nonneg hε0.le hηM.le
    have hnsq : ‖(WithLp.toLp 2 ![0, (if signPos then (1 : ℝ) else -1) * (ε / η_M)] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_toLp2]
      cases signPos <;> simp [abs_of_nonneg hpos] <;> nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, (if signPos then (1 : ℝ) else -1) * (ε / η_M)] : Euc 2)]⟩

lemma symCapBPoint_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u : ClosedD2) (signPos : Bool) :
    S.sphere.core (symCapBPoint u signPos) =
      M_B.framing (u, symSheetOffset hε0 hηM hεM signPos) := by
  have hu := mem_closedBall_zero_iff.mp u.2
  have hsq2 : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hrad_ge : 63 / 64 ≤ 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
  have hsqrt_gt : 7 / 8 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
    have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)]
  have hge78 : 7 / 8 ≤ |(symCapBPoint u signPos).1 2| := by
    change 7 / 8 ≤ |(if signPos then (1 : ℝ) else -1) * Real.sqrt _|
    cases signPos <;> simp [abs_of_pos (by linarith : 0 < Real.sqrt _)] <;> linarith
  have hax : symAxisB ((symCapBPoint u signPos).1 2) = 0 := by
    unfold symAxisB; rw [symB2_eq_one hge78]; ring
  have hB : symRadSqB (symCapBPoint u signPos).1 ≤ 1 / 64 := by
    unfold symRadSqB; rw [hax]
    change (u.1 0 / 8 - 0) ^ 2 + (u.1 1 / 8) ^ 2 ≤ 1 / 64
    nlinarith
  have hcore : S.sphere.core (symCapBPoint u signPos) =
      S.sphere.framing (symCapBPoint u signPos, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
  rw [hcore, S.capB_agree _ _ hB, ← M_B.extMap_eq]
  congr 1
  have hsgn : symSignSmooth ((symCapBPoint u signPos).1 2) = if signPos then 1 else -1 := by
    rw [symSignSmooth_eq_symSign (by linarith)]
    cases signPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact symSign_neg (by change -1 * Real.sqrt _ < 0; linarith)
    · simp only [↓reduceIte]
      exact symSign_pos (by change 0 < 1 * Real.sqrt _; linarith)
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  unfold symCapArgB
  rw [hax, hcl0, hsgn]
  ext i; fin_cases i
  · simp [symCapBPoint, handleToEuc4, euc2ProdToEuc4]; ring
  · simp [symCapBPoint, handleToEuc4, euc2ProdToEuc4]; ring
  · simp [handleToEuc4, euc2ProdToEuc4, symSheetOffset]
  · simp [handleToEuc4, euc2ProdToEuc4, symSheetOffset]

lemma symCapAPoint_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u : ClosedD2) (signPos : Bool) :
    S.sphere.core (symCapAPoint u signPos) =
      M_A.framing (u, symSheetOffset hε0 hηM hεM signPos) := by
  have hu := mem_closedBall_zero_iff.mp u.2
  have hsq2 : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hrad_ge : 63 / 64 ≤ 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
  have hsqrt_gt : 7 / 8 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
    have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)]
  have hge78 : 7 / 8 ≤ |(symCapAPoint u signPos).1 1| := by
    change 7 / 8 ≤ |(if signPos then (1 : ℝ) else -1) * Real.sqrt _|
    cases signPos <;> simp [abs_of_pos (by linarith : 0 < Real.sqrt _)] <;> linarith
  have hax : symAxisA ((symCapAPoint u signPos).1 1) = 0 := by
    unfold symAxisA; rw [symB2_eq_one hge78]; ring
  have hA : symRadSqA (symCapAPoint u signPos).1 ≤ 1 / 64 := by
    unfold symRadSqA; rw [hax]
    change (u.1 0 / 8 - 0) ^ 2 + (u.1 1 / 8) ^ 2 ≤ 1 / 64
    nlinarith
  have hcore : S.sphere.core (symCapAPoint u signPos) =
      S.sphere.framing (symCapAPoint u signPos, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
  rw [hcore, S.capA_agree _ _ hA, ← M_A.extMap_eq]
  congr 1
  have hsgn : symSignSmooth ((symCapAPoint u signPos).1 1) = if signPos then 1 else -1 := by
    rw [symSignSmooth_eq_symSign (by linarith)]
    cases signPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact symSign_neg (by change -1 * Real.sqrt _ < 0; linarith)
    · simp only [↓reduceIte]
      exact symSign_pos (by change 0 < 1 * Real.sqrt _; linarith)
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  unfold symCapArgA
  rw [hax, hcl0, hsgn]
  ext i; fin_cases i
  · simp [symCapAPoint, handleToEuc4, euc2ProdToEuc4]; ring
  · simp [symCapAPoint, handleToEuc4, euc2ProdToEuc4]; ring
  · simp [handleToEuc4, euc2ProdToEuc4, symSheetOffset]
  · simp [handleToEuc4, euc2ProdToEuc4, symSheetOffset]

private lemma symArcAngle0_cos_le (t : Set.Icc (0 : ℝ) 1) :
    Real.cos (symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1) ≤ -3 / 32 := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hθ_mem : symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1 ∈
      Set.Icc symArcAngle0 (2 * Real.pi - symArcAngle0) :=
    ⟨by nlinarith [symArcAngle0_mem.2, t.2.1], by nlinarith [symArcAngle0_mem.2, t.2.2]⟩
  set θ := symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1
  by_cases hpi : θ ≤ Real.pi
  · have h1 := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [symArcAngle0_mem.1, Real.pi_pos], symArcAngle0_mem.2.le⟩
      ⟨by linarith [hθ_mem.1, symArcAngle0_mem.1, Real.pi_pos], hpi⟩ hθ_mem.1
    rwa [hcos0] at h1
  · push Not at hpi
    rw [← Real.cos_two_pi_sub θ]
    have h2 := Real.strictAntiOn_cos.antitoneOn
      (show symArcAngle0 ∈ Set.Icc 0 Real.pi from ⟨by linarith [symArcAngle0_mem.1, Real.pi_pos], symArcAngle0_mem.2.le⟩)
      (show 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi from ⟨by linarith [hθ_mem.2, symArcAngle0_mem.1, Real.pi_pos], by linarith⟩)
      (by linarith [hθ_mem.2])
    rwa [hcos0] at h2

private lemma symArcAngle0_sin_eq :
    Real.sin symArcAngle0 = Real.sqrt (1 - (-3 / 32 : ℝ) ^ 2) := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin0_pos : 0 < Real.sin symArcAngle0 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [symArcAngle0_mem.1, Real.pi_pos]) symArcAngle0_mem.2
  have h1 := Real.cos_sq_add_sin_sq symArcAngle0; rw [hcos0] at h1
  rw [← Real.sqrt_sq hsin0_pos.le]; congr 1; linarith

private lemma symRibArcB_zero_eq : symRibArcB swarmUnitI0 = symCapBPoint symRibEntryU true := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  apply Subtype.ext; ext i; fin_cases i
  · simp [symRibArcB, swarmUnitI0, symCapBPoint, symRibEntryU, hcos0]; norm_num
  · simp [symRibArcB, swarmUnitI0, symCapBPoint, symRibEntryU]
  · simp [symRibArcB, swarmUnitI0, symCapBPoint, symRibEntryU, symArcAngle0_sin_eq]; congr 1; norm_num

private lemma symRibArcB_one_eq : symRibArcB swarmUnitI1 = symCapBPoint symRibEntryU false := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hθ : symArcAngle0 + 2 * (Real.pi - symArcAngle0) = 2 * Real.pi - symArcAngle0 := by ring
  apply Subtype.ext; ext i; fin_cases i
  · simp [symRibArcB, swarmUnitI1, symCapBPoint, symRibEntryU, hθ, Real.cos_two_pi_sub, hcos0]; norm_num
  · simp [symRibArcB, swarmUnitI1, symCapBPoint, symRibEntryU]
  · simp [symRibArcB, swarmUnitI1, symCapBPoint, symRibEntryU, hθ, Real.sin_two_pi_sub, symArcAngle0_sin_eq]; congr 1; norm_num

private lemma symRibArcB_ne_hitPole (t : Set.Icc (0 : ℝ) 1) : symRibArcB t ≠ symHitPole := fun h => by
  have h0 : Real.cos (symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1) = 1 := by
    simpa [symRibArcB, symHitPole] using congrArg (fun q : SphereS2 => q.1 0) h
  linarith [symArcAngle0_cos_le t]

private lemma symRibArcB_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) (t : Set.Icc (0 : ℝ) 1) :
    S.sphere.core (symRibArcB t) = C.scaledEmbed (symCore ε (symRibArcB t).1) := by
  have hradB : 1 / 128 < symRadSqB (symRibArcB t).1 := by
    have hax := (symAxisB_bounds ((symRibArcB t).1 2)).1
    have hdiff : (symRibArcB t).1 0 - symAxisB ((symRibArcB t).1 2) ≤ -3 / 32 := by
      change Real.cos _ - symAxisB _ ≤ -3 / 32; linarith [symArcAngle0_cos_le t]
    unfold symRadSqB
    nlinarith only [hdiff, sq_nonneg ((symRibArcB t).1 1)]
  have hradA : 1 / 128 < symRadSqA (symRibArcB t).1 := by
    have h0 : (symRibArcB t).1 1 = 0 := rfl
    have hax : symAxisA ((symRibArcB t).1 1) = -(1 / 4) := by
      rw [h0]; unfold symAxisA; rw [symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; ring
    have hsq : (symRibArcB t).1 0 ^ 2 + (symRibArcB t).1 2 ^ 2 = 1 := by
      have := sphereS2_coord_sq_sum (symRibArcB t); rw [h0] at this; linarith
    have hge : -1 ≤ (symRibArcB t).1 0 := Real.neg_one_le_cos _
    unfold symRadSqA; rw [hax]
    nlinarith only [hsq, hge]
  change S.sphere.framing (symRibArcB t, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [S.model_agree _ _ hradB hradA, symModel_zero]

private lemma symRibArcA_zero_eq : symRibArcA swarmUnitI0 = symCapAPoint symRibEntryU true := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  apply Subtype.ext; ext i; fin_cases i
  · simp [symRibArcA, symRibArcB, swarmUnitI0, symCapAPoint, symRibEntryU, hcos0]; norm_num
  · simp [symRibArcA, symRibArcB, swarmUnitI0, symCapAPoint, symRibEntryU, symArcAngle0_sin_eq]; congr 1; norm_num
  · simp [symRibArcA, symRibArcB, swarmUnitI0, symCapAPoint, symRibEntryU]

private lemma symRibArcA_one_eq : symRibArcA swarmUnitI1 = symCapAPoint symRibEntryU false := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hθ : symArcAngle0 + 2 * (Real.pi - symArcAngle0) = 2 * Real.pi - symArcAngle0 := by ring
  apply Subtype.ext; ext i; fin_cases i
  · simp [symRibArcA, symRibArcB, swarmUnitI1, symCapAPoint, symRibEntryU, hθ, Real.cos_two_pi_sub, hcos0]; norm_num
  · simp [symRibArcA, symRibArcB, swarmUnitI1, symCapAPoint, symRibEntryU, hθ, Real.sin_two_pi_sub, symArcAngle0_sin_eq]; congr 1; norm_num
  · simp [symRibArcA, symRibArcB, swarmUnitI1, symCapAPoint, symRibEntryU]

private lemma symRibArcA_ne_hitPole (t : Set.Icc (0 : ℝ) 1) : symRibArcA t ≠ symHitPole := fun h => by
  have h0 : Real.cos (symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1) = 1 := by
    simpa [symRibArcA, symRibArcB, symHitPole] using congrArg (fun q : SphereS2 => q.1 0) h
  linarith [symArcAngle0_cos_le t]

private lemma symRibArcA_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) (t : Set.Icc (0 : ℝ) 1) :
    S.sphere.core (symRibArcA t) = C.scaledEmbed (symCore ε (symRibArcA t).1) := by
  have hradA : 1 / 128 < symRadSqA (symRibArcA t).1 := by
    have h0 : (symRibArcA t).1 2 = 0 := rfl
    have hsq : (symRibArcA t).1 0 ^ 2 + (symRibArcA t).1 1 ^ 2 = 1 := by
      have := sphereS2_coord_sq_sum (symRibArcA t); rw [h0] at this; linarith
    have hc0 : (symRibArcA t).1 0 ≤ -3 / 32 := symArcAngle0_cos_le t
    unfold symRadSqA
    by_cases h78 : 7 / 8 ≤ |(symRibArcA t).1 1|
    · have hax : symAxisA ((symRibArcA t).1 1) = 0 := by
        unfold symAxisA; rw [symB2_eq_one h78]; ring
      rw [hax]; nlinarith only [hc0, sq_nonneg ((symRibArcA t).1 2)]
    · push Not at h78
      have h1sq : (symRibArcA t).1 1 ^ 2 < (7 / 8 : ℝ) ^ 2 := by
        have hab := abs_lt.mp h78; nlinarith only [hab.1, hab.2]
      have h0lt : (symRibArcA t).1 0 < -15 / 32 := by nlinarith only [hsq, h1sq, hc0]
      have hax := (symAxisA_bounds ((symRibArcA t).1 1)).1
      nlinarith only [h0lt, hax, sq_nonneg ((symRibArcA t).1 2)]
  have hradB : 1 / 128 < symRadSqB (symRibArcA t).1 := by
    have h0 : (symRibArcA t).1 2 = 0 := rfl
    have hax : symAxisB ((symRibArcA t).1 2) = 1 / 4 := by
      rw [h0]; unfold symAxisB; rw [symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; ring
    have hsq : (symRibArcA t).1 0 ^ 2 + (symRibArcA t).1 1 ^ 2 = 1 := by
      have := sphereS2_coord_sq_sum (symRibArcA t); rw [h0] at this; linarith
    have hc0 : (symRibArcA t).1 0 ≤ -3 / 32 := symArcAngle0_cos_le t
    unfold symRadSqB; rw [hax]
    nlinarith only [hsq, hc0]
  change S.sphere.framing (symRibArcA t, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [S.model_agree _ _ hradB hradA, symModel_zero]

private def swarmW13_segHomotopy_cast {X : Type*} [TopologicalSpace X]
    {a b a' b' : C(Set.Icc (0 : ℝ) 1, X)}
    (H : SwarmW09BSegHomotopy X a b) (ha : a = a') (hb : b = b') :
    SwarmW09BSegHomotopy X a' b' where
  toContinuousMap := H.toContinuousMap
  top_eq t := (H.top_eq t).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, X) => p t) ha)
  bot_eq t := (H.bot_eq t).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, X) => p t) hb)
  left_eq s := (H.left_eq s).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, X) => p swarmUnitI0) ha)
  right_eq s := (H.right_eq s).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, X) => p swarmUnitI1) ha)

/-- Abstract 4-step ribbon homotopy assembly (identical to `09B2`'s `contractionNeck`, taking a
direct `SwarmW09BSegHomotopy` across the neck instead of a `ClosedD2` cap). Keeping all maps as
parameters makes kernel typechecking instantaneous! -/
private theorem swarmW13_ribbon_of_neckHomotopy
    {M : Type} [MetricSpace M] {r : M → HalfLine} {η : ControlRadius} {Obs : Set M}
    {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ a_star a_bdy w_pos w_neg : ClosedD2}
    (S_push : C(SphereS2, M)) (hitPole : SphereS2) (MB_map : C(StandardHandle, M))
    (u_f legN neckLong legS : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hu_f_ne : ∀ t, u_f t ≠ hitPole)
    (hlegN_ne : ∀ t, legN t ≠ hitPole) (hneck_ne : ∀ t, neckLong t ≠ hitPole) (hlegS_ne : ∀ t, legS t ≠ hitPole)
    (hu_f_eq : ∀ t, S_push (u_f t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (hlegN_0 : legN swarmUnitI0 = u_f swarmUnitI0) (hlegN_1 : legN swarmUnitI1 = neckLong swarmUnitI0)
    (hlegS_0 : neckLong swarmUnitI1 = legS swarmUnitI0) (hlegS_1 : legS swarmUnitI1 = u_f swarmUnitI1)
    (α_N α_S : C(Set.Icc (0 : ℝ) 1, ClosedD2))
    (hαN_0 : α_N swarmUnitI0 = a_star) (hαN_1 : α_N swarmUnitI1 = a_bdy)
    (hαS_0 : α_S swarmUnitI0 = a_bdy) (hαS_1 : α_S swarmUnitI1 = a_star)
    (hlegN_MB : ∀ t, S_push (legN t) = MB_map (α_N t, w_pos))
    (hlegS_MB : ∀ t, S_push (legS t) = MB_map (α_S t, w_neg))
    (H_neck : SwarmW09BSegHomotopy M (S_push.comp neckLong)
      (MB_map.comp ((ContinuousMap.const _ a_bdy).prodMk (closedD2SegPath w_pos w_neg))))
    (H_fib : SwarmW09BSegHomotopy M
      (MB_map.comp ((ContinuousMap.const _ a_star).prodMk (closedD2SegPath w_pos w_neg)))
      (g.comp (closedD2SegPath y₁ y₂)))
    (R_rib : Set M) (hR_neck : Set.range H_neck.toContinuousMap ⊆ R_rib)
    (hAvoid_S : Disjoint (S_push '' {u : SphereS2 | u ≠ hitPole}) Obs)
    (hAvoid_MB : Disjoint (Set.range MB_map) Obs)
    (hAvoid_rib : Disjoint R_rib Obs)
    (hAvoid_fib : Disjoint (Set.range H_fib.toContinuousMap) Obs)
    (hSmall_all : HasControlDiameter r η
      ((S_push '' {u : SphereS2 | u ≠ hitPole}) ∪ Set.range MB_map ∪ R_rib ∪
        Set.range H_fib.toContinuousMap)) :
    Nonempty (SwarmW09BParallelHomotopyData r η Obs f g x₁ x₂ y₁ y₂) := by
  let γ_f : C(Set.Icc (0 : ℝ) 1, M) := f.comp (closedD2SegPath x₁ x₂)
  let γ_fib : C(Set.Icc (0 : ℝ) 1, M) :=
    MB_map.comp ((ContinuousMap.const _ a_star).prodMk (closedD2SegPath w_pos w_neg))
  let neckShort_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    (ContinuousMap.const _ a_bdy).prodMk (closedD2SegPath w_pos w_neg)
  let neckShort_M : C(Set.Icc (0 : ℝ) 1, M) := MB_map.comp neckShort_H
  let u_3 : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    swarmPathConcat legN (swarmPathConcat neckLong legS hlegS_0) (by rw [swarmPathConcat_zero]; exact hlegN_1)
  have hu_3_ne : ∀ t, u_3 t ≠ hitPole := fun t => by
    rcases swarmPathConcat_range_subset legN (swarmPathConcat neckLong legS hlegS_0) _ ⟨t, rfl⟩ with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; exact hlegN_ne s
    · rw [← hs]
      rcases swarmPathConcat_range_subset neckLong legS hlegS_0 ⟨s, rfl⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [← hr]; exact hneck_ne r
      · rw [← hr]; exact hlegS_ne r
  let h1_S : SwarmW09BSegHomotopy SphereS2 u_f u_3 :=
    SwarmW09BSegHomotopy.ofPuncturedSphere hitPole u_f u_3 hu_f_ne hu_3_ne
      (by rw [swarmPathConcat_zero, hlegN_0])
      (by rw [swarmPathConcat_one, swarmPathConcat_one, hlegS_1])
  let H₁_raw := h1_S.map S_push
  let legN_M : C(Set.Icc (0 : ℝ) 1, M) := S_push.comp legN
  let neckLong_M : C(Set.Icc (0 : ℝ) 1, M) := S_push.comp neckLong
  let legS_M : C(Set.Icc (0 : ℝ) 1, M) := S_push.comp legS
  let H₂ := SwarmW09BSegHomotopy.replaceMiddle legN_M H_neck legS_M
    (congrArg S_push hlegN_1) (congrArg S_push hlegS_0)
  have hSf_eq : S_push.comp u_f = γ_f := ContinuousMap.ext hu_f_eq
  have hS3_eq : S_push.comp u_3 =
      swarmPathConcat legN_M (swarmPathConcat neckLong_M legS_M (congrArg S_push hlegS_0))
        (by rw [swarmPathConcat_zero]; exact congrArg S_push hlegN_1) := by
    ext t; change S_push (u_3 t) = _
    dsimp only [u_3, legN_M, neckLong_M, legS_M, swarmPathConcat, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    split_ifs <;> rfl
  let legN_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) := α_N.prodMk (ContinuousMap.const _ w_pos)
  let legS_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) := α_S.prodMk (ContinuousMap.const _ w_neg)
  have hHN_1 : legN_H swarmUnitI1 = neckShort_H swarmUnitI0 :=
    Prod.ext hαN_1 (closedD2SegPath_zero w_pos w_neg).symm
  have hHS_0 : neckShort_H swarmUnitI1 = legS_H swarmUnitI0 :=
    Prod.ext hαS_0.symm (closedD2SegPath_one w_pos w_neg)
  let path3_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    swarmPathConcat legN_H (swarmPathConcat neckShort_H legS_H hHS_0) (by rw [swarmPathConcat_zero]; exact hHN_1)
  let fib_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    (ContinuousMap.const _ a_star).prodMk (closedD2SegPath w_pos w_neg)
  let H₃ : SwarmW09BSegHomotopy M (MB_map.comp path3_H) γ_fib :=
    (SwarmW09BSegHomotopy.ofStandardHandle path3_H fib_H
      (by rw [swarmPathConcat_zero]; exact Prod.ext hαN_0 (closedD2SegPath_zero w_pos w_neg).symm)
      (by rw [swarmPathConcat_one, swarmPathConcat_one]; exact Prod.ext hαS_1 (closedD2SegPath_one w_pos w_neg).symm)).map MB_map
  have hMB3_eq : MB_map.comp path3_H =
      swarmPathConcat legN_M (swarmPathConcat neckShort_M legS_M
          (by rw [H_neck.end_eq_one]; exact congrArg S_push hlegS_0))
        (by rw [swarmPathConcat_zero, H_neck.end_eq_zero]; exact congrArg S_push hlegN_1) := by
    ext t; change MB_map (path3_H t) = _
    dsimp only [path3_H, legN_H, legS_H, legN_M, neckShort_M, legS_M, swarmPathConcat,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.prodMk, ContinuousMap.const_apply]
    split_ifs
    · exact (hlegN_MB _).symm
    · rfl
    · exact (hlegS_MB _).symm
  let H₁ := swarmW13_segHomotopy_cast H₁_raw hSf_eq hS3_eq
  let H₃' := swarmW13_segHomotopy_cast H₃ hMB3_eq rfl
  let H := H₁.trans (H₂.trans (H₃'.trans H_fib))
  let BigU : Set M :=
    (S_push '' {u : SphereS2 | u ≠ hitPole}) ∪ Set.range MB_map ∪ R_rib ∪ Set.range H_fib.toContinuousMap
  have hR1 : Set.range H₁.toContinuousMap ⊆ S_push '' {u : SphereS2 | u ≠ hitPole} := by
    change Set.range H₁_raw.toContinuousMap ⊆ _
    rw [SwarmW09BSegHomotopy.map_range]
    rintro _ ⟨u, ⟨p, rfl⟩, rfl⟩
    exact ⟨_, SwarmW09BSegHomotopy.ofPuncturedSphere_avoids hitPole u_f u_3 hu_f_ne hu_3_ne _ _ p, rfl⟩
  have hR2 : Set.range H₂.toContinuousMap ⊆ (S_push '' {u : SphereS2 | u ≠ hitPole}) ∪ R_rib := by
    refine (SwarmW09BSegHomotopy.replaceMiddle_range _ _ _ _ _).trans ?_
    rintro x ((hx | hx) | hx)
    · rcases hx with ⟨t, rfl⟩; exact Or.inl ⟨legN t, hlegN_ne t, rfl⟩
    · exact Or.inr (hR_neck hx)
    · rcases hx with ⟨t, rfl⟩; exact Or.inl ⟨legS t, hlegS_ne t, rfl⟩
  have hR3 : Set.range H₃'.toContinuousMap ⊆ Set.range MB_map := by
    change Set.range H₃.toContinuousMap ⊆ _
    rw [SwarmW09BSegHomotopy.map_range]; exact Set.image_subset_range _ _
  have hRange : Set.range H.toContinuousMap ⊆ BigU := by
    refine (SwarmW09BSegHomotopy.trans_range H₁ _).trans ?_
    rintro x (hx | hx)
    · exact Or.inl (Or.inl (Or.inl (hR1 hx)))
    · rcases SwarmW09BSegHomotopy.trans_range H₂ _ hx with hx2 | hx34
      · rcases hR2 hx2 with hS | hRib
        · exact Or.inl (Or.inl (Or.inl hS))
        · exact Or.inl (Or.inr hRib)
      · rcases SwarmW09BSegHomotopy.trans_range H₃' H_fib hx34 with hx3 | hx4
        · exact Or.inl (Or.inl (Or.inr (hR3 hx3)))
        · exact Or.inr hx4
  have hAvoid_big : Disjoint BigU Obs :=
    ((hAvoid_S.union_left hAvoid_MB).union_left hAvoid_rib).union_left hAvoid_fib
  exact ⟨SwarmW09BParallelHomotopyData.direct H (hAvoid_big.mono_left hRange) (hSmall_all.mono hRange)⟩

private def symChartClampMap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) : C(Euc4, M) :=
  ⟨C.scaledEmbed ∘ a4BallClamp,
    ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff contDiff_a4BallClamp.contMDiff fun z =>
      Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)).continuous⟩

private lemma symChartClampMap_eq_on_ball2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) :
    symChartClampMap C hR z = C.scaledEmbed z := by
  change C.scaledEmbed (a4BallClamp z) = C.scaledEmbed z
  rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hz)]

private lemma symRibEntryU_norm_ge_half : (1 / 2 : ℝ) ≤ ‖(symRibEntryU : Euc 2)‖ := by
  have hsq : ‖(symRibEntryU : Euc 2)‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
    change ‖(WithLp.toLp 2 ![-3 / 4, 0] : Euc 2)‖ ^ 2 = _; rw [norm_sq_toLp2]; norm_num
  nlinarith [norm_nonneg (symRibEntryU : Euc 2)]

private lemma symRibShortB_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_B : FramedDiskBoundary M K} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (t : Set.Icc (0 : ℝ) 1) :
    symChartClampMap C hR (WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0]) =
      M_B.framing (symRibEntryU, closedD2Seg (symSheetOffset hε0 hηM hεM true)
        (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2) := by
  have hmem2 : (WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0] : Euc4) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0] : Euc4)‖ ^ 2 < 4 := by
      rw [norm_sq_toLp4]
      have h12 : |(1 - 2 * t.1) * ε| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hε0]
        have h1 : |1 - 2 * t.1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
        nlinarith
      have s1 := sq_le_sq_of_abs_le h12
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0] : Euc4)]
  have hw0 : (closedD2Seg (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2 : Euc 2) 0 = 0 := by
    simp only [closedD2Seg, symSheetOffset, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_zero, add_zero]
  have hw1 : (closedD2Seg (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2 : Euc 2) 1 =
      (1 - 2 * t.1) * (ε / η_M) := by
    simp only [closedD2Seg, symSheetOffset, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, Bool.false_eq_true]
    ring
  have hu0 : (symRibEntryU : Euc 2) 0 = -3 / 4 := rfl
  have hu1 : (symRibEntryU : Euc 2) 1 = 0 := rfl
  let p_h : StandardHandle := (symRibEntryU, closedD2Seg (symSheetOffset hε0 hηM hεM true)
    (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2)
  refine (symChartClampMap_eq_on_ball2 C hR hmem2).trans ((congrArg C.scaledEmbed ?_).trans
    (hMB_col p_h symRibEntryU_norm_ge_half).symm)
  unfold symFlatMeridianB; dsimp only [p_h]; rw [hw0, hw1, hu0, hu1]
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  fin_cases i
  · change (-1 : ℝ) = -1 + η_M * 0; ring
  · change (1 - 2 * t.1) * ε = η_M * ((1 - 2 * t.1) * (ε / η_M))
    calc (1 - 2 * t.1) * ε = (1 - 2 * t.1) * (η_M * (ε / η_M)) := by rw [mul_div_cancel₀ _ hηM.ne']
      _ = η_M * ((1 - 2 * t.1) * (ε / η_M)) := by ring
  · change (-3 / 32 : ℝ) = (1 / 8 : ℝ) * (-3 / 4); norm_num
  · change (0 : ℝ) = (1 / 8 : ℝ) * 0; norm_num

private lemma symRibShortA_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A : FramedDiskBoundary M K} {M_A : CInfFramedDisc b_A} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (t : Set.Icc (0 : ℝ) 1) :
    symChartClampMap C hR (WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε]) =
      M_A.framing (symRibEntryU, closedD2Seg (symSheetOffset hε0 hηM hεM true)
        (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2) := by
  have hmem2 : (WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε] : Euc4) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε] : Euc4)‖ ^ 2 < 4 := by
      rw [norm_sq_toLp4]
      have h12 : |(1 - 2 * t.1) * ε| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hε0]
        have h1 : |1 - 2 * t.1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
        nlinarith
      have s1 := sq_le_sq_of_abs_le h12
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε] : Euc4)]
  have hw0 : (closedD2Seg (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2 : Euc 2) 0 = 0 := by
    simp only [closedD2Seg, symSheetOffset, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_zero, add_zero]
  have hw1 : (closedD2Seg (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2 : Euc 2) 1 =
      (1 - 2 * t.1) * (ε / η_M) := by
    simp only [closedD2Seg, symSheetOffset, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, Bool.false_eq_true]
    ring
  have hu0 : (symRibEntryU : Euc 2) 0 = -3 / 4 := rfl
  have hu1 : (symRibEntryU : Euc 2) 1 = 0 := rfl
  let p_h : StandardHandle := (symRibEntryU, closedD2Seg (symSheetOffset hε0 hηM hεM true)
    (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2)
  refine (symChartClampMap_eq_on_ball2 C hR hmem2).trans ((congrArg C.scaledEmbed ?_).trans
    (hMA_col p_h symRibEntryU_norm_ge_half).symm)
  unfold symFlatMeridianA; dsimp only [p_h]; rw [hw0, hw1, hu0, hu1]
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  fin_cases i
  · change (-3 / 32 : ℝ) = (1 / 8 : ℝ) * (-3 / 4); norm_num
  · change (0 : ℝ) = (1 / 8 : ℝ) * 0; norm_num
  · change (-1 : ℝ) = -1 + η_M * 0; ring
  · change (1 - 2 * t.1) * ε = η_M * ((1 - 2 * t.1) * (ε / η_M))
    calc (1 - 2 * t.1) * ε = (1 - 2 * t.1) * (η_M * (ε / η_M)) := by rw [mul_div_cancel₀ _ hηM.ne']
      _ = η_M * ((1 - 2 * t.1) * (ε / η_M)) := by ring

/-- **Local Ribbon Filling Homotopy for `±M_B` Parallel-Sheet Pairs (`swarmW13_sym_ribbonB_homotopy`)**:
Produces a `SwarmW09BParallelHomotopyData r η Obs f g x₁ x₂ y₁ y₂` for ANY opposite-sign pair on
the `±M_B` sheets of a `SwarmW13SymContractionSphere` (using ZERO external capping disc — ONLY
`S.sphere.core '' (S² \ {symHitPole})`, `Set.range M_B.framing`, `C.scaledEmbed '' (ball 0 2 ∩ {z₀ ≤ -1/2, z₂ ≤ -3/32})`,
and the local fiber homotopy `H_fib`)! -/
theorem swarmW13_sym_ribbonB_homotopy
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η : ControlRadius} {Obs K : Set M}
    {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ a_star : ClosedD2}
    (u_f : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hu_f_ne : ∀ t, u_f t ≠ symHitPole)
    (hu_f_eq : ∀ t, S.sphere.core (u_f t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (hu_f_0 : u_f swarmUnitI0 = symCapBPoint a_star true)
    (hu_f_1 : u_f swarmUnitI1 = symCapBPoint a_star false)
    (H_fib : SwarmW09BSegHomotopy M
      (M_B.framing.comp ((ContinuousMap.const _ a_star).prodMk
        (closedD2SegPath (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false))))
      (g.comp (closedD2SegPath y₁ y₂)))
    (hAvoid_S : Disjoint (S.sphere.core '' {u : SphereS2 | u ≠ symHitPole}) Obs)
    (hAvoid_MB : Disjoint (Set.range M_B.framing) Obs)
    (hAvoid_rib : Disjoint (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 0 ≤ -1 / 2 ∧ z 2 ≤ -3 / 32}) Obs)
    (hAvoid_fib : Disjoint (Set.range H_fib.toContinuousMap) Obs)
    (hSmall_all : HasControlDiameter r η
      ((S.sphere.core '' {u : SphereS2 | u ≠ symHitPole}) ∪ Set.range M_B.framing ∪
        (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 0 ≤ -1 / 2 ∧ z 2 ≤ -3 / 32}) ∪
        Set.range H_fib.toContinuousMap)) :
    Nonempty (SwarmW09BParallelHomotopyData r η Obs f g x₁ x₂ y₁ y₂) := by
  let w_pos := symSheetOffset hε0 hηM hεM true
  let w_neg := symSheetOffset hε0 hηM hεM false
  let α_N : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath a_star symRibEntryU
  let α_S : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath symRibEntryU a_star
  let legN : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    ⟨fun t => symCapBPoint (α_N t) true, (continuous_symCapBPoint true).comp α_N.continuous⟩
  let legS : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    ⟨fun t => symCapBPoint (α_S t) false, (continuous_symCapBPoint false).comp α_S.continuous⟩
  obtain ⟨Hrib_euc, hHrib_prop⟩ := symCore_ribbonB_segHomotopy hε0 hε1
  have hrib_cl_eq : ∀ t : Set.Icc (0 : ℝ) 1,
      symChartClampMap C hR (symCore ε (symRibArcB t).1) = S.sphere.core (symRibArcB t) := fun t => by
    rw [symChartClampMap_eq_on_ball2 C hR (symCore_mem_ball2 hε0 hε1 (symRibArcB t)), symRibArcB_core_eq S t]
  let H_neck : SwarmW09BSegHomotopy M (S.sphere.core.comp symRibArcB)
      (M_B.framing.comp ((ContinuousMap.const _ symRibEntryU).prodMk (closedD2SegPath w_pos w_neg))) :=
    swarmW13_segHomotopy_cast (Hrib_euc.symm.map (symChartClampMap C hR))
      (ContinuousMap.ext hrib_cl_eq)
      (ContinuousMap.ext (symRibShortB_eq hR hε0 hε1 hηM hεM hMB_col))
  have hR_neck : Set.range H_neck.toContinuousMap ⊆
      C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 0 ≤ -1 / 2 ∧ z 2 ≤ -3 / 32} := by
    rintro _ ⟨p, rfl⟩
    have hp := hHrib_prop (⟨1 - p.1.1, sub_nonneg.mpr p.1.2.2, by linarith [p.1.2.1]⟩, p.2)
    refine ⟨_, hp, (symChartClampMap_eq_on_ball2 C hR hp.1).symm⟩
  exact swarmW13_ribbon_of_neckHomotopy S.sphere.core symHitPole M_B.framing u_f legN symRibArcB legS
    hu_f_ne (fun _ => symCapBPoint_ne_hitPole _ _) symRibArcB_ne_hitPole (fun _ => symCapBPoint_ne_hitPole _ _)
    hu_f_eq
    (by change symCapBPoint (α_N swarmUnitI0) true = _; rw [closedD2SegPath_zero, hu_f_0])
    (by change symCapBPoint (α_N swarmUnitI1) true = _; rw [closedD2SegPath_one, symRibArcB_zero_eq])
    (by change _ = symCapBPoint (α_S swarmUnitI0) false; rw [closedD2SegPath_zero, symRibArcB_one_eq])
    (by change symCapBPoint (α_S swarmUnitI1) false = _; rw [closedD2SegPath_one, hu_f_1])
    α_N α_S (closedD2SegPath_zero _ _) (closedD2SegPath_one _ _) (closedD2SegPath_zero _ _) (closedD2SegPath_one _ _)
    (fun t => symCapBPoint_core_eq hε0 hηM hεM S (α_N t) true)
    (fun t => symCapBPoint_core_eq hε0 hηM hεM S (α_S t) false)
    H_neck H_fib _ hR_neck hAvoid_S hAvoid_MB hAvoid_rib hAvoid_fib hSmall_all

/-- **Local Ribbon Filling Homotopy for `±M_A` Parallel-Sheet Pairs (`swarmW13_sym_ribbonA_homotopy`)**:
Exact symmetric counterpart of `swarmW13_sym_ribbonB_homotopy` on the `±M_A` sheets! -/
theorem swarmW13_sym_ribbonA_homotopy
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η : ControlRadius} {Obs K : Set M}
    {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ a_star : ClosedD2}
    (u_f : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hu_f_ne : ∀ t, u_f t ≠ symHitPole)
    (hu_f_eq : ∀ t, S.sphere.core (u_f t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (hu_f_0 : u_f swarmUnitI0 = symCapAPoint a_star true)
    (hu_f_1 : u_f swarmUnitI1 = symCapAPoint a_star false)
    (H_fib : SwarmW09BSegHomotopy M
      (M_A.framing.comp ((ContinuousMap.const _ a_star).prodMk
        (closedD2SegPath (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false))))
      (g.comp (closedD2SegPath y₁ y₂)))
    (hAvoid_S : Disjoint (S.sphere.core '' {u : SphereS2 | u ≠ symHitPole}) Obs)
    (hAvoid_MA : Disjoint (Set.range M_A.framing) Obs)
    (hAvoid_rib : Disjoint (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 2 ≤ -1 / 2 ∧ z 0 ≤ -3 / 32}) Obs)
    (hAvoid_fib : Disjoint (Set.range H_fib.toContinuousMap) Obs)
    (hSmall_all : HasControlDiameter r η
      ((S.sphere.core '' {u : SphereS2 | u ≠ symHitPole}) ∪ Set.range M_A.framing ∪
        (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 2 ≤ -1 / 2 ∧ z 0 ≤ -3 / 32}) ∪
        Set.range H_fib.toContinuousMap)) :
    Nonempty (SwarmW09BParallelHomotopyData r η Obs f g x₁ x₂ y₁ y₂) := by
  let w_pos := symSheetOffset hε0 hηM hεM true
  let w_neg := symSheetOffset hε0 hηM hεM false
  let α_N : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath a_star symRibEntryU
  let α_S : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath symRibEntryU a_star
  let legN : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    ⟨fun t => symCapAPoint (α_N t) true, (continuous_symCapAPoint true).comp α_N.continuous⟩
  let legS : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    ⟨fun t => symCapAPoint (α_S t) false, (continuous_symCapAPoint false).comp α_S.continuous⟩
  obtain ⟨Hrib_euc, hHrib_prop⟩ := symCore_ribbonA_segHomotopy hε0 hε1
  have hrib_cl_eq : ∀ t : Set.Icc (0 : ℝ) 1,
      symChartClampMap C hR (symCore ε (symRibArcA t).1) = S.sphere.core (symRibArcA t) := fun t => by
    rw [symChartClampMap_eq_on_ball2 C hR (symCore_mem_ball2 hε0 hε1 (symRibArcA t)), symRibArcA_core_eq S t]
  let H_neck : SwarmW09BSegHomotopy M (S.sphere.core.comp symRibArcA)
      (M_A.framing.comp ((ContinuousMap.const _ symRibEntryU).prodMk (closedD2SegPath w_pos w_neg))) :=
    swarmW13_segHomotopy_cast (Hrib_euc.symm.map (symChartClampMap C hR))
      (ContinuousMap.ext hrib_cl_eq)
      (ContinuousMap.ext (symRibShortA_eq hR hε0 hε1 hηM hεM hMA_col))
  have hR_neck : Set.range H_neck.toContinuousMap ⊆
      C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 2 ≤ -1 / 2 ∧ z 0 ≤ -3 / 32} := by
    rintro _ ⟨p, rfl⟩
    have hp := hHrib_prop (⟨1 - p.1.1, sub_nonneg.mpr p.1.2.2, by linarith [p.1.2.1]⟩, p.2)
    refine ⟨_, hp, (symChartClampMap_eq_on_ball2 C hR hp.1).symm⟩
  exact swarmW13_ribbon_of_neckHomotopy S.sphere.core symHitPole M_A.framing u_f legN symRibArcA legS
    hu_f_ne (fun _ => symCapAPoint_ne_hitPole _ _) symRibArcA_ne_hitPole (fun _ => symCapAPoint_ne_hitPole _ _)
    hu_f_eq
    (by change symCapAPoint (α_N swarmUnitI0) true = _; rw [closedD2SegPath_zero, hu_f_0])
    (by change symCapAPoint (α_N swarmUnitI1) true = _; rw [closedD2SegPath_one, symRibArcA_zero_eq])
    (by change _ = symCapAPoint (α_S swarmUnitI0) false; rw [closedD2SegPath_zero, symRibArcA_one_eq])
    (by change symCapAPoint (α_S swarmUnitI1) false = _; rw [closedD2SegPath_one, hu_f_1])
    α_N α_S (closedD2SegPath_zero _ _) (closedD2SegPath_one _ _) (closedD2SegPath_zero _ _) (closedD2SegPath_one _ _)
    (fun t => symCapAPoint_core_eq hε0 hηM hεM S (α_N t) true)
    (fun t => symCapAPoint_core_eq hε0 hηM hεM S (α_S t) false)
    H_neck H_fib _ hR_neck hAvoid_S hAvoid_MA hAvoid_rib hAvoid_fib hSmall_all

end LocalRibbonHomotopyManifold

end Poincare4DModern.Core
