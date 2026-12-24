/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteB1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Route Slice B1: Core-Invariant Collar Spiral / Radial Slide Helper
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteB1_4D`)

Zero-`SwFinal_99B`-dependency single-crossing collar spiral/radial slide `s1pr_collar_spiral_slide_coreInv`
using `Step1PreRouteA_4D.s1pr_guidedTube_slide_keepW`:
builds compactly-supported `Φ_sp` on `B_sp = Φ_sp_chart '' K_sp_box ⊆ V_room_sp` carrying
`(r₀ • rot α₀ e₀, w) ↦ (r₁ • rot θ₁ e₀, w)` for `‖w‖ ≤ r_sp_box / 2` and preserving BOTH:
1. `Set.range C.disc.core` (`Φ_sp x ∈ Set.range C.disc.core ↔ x ∈ Set.range C.disc.core`);
2. `r_low`-collar containment (`Φ_sp x ∈ Core_{≥ r_col} → x ∈ Core_{≥ r_col} ∨ x ∈ Core_{near spU}`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreRouteB1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Core-Invariant Collar Spiral / Radial Slide (`s1pr_collar_spiral_slide_coreInv`)**:
Given `r_col ≤ r₀ < r₁ < 1`, angles `α₀ θ₁ : ℝ`, and open room `V_room_sp` around the spiral/radial arc
`spU s = (r₀ + s * (r₁ - r₀)) • rot (α₀ + s * (θ₁ - α₀)) e₀` (`s ∈ [0, 1]`), builds compactly-supported
`Φ_sp` on `B_sp = Φ_sp_chart '' K_sp_box ⊆ V_room_sp` preserving `Set.range C.disc.core` pointwise-as-a-set
and localizing preimages of `Core_{≥ r_col}`. -/
theorem s1pr_collar_spiral_slide_coreInv
    {K_obs : Set M} {bd : FramedDiskBoundary M K_obs} (C : SmoothCap4D bd)
    {r_col r₀ r₁ α₀ θ₁ : ℝ}
    (hrcol0 : 0 < r_col) (hr0_ge : r_col ≤ r₀) (hr01 : r₀ < r₁) (hr1_lt1 : r₁ < 1)
    (hself : ∀ q₁ q₂ : ClosedD2, q₁ ≠ q₂ → C.disc.core q₁ = C.disc.core q₂ → ‖q₁.1‖ < r_col ∧ ‖q₂.1‖ < r_col)
    {V_room_sp : Set M} (hV_open : IsOpen V_room_sp)
    (hK_in_V : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      C.disc.extMap (euc2ProdToEuc4 ((r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0, 0)) ∈ V_room_sp)
    {r_lo_guard : ℝ} (hrlo_lt : r_lo_guard < r₀) :
    let spMap : Euc4 → Euc4 := sub24Seal10SpiralMap r₀ r₁ α₀ θ₁
    let Φ_sp_chart : Euc4 → M := C.disc.extMap ∘ spMap
    ∃ (r_sp_box : ℝ) (Φ_sp : SmoothDiffeo4D M),
      0 < r_sp_box ∧
      let K_sp_box : Set Euc4 :=
        {z : Euc4 | z 0 ∈ Set.Icc (-2 * r_sp_box) (1 + 2 * r_sp_box) ∧
          z 1 ∈ Set.Icc (-r_sp_box) r_sp_box ∧ ‖euc4SndCLM z‖ ≤ r_sp_box}
      let B_sp : Set M := Φ_sp_chart '' K_sp_box
      IsCompact B_sp ∧
      B_sp ⊆ V_room_sp ∧
      (∀ x : M, x ∉ B_sp → Φ_sp x = x) ∧
      MapsTo Φ_sp B_sp B_sp ∧
      (∀ x : M, Φ_sp x ∈ Set.range C.disc.core ↔ x ∈ Set.range C.disc.core) ∧
      (∀ x : M, ∀ r_cut : ℝ, r_col ≤ r_cut →
        Φ_sp x ∈ C.disc.core '' {q : ClosedD2 | r_cut ≤ ‖q.1‖} →
        x ∈ C.disc.core '' {q : ClosedD2 | r_cut ≤ ‖q.1‖} ∨
        x ∈ C.disc.core '' {q : ClosedD2 | r_lo_guard < ‖q.1‖ ∧ ‖q.1‖ < 1}) ∧
      (∀ w : Euc 2, ‖w‖ ≤ r_sp_box / 2 →
        Φ_sp (C.disc.extMap (euc2ProdToEuc4 (r₀ • rotAngle2D α₀ torusBaseE0, w))) =
          C.disc.extMap (euc2ProdToEuc4 (r₁ • rotAngle2D θ₁ torusBaseE0, w))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  intro spMap Φ_sp_chart
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hr0_pos : 0 < r₀ := by linarith
  let δ_sp : ℝ := min (min (r₀ / (2 * (r₁ - r₀))) ((1 - r₁) / (2 * (r₁ - r₀))))
    ((r₀ - r_lo_guard) / (2 * (r₁ - r₀)))
  have hδsp0 : 0 < δ_sp := lt_min (lt_min (div_pos hr0_pos (by linarith)) (div_pos (by linarith) (by linarith)))
    (div_pos (by linarith) (by linarith))
  have hsp_reg := sub24Seal10_spiralMap_regular (r₀ := r₀) (r₁ := r₁) (α₀ := α₀) (θ₁ := θ₁) (δ_s := δ_sp)
    hr0_pos hr01 hr1_lt1 hδsp0
    (by
      have hle : δ_sp ≤ r₀ / (2 * (r₁ - r₀)) := (min_le_left _ _).trans (min_le_left _ _)
      have hm := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ r₁ - r₀)
      have hs : r₀ / (2 * (r₁ - r₀)) * (r₁ - r₀) = r₀ / 2 := by field_simp [(by linarith : r₁ - r₀ ≠ 0)]
      linarith)
    (by
      have hle : δ_sp ≤ (1 - r₁) / (2 * (r₁ - r₀)) := (min_le_left _ _).trans (min_le_right _ _)
      have hm := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ r₁ - r₀)
      have hs : (1 - r₁) / (2 * (r₁ - r₀)) * (r₁ - r₀) = (1 - r₁) / 2 := by field_simp [(by linarith : r₁ - r₀ ≠ 0)]
      linarith)
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hKeq : K_seg = (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) '' Set.Icc 0 1 := by
    ext z; constructor
    · rintro ⟨h0, h1, h2, h3⟩; refine ⟨z 0, h0, ?_⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have hseg_c : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; all_goals exact continuous_const)
  have hK_cpt : IsCompact K_seg := by rw [hKeq]; exact isCompact_Icc.image hseg_c
  have hΦ_cont : Continuous Φ_sp_chart := C.disc.contMDiff_extMap.continuous.comp hsp_reg.2.1.continuous
  let U_dom : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-δ_sp) (1 + δ_sp) ∧ |z 1| < 1 ∧ ‖euc4SndCLM z‖ < 1}
  let U_pre : Set Euc4 := U_dom ∩ (spMap ⁻¹' U_bij) ∩ (Φ_sp_chart ⁻¹' V_room_sp)
  have hU_open : IsOpen U_pre :=
    (hsp_reg.1.inter (hUbij_open.preimage hsp_reg.2.1.continuous)).inter (hV_open.preimage hΦ_cont)
  have hsp_axis (s : ℝ) : spMap (WithLp.toLp 2 ![s, 0, 0, 0]) =
      euc2ProdToEuc4 ((r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0, 0) := by
    dsimp only [spMap, sub24Seal10SpiralMap]; congr 1; apply Prod.ext
    · change (r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀) + 0) torusBaseE0 = _; rw [add_zero]
    · ext i; fin_cases i <;> rfl
  have hK_sub_U : K_seg ⊆ U_pre := fun z hz => by
    rw [hKeq] at hz; rcases hz with ⟨s, hs, rfl⟩
    have hnorm : ‖(r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0‖ = r₀ + s * (r₁ - r₀) := by
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hs.1]), s1pr_rotBase_norm, mul_one]
    refine ⟨⟨⟨⟨by change -δ_sp < s; linarith [hs.1], by change s < 1 + δ_sp; linarith [hs.2]⟩,
      by simp, by have h0 : euc4SndCLM (WithLp.toLp 2 ![s, 0, 0, 0]) = 0 := by ext i; fin_cases i <;> rfl
                  rw [h0, norm_zero]; norm_num⟩, ?_⟩, ?_⟩
    · change spMap _ ∈ U_bij; rw [hsp_axis s]
      exact hUbij_sub ⟨(⟨_, mem_closedBall_zero_iff.mpr (by rw [hnorm]; nlinarith [hs.2])⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    · change C.disc.extMap (spMap _) ∈ V_room_sp; rw [hsp_axis s]; exact hK_in_V s hs
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sp_chart U_pre :=
    (C.disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
      hsp_reg.2.1.contMDiff.contMDiffOn (fun _ _ => Set.mem_univ _)
  have hΦ_bij : ∀ z ∈ U_pre, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sp_chart z) ∘ Φ_sp_chart) z) := fun z hz => by
    let c := chartAt Euc4 (Φ_sp_chart z)
    have hD1 : DifferentiableAt ℝ (c ∘ C.disc.extMap) (spMap z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (spMap z)
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ spMap z := (hsp_reg.2.1.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((c ∘ C.disc.extMap) ∘ spMap) z)
    rw [fderiv_comp z hD1 hD2]
    exact (hUbij (spMap z) hz.1.2).comp (hsp_reg.2.2.2.1 z hz.1.1)
  have hΦ_injK : Set.InjOn Φ_sp_chart K_seg := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [hKeq] at hz₁ hz₂; rcases hz₁ with ⟨s₁, hs₁, rfl⟩; rcases hz₂ with ⟨s₂, hs₂, rfl⟩
    let mkPt (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ClosedD2 :=
      ⟨(r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hs.1]), s1pr_rotBase_norm, mul_one]; nlinarith [hs.2])⟩
    have he (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : Φ_sp_chart (WithLp.toLp 2 ![s, 0, 0, 0]) = C.disc.core (mkPt s hs) := by
      change C.disc.extMap (spMap _) = _; rw [hsp_axis s]
      exact C.disc.extMap_eq (mkPt s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [he s₁ hs₁, he s₂ hs₂] at hEq
    have hpt : mkPt s₁ hs₁ = mkPt s₂ hs₂ := by
      by_contra hne
      have hlt := (hself _ _ hne hEq).1
      have hn : ‖(mkPt s₁ hs₁).1‖ = r₀ + s₁ * (r₁ - r₀) := by
        dsimp only [mkPt]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hs₁.1]), s1pr_rotBase_norm, mul_one]
      rw [hn] at hlt; nlinarith [hs₁.1]
    have hn1 : ‖(mkPt s₁ hs₁).1‖ = r₀ + s₁ * (r₁ - r₀) := by
      dsimp only [mkPt]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hs₁.1]), s1pr_rotBase_norm, mul_one]
    have hn2 : ‖(mkPt s₂ hs₂).1‖ = r₀ + s₂ * (r₁ - r₀) := by
      dsimp only [mkPt]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hs₂.1]), s1pr_rotBase_norm, mul_one]
    have hseq : s₁ = s₂ := by have := congrArg (fun q : ClosedD2 => ‖q.1‖) hpt; rw [hn1, hn2] at this; nlinarith
    rw [hseq]
  obtain ⟨ε_sp, hε0, hε_sub, hε_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hU_open hK_cpt hK_sub_U hΦ_cd hΦ_bij hΦ_injK
  -- Open image `O_sp := spMap '' Metric.thickening ε_sp K_seg` and compact core complement `Z_out_sp`.
  have hOsp_open : IsOpen (spMap '' Metric.thickening ε_sp K_seg) := by
    have hsub_dom : Metric.thickening ε_sp K_seg ⊆ U_dom := fun z hz => (hε_sub hz).1.1
    exact r2b_open_image_of_local_diffeo hsp_reg.1 Metric.isOpen_thickening hsub_dom
      hsp_reg.2.1.contMDiff.contMDiffOn (fun z hz => by
        change Function.Bijective (fderiv ℝ (id ∘ spMap) z); exact hsp_reg.2.2.2.1 z hz)
  let qEmb : ClosedD2 → Euc4 := fun q => handleToEuc4 (q, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hqEmb_c : Continuous qEmb :=
    euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  let Z_out_sp : Set M := C.disc.core '' {q : ClosedD2 | qEmb q ∉ spMap '' Metric.thickening ε_sp K_seg}
  have hZout_cl : IsClosed Z_out_sp :=
    (((hOsp_open.isClosed_compl.preimage hqEmb_c).isCompact).image C.disc.core.continuous).isClosed
  have hK_disj_Zout : K_seg ⊆ Metric.thickening ε_sp K_seg ∩ (Φ_sp_chart ⁻¹' Z_out_spᶜ) := by
    intro z hz
    refine ⟨Metric.self_subset_thickening hε0 K_seg hz, ?_⟩
    rw [hKeq] at hz; rcases hz with ⟨s, hs, rfl⟩
    rintro ⟨q, hq_out, hEq⟩
    let spPt : ClosedD2 := ⟨(r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hs.1]), s1pr_rotBase_norm, mul_one]; nlinarith [hs.2])⟩
    have hEq' : C.disc.core q = C.disc.core spPt := by
      have h1 : Φ_sp_chart (WithLp.toLp 2 ![s, 0, 0, 0]) = C.disc.core spPt := by
        change C.disc.extMap (spMap _) = _; rw [hsp_axis s]
        exact C.disc.extMap_eq (spPt, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact hEq.trans h1
    have hq_eq : q = spPt := by
      by_contra hne
      have hlt := (hself q spPt hne hEq').2
      have hn : ‖spPt.1‖ = r₀ + s * (r₁ - r₀) := by
        dsimp only [spPt]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hs.1]), s1pr_rotBase_norm, mul_one]
      rw [hn] at hlt; nlinarith [hs.1]
    apply hq_out
    refine ⟨WithLp.toLp 2 ![s, 0, 0, 0], Metric.self_subset_thickening hε0 K_seg ⟨hs, rfl, rfl, rfl⟩, ?_⟩
    rw [hq_eq, hsp_axis s]; rfl
  obtain ⟨ε_2, hε20, hε2_sub⟩ := s1pr_exists_thickening_subset_open hK_cpt
    (Metric.isOpen_thickening.inter (hZout_cl.isOpen_compl.preimage hΦ_cont)) hK_disj_Zout
  let r_lim : ℝ := min (ε_2 / 8) (1 / 4)
  have hr0 : 0 < r_lim := lt_min (by positivity) (by norm_num)
  have hbox_thick2 : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_lim - r_lim) (1 + r_lim + r_lim) ∧
      z 1 ∈ Set.Icc (-r_lim) r_lim ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_lim} ⊆ Metric.thickening ε_2 K_seg := by
    intro z hz
    let s_cl : ℝ := max 0 (min 1 (z 0))
    have hscl : s_cl ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hdz0 : |z 0 - s_cl| ≤ 2 * r_lim := by
      by_cases h0 : z 0 ≤ 0
      · have hs0e : s_cl = 0 := le_antisymm (max_le le_rfl ((min_le_right _ _).trans h0)) (le_max_left _ _)
        rw [hs0e]; exact abs_le.mpr ⟨by linarith [hz.1.1], by linarith⟩
      · by_cases h1 : z 0 ≤ 1
        · have hsz : s_cl = z 0 := le_antisymm (max_le (by linarith) (min_le_right _ _))
            (le_max_of_le_right (le_min h1 le_rfl))
          rw [hsz, sub_self, abs_zero]; linarith
        · have hsr : s_cl = 1 := le_antisymm (max_le zero_le_one (min_le_left _ _))
            (le_max_of_le_right (le_min le_rfl (le_of_not_ge h1)))
          rw [hsr]; exact abs_le.mpr ⟨by linarith, by linarith [hz.1.2]⟩
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![s_cl, 0, 0, 0], ⟨hscl, rfl, rfl, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖z - WithLp.toLp 2 ![s_cl, 0, 0, 0]‖ ^ 2 = (z 0 - s_cl) ^ 2 + (z 1) ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero, Real.norm_eq_abs, sq_abs]
      change (z 0 - s_cl) ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = (z 0 - s_cl) ^ 2 + z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2); ring
    have h0sq : (z 0 - s_cl) ^ 2 ≤ (2 * r_lim) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0 - s_cl)]
    have h1sq : (z 1) ^ 2 ≤ r_lim ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), abs_le.mpr hz.2.1]
    have h2sq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ r_lim ^ 2 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2, hz.2.2]
    have hle_eps : 4 * r_lim ≤ ε_2 / 2 := by linarith [min_le_left (ε_2 / 8) (1 / 4 : ℝ)]
    nlinarith [norm_nonneg (z - WithLp.toLp 2 ![s_cl, 0, 0, 0])]
  have hbox_thick : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_lim - r_lim) (1 + r_lim + r_lim) ∧
      z 1 ∈ Set.Icc (-r_lim) r_lim ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_lim} ⊆ Metric.thickening ε_sp K_seg :=
    hbox_thick2.trans (hε2_sub.trans Set.inter_subset_left)
  obtain ⟨Φ_sp, hΦout, hΦmaps, hΦkeep, hΦact⟩ :=
    s1pr_guidedTube_slide_keepW Metric.isOpen_thickening (hΦ_cd.mono hε_sub)
      (fun z hz => hΦ_bij z (hε_sub hz)) hε_inj zero_lt_one hr0 hr0 hr0 (half_pos hr0) (half_lt_self hr0) hbox_thick
  let boxOpen : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (0 - r_lim - r_lim) (1 + r_lim + r_lim) ∧
      z 1 ∈ Set.Ioo (-r_lim) r_lim ∧ ‖(euc4ToEuc2Prod z).2‖ < r_lim}
  let K_box : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (-2 * r_lim) (1 + 2 * r_lim) ∧
      z 1 ∈ Set.Icc (-r_lim) r_lim ∧ ‖euc4SndCLM z‖ ≤ r_lim}
  have hKeq2 : K_box = {z : Euc4 | z 0 ∈ Set.Icc (0 - r_lim - r_lim) (1 + r_lim + r_lim) ∧
      z 1 ∈ Set.Icc (-r_lim) r_lim ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_lim} := by
    ext z; simp only [K_box, mem_ofPred_eq]; constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩
    · exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    · exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
  have hbo_sub : boxOpen ⊆ K_box := fun z hz => by
    rw [hKeq2]; exact ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩
  have hsp_snd (z : Euc4) : euc4SndCLM (spMap z) = euc4SndCLM z := by ext i; fin_cases i <;> rfl
  have hrad_bd (z : Euc4) (hz : z ∈ K_box) :
      r_lo_guard < ‖(euc4ToEuc2Prod (spMap z)).1‖ ∧ ‖(euc4ToEuc2Prod (spMap z)).1‖ < 1 := by
    have hz_dom := (hε_sub (hbox_thick (hKeq2 ▸ hz))).1.1
    have hlo : r_lo_guard < r₀ + z 0 * (r₁ - r₀) := by
      have hle : δ_sp ≤ (r₀ - r_lo_guard) / (2 * (r₁ - r₀)) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ r₁ - r₀)
      have hs : (r₀ - r_lo_guard) / (2 * (r₁ - r₀)) * (r₁ - r₀) = (r₀ - r_lo_guard) / 2 := by
        field_simp [(by linarith : r₁ - r₀ ≠ 0)]
      nlinarith [hz_dom.1.1]
    have hhi : r₀ + z 0 * (r₁ - r₀) < 1 := by
      have hle : δ_sp ≤ (1 - r₁) / (2 * (r₁ - r₀)) := (min_le_left _ _).trans (min_le_right _ _)
      have hm := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ r₁ - r₀)
      have hs : (1 - r₁) / (2 * (r₁ - r₀)) * (r₁ - r₀) = (1 - r₁) / 2 := by field_simp [(by linarith : r₁ - r₀ ≠ 0)]
      nlinarith [hz_dom.1.2]
    have hpos : 0 < r₀ + z 0 * (r₁ - r₀) := by
      have hle : δ_sp ≤ r₀ / (2 * (r₁ - r₀)) := (min_le_left _ _).trans (min_le_left _ _)
      have hm := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ r₁ - r₀)
      have hs : r₀ / (2 * (r₁ - r₀)) * (r₁ - r₀) = r₀ / 2 := by field_simp [(by linarith : r₁ - r₀ ≠ 0)]
      nlinarith [hz_dom.1.1]
    have hnorm : ‖(euc4ToEuc2Prod (spMap z)).1‖ = r₀ + z 0 * (r₁ - r₀) := by
      have hfst : (euc4ToEuc2Prod (spMap z)).1 =
          (r₀ + z 0 * (r₁ - r₀)) • rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0 := by
        dsimp only [spMap, sub24Seal10SpiralMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hfst, norm_smul, Real.norm_of_nonneg hpos.le, s1pr_rotBase_norm, mul_one]
    rw [hnorm]; exact ⟨hlo, hhi⟩
  have hCore_iff (z : Euc4) (hz : z ∈ K_box) :
      Φ_sp_chart z ∈ Set.range C.disc.core ↔ z 2 = 0 ∧ z 3 = 0 := by
    constructor
    · rintro ⟨q, hq_eq⟩
      have hnotZ : C.disc.core q ∉ Z_out_sp := by
        rw [hq_eq]; exact (hε2_sub (hbox_thick2 (hKeq2 ▸ hz))).2
      have hq_in : qEmb q ∈ spMap '' Metric.thickening ε_sp K_seg := by
        by_contra hout; exact hnotZ ⟨q, hout, rfl⟩
      rcases hq_in with ⟨z_q, hzq_th, hzq_eq⟩
      have hch_eq : Φ_sp_chart z_q = Φ_sp_chart z := by
        dsimp only [Φ_sp_chart, Function.comp_def]; rw [hzq_eq]
        exact (C.disc.extMap_eq (q, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hq_eq
      have hz_eq : z_q = z := hε_inj hzq_th (hbox_thick (hKeq2 ▸ hz)) hch_eq
      have hsnd : euc4SndCLM z = 0 := by
        rw [← hz_eq, ← hsp_snd, hzq_eq]; ext i; fin_cases i <;> rfl
      exact ⟨congrArg (fun v : Euc 2 => v 0) hsnd, congrArg (fun v : Euc 2 => v 1) hsnd⟩
    · rintro ⟨h2, h3⟩
      let q_z : ClosedD2 := ⟨(euc4ToEuc2Prod (spMap z)).1, mem_closedBall_zero_iff.mpr (hrad_bd z hz).2.le⟩
      refine ⟨q_z, ?_⟩
      have hqz_e : spMap z = handleToEuc4 (q_z, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        have hsnd : euc4SndCLM (spMap z) = 0 := by rw [hsp_snd]; ext i; fin_cases i <;> assumption
        ext k; fin_cases k
        · rfl
        · rfl
        · exact congrArg (fun v : Euc 2 => v 0) hsnd
        · exact congrArg (fun v : Euc 2 => v 1) hsnd
      change C.disc.core q_z = C.disc.extMap (spMap z)
      rw [hqz_e, C.disc.extMap_eq]; rfl
  refine ⟨r_lim, Φ_sp, hr0, (s1pr_isCompact_box _ _ _ _).image hΦ_cont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (hε_sub (hbox_thick (hKeq2 ▸ hz))).2
  · intro x hx; exact hΦout x fun hm => hx (Set.image_mono hbo_sub hm)
  · intro x hx
    by_cases hbo : x ∈ Φ_sp_chart '' boxOpen
    · exact Set.image_mono hbo_sub (hΦmaps hbo)
    · rw [hΦout x hbo]; exact hx
  · intro x
    by_cases hbo : x ∈ Φ_sp_chart '' boxOpen
    · rcases hbo with ⟨z, hz, rfl⟩
      obtain ⟨z', hz', hEq, _, h2, h3⟩ := hΦkeep z hz
      rw [hEq, hCore_iff z' (hbo_sub hz'), hCore_iff z (hbo_sub hz), h2, h3]
    · rw [hΦout x hbo]
  · intro x r_cut _ hmem
    by_cases hbo : x ∈ Φ_sp_chart '' boxOpen
    · right
      rcases hbo with ⟨z, hz, rfl⟩
      obtain ⟨z', hz', hEq, _, h2, h3⟩ := hΦkeep z hz
      have hrange : Φ_sp_chart z' ∈ Set.range C.disc.core := by
        rw [← hEq]; rcases hmem with ⟨q, _, hq⟩; exact ⟨q, hq⟩
      have ⟨hz'2, hz'3⟩ := (hCore_iff z' (hbo_sub hz')).mp hrange
      have hz2 : z 2 = 0 := h2.symm.trans hz'2
      have hz3 : z 3 = 0 := h3.symm.trans hz'3
      let q_z : ClosedD2 := ⟨(euc4ToEuc2Prod (spMap z)).1, mem_closedBall_zero_iff.mpr (hrad_bd z (hbo_sub hz)).2.le⟩
      refine ⟨q_z, hrad_bd z (hbo_sub hz), ?_⟩
      have hqz_e : spMap z = handleToEuc4 (q_z, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        have hsnd : euc4SndCLM (spMap z) = 0 := by rw [hsp_snd]; ext i; fin_cases i <;> assumption
        ext k; fin_cases k
        · rfl
        · rfl
        · exact congrArg (fun v : Euc 2 => v 0) hsnd
        · exact congrArg (fun v : Euc 2 => v 1) hsnd
      change C.disc.core q_z = C.disc.extMap (spMap z)
      rw [hqz_e, C.disc.extMap_eq]; rfl
    · left; rwa [hΦout x hbo] at hmem
  · intro w hw
    have hact := hΦact 0 0 w (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) hw
    rw [add_zero, add_zero] at hact
    have hev0 : Φ_sp_chart (WithLp.toLp 2 ![0, 0, w 0, w 1]) =
        C.disc.extMap (euc2ProdToEuc4 (r₀ • rotAngle2D α₀ torusBaseE0, w)) := by
      change C.disc.extMap (sub24Seal10SpiralMap _ _ _ _ (WithLp.toLp 2 ![0, 0, w 0, w 1])) = _
      congr 1; unfold sub24Seal10SpiralMap; congr 1; apply Prod.ext
      · change (r₀ + 0 * (r₁ - r₀)) • rotAngle2D (α₀ + 0 * (θ₁ - α₀) + 0) torusBaseE0 = _
        rw [zero_mul, add_zero, zero_mul, add_zero, add_zero]
      · ext i; fin_cases i <;> rfl
    have hev1 : Φ_sp_chart (WithLp.toLp 2 ![1, 0, w 0, w 1]) =
        C.disc.extMap (euc2ProdToEuc4 (r₁ • rotAngle2D θ₁ torusBaseE0, w)) := by
      change C.disc.extMap (sub24Seal10SpiralMap _ _ _ _ (WithLp.toLp 2 ![1, 0, w 0, w 1])) = _
      congr 1; unfold sub24Seal10SpiralMap; congr 1; apply Prod.ext
      · change (r₀ + 1 * (r₁ - r₀)) • rotAngle2D (α₀ + 1 * (θ₁ - α₀) + 0) torusBaseE0 = _
        have h1 : r₀ + 1 * (r₁ - r₀) = r₁ := by ring
        have h2 : α₀ + 1 * (θ₁ - α₀) + 0 = θ₁ := by ring
        rw [h1, h2]
      · ext i; fin_cases i <;> rfl
    rw [hev0, hev1] at hact; exact hact

end PreRouteB1

#print axioms s1pr_collar_spiral_slide_coreInv

end Poincare4DModern.Core
