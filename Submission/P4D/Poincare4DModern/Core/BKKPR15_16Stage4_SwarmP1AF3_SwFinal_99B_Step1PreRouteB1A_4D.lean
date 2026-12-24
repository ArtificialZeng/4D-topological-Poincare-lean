/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteA_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Route Slice B1A: Core-Invariant Chord Slide Helper
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteB1A_4D`)

Zero-`SwFinal_99B`-dependency single-crossing chord slide `s1pr_chord_slide_coreInv` using
`Step1PreRouteA_4D.s1pr_guidedTube_slide_keepW`:
builds compactly-supported `Φ_ch` on `B_ch = Φ_ch_chart '' K_ch_box ⊆ V_room_ch` carrying
`(v₀, w) ↦ (chU s_ring, w)` for `‖w‖ ≤ r_ch_box / 2` and preserving the `r_col`-collar core
(`Φ_ch x ∈ Core_{≥ r_col} → x ∈ Core_{≥ r_col} ∨ x ∈ Core_{near chU}`).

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

section PreRouteB1A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compact subset of open set has a positive thickening contained in it. -/
lemma s1pr_exists_thickening_subset_open {K U : Set Euc4} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.thickening ε K ⊆ U := by
  by_cases hne : K.Nonempty
  · have hUc : IsClosed Uᶜ := hU.isClosed_compl
    by_cases hUne : Uᶜ.Nonempty
    · obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn hne (Metric.continuous_infDist_pt Uᶜ).continuousOn
      have hpos : 0 < Metric.infDist x Uᶜ :=
        (hUc.notMem_iff_infDist_pos hUne).mp (Set.notMem_compl_iff.mpr (hKU hxK))
      refine ⟨Metric.infDist x Uᶜ / 2, half_pos hpos, fun y hy => ?_⟩
      obtain ⟨z, hzK, hdist⟩ := Metric.mem_thickening_iff.mp hy
      by_contra hyU
      have hle : Metric.infDist z Uᶜ ≤ dist z y := Metric.infDist_le_dist_of_mem hyU
      have hmx : Metric.infDist x Uᶜ ≤ Metric.infDist z Uᶜ := hmin hzK
      rw [dist_comm] at hdist; linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUne
      exact ⟨1, zero_lt_one, by rw [hUne]; exact Set.subset_univ _⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, by simp [hne]⟩

/-- **Core-Invariant Chord Slide (`s1pr_chord_slide_coreInv`)**:
Given an open room `V_room_ch` around `K_ch = Φ_ch_chart '' K_ch_dom`, builds compactly-supported
`Φ_ch` on `B_ch = Φ_ch_chart '' K_ch_box ⊆ V_room_ch` preserving `z 2, z 3` pointwise everywhere
and satisfying collar-core invariance:
`Φ_ch x ∈ C.disc.core '' {q | r_col ≤ ‖q.1‖} → x ∈ C.disc.core '' {q | r_col ≤ ‖q.1‖} ∨ x ∈ C.disc.core '' {q | ∃ s ∈ [0, s_ring], dist q.1 (chU s) < r_strip}`. -/
theorem s1pr_chord_slide_coreInv
    {K_obs : Set M} {bd : FramedDiskBoundary M K_obs} (C : SmoothCap4D bd)
    {v₀ : ClosedD2} {d : Euc 2} {t_max s_ring r_col r_self : ℝ}
    (hd : ‖d‖ = 1) (ht0 : 0 < t_max) (hs0 : 0 < s_ring)
    (hr_col : 0 < r_col ∧ r_col < 1) (hr_self : 0 ≤ r_self ∧ r_self ≤ r_col)
    (hch_le : ∀ s ∈ Set.Icc (0 : ℝ) s_ring, ‖v₀.1 + (s * t_max) • d‖ ≤ r_col)
    (hself : ∀ q : ClosedD2, ∀ s ∈ Set.Icc (0 : ℝ) s_ring,
      q.1 ≠ v₀.1 + (s * t_max) • d →
      C.disc.core q = C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, 0)) → ‖q.1‖ < r_self)
    {V_room_ch : Set M} (hV_open : IsOpen V_room_ch)
    (hK_in_V : ∀ s ∈ Set.Icc (0 : ℝ) s_ring,
      C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, 0)) ∈ V_room_ch)
    (hK_inj : Set.InjOn (fun s : ℝ => C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, 0)))
      (Set.Icc 0 s_ring))
    {r_strip : ℝ} (hrstrip0 : 0 < r_strip)
    {K_far : Set ClosedD2} (hKfar_cl : IsClosed K_far)
    (hKfar_self : ∀ q ∈ K_far, ∀ s ∈ Set.Icc (0 : ℝ) s_ring,
      q.1 ≠ v₀.1 + (s * t_max) • d →
      C.disc.core q ≠ C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, 0))) :
    let Ψ_ch : SmoothEucDiffeo 4 := swAlphaBody05_affineStrip4D v₀.1 d hd ht0
    let Φ_ch_chart : Euc4 → M := C.disc.extMap ∘ Ψ_ch.toEquiv
    ∃ (r_ch_box : ℝ) (Φ_ch : SmoothDiffeo4D M),
      0 < r_ch_box ∧
      let K_ch_box : Set Euc4 :=
        {z : Euc4 | z 0 ∈ Set.Icc (-2 * r_ch_box) (s_ring + 2 * r_ch_box) ∧
          z 1 ∈ Set.Icc (-r_ch_box) r_ch_box ∧ ‖euc4SndCLM z‖ ≤ r_ch_box}
      let B_ch : Set M := Φ_ch_chart '' K_ch_box
      IsCompact B_ch ∧
      B_ch ⊆ V_room_ch ∧
      (∀ x : M, x ∉ B_ch → Φ_ch x = x) ∧
      MapsTo Φ_ch B_ch B_ch ∧
      (∀ x : M, ∀ r_lo : ℝ, r_self ≤ r_lo →
        Φ_ch x ∈ C.disc.core '' {q : ClosedD2 | r_lo ≤ ‖q.1‖} →
        x ∈ C.disc.core '' {q : ClosedD2 | r_lo ≤ ‖q.1‖} ∨
        x ∈ C.disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) s_ring,
          dist q.1 (v₀.1 + (s * t_max) • d) < r_strip}) ∧
      (∀ x : M, Φ_ch x ∈ C.disc.core '' K_far →
        x ∈ C.disc.core '' K_far ∨
        x ∈ C.disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) s_ring,
          dist q.1 (v₀.1 + (s * t_max) • d) < r_strip}) ∧
      (∀ w : Euc 2, ‖w‖ ≤ r_ch_box / 2 →
        Φ_ch (C.disc.extMap (euc2ProdToEuc4 (v₀.1, w))) =
          C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s_ring * t_max) • d, w))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  intro Ψ_ch Φ_ch_chart
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  let K_dom : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) s_ring ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hKeq : K_dom = (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) '' Set.Icc 0 s_ring := by
    ext z; constructor
    · rintro ⟨h0, h1, h2, h3⟩; refine ⟨z 0, h0, ?_⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have hseg_c : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; all_goals exact continuous_const)
  have hK_cpt : IsCompact K_dom := by rw [hKeq]; exact isCompact_Icc.image hseg_c
  have hΦ_cont : Continuous Φ_ch_chart := C.disc.contMDiff_extMap.continuous.comp Ψ_ch.contDiff_toFun.continuous
  let U_pre : Set Euc4 := (Ψ_ch.toEquiv ⁻¹' U_bij) ∩ (Φ_ch_chart ⁻¹' V_room_ch)
  have hU_open : IsOpen U_pre :=
    (hUbij_open.preimage Ψ_ch.contDiff_toFun.continuous).inter (hV_open.preimage hΦ_cont)
  have hK_sub_U : K_dom ⊆ U_pre := fun z hz => by
    rw [hKeq] at hz; rcases hz with ⟨s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · change Ψ_ch.toEquiv _ ∈ U_bij
      rw [swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0 s]
      exact hUbij_sub ⟨(⟨v₀.1 + (s * t_max) • d, mem_closedBall_zero_iff.mpr ((hch_le s hs).trans hr_col.2.le)⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    · change C.disc.extMap (Ψ_ch.toEquiv _) ∈ V_room_ch
      rw [swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0 s]; exact hK_in_V s hs
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_ch_chart U_pre :=
    (C.disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
      Ψ_ch.contDiff_toFun.contMDiff.contMDiffOn (fun _ _ => Set.mem_univ _)
  have hΦ_bij : ∀ z ∈ U_pre, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch_chart z) ∘ Φ_ch_chart) z) := fun z hz => by
    let c := chartAt Euc4 (Φ_ch_chart z)
    have hD1 : DifferentiableAt ℝ (c ∘ C.disc.extMap) (Ψ_ch.toEquiv z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ_ch.toEquiv z)
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ Ψ_ch.toEquiv z := (Ψ_ch.contDiff_toFun.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((c ∘ C.disc.extMap) ∘ Ψ_ch.toEquiv) z)
    rw [fderiv_comp z hD1 hD2]
    exact (hUbij (Ψ_ch.toEquiv z) hz.1).comp (Ψ_ch.bijective_fderiv z)
  have hΦ_injK : Set.InjOn Φ_ch_chart K_dom := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [hKeq] at hz₁ hz₂; rcases hz₁ with ⟨s₁, hs₁, rfl⟩; rcases hz₂ with ⟨s₂, hs₂, rfl⟩
    have he1 : Φ_ch_chart (WithLp.toLp 2 ![s₁, 0, 0, 0]) = C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s₁ * t_max) • d, 0)) := by
      change C.disc.extMap (Ψ_ch.toEquiv _) = _; rw [swAlphaBody05_affineStrip4D_axis]
    have he2 : Φ_ch_chart (WithLp.toLp 2 ![s₂, 0, 0, 0]) = C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s₂ * t_max) • d, 0)) := by
      change C.disc.extMap (Ψ_ch.toEquiv _) = _; rw [swAlphaBody05_affineStrip4D_axis]
    rw [he1, he2] at hEq; rw [hK_inj hs₁ hs₂ hEq]
  obtain ⟨ε_ch, hε0, hε_sub, hε_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hU_open hK_cpt hK_sub_U hΦ_cd hΦ_bij hΦ_injK
  -- Compact obstacle `Z_out_ch` of collar points whose `Ψ_ch⁻¹` lift lies outside `thickening ε_ch K_dom`.
  let qEmb : ClosedD2 → Euc4 := fun q => handleToEuc4 (q, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hqEmb_c : Continuous qEmb :=
    euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  let Z_out_ch : Set M := C.disc.core ''
    {q : ClosedD2 | (r_self ≤ ‖q.1‖ ∨ q ∈ K_far) ∧ Ψ_ch.toEquiv.symm (qEmb q) ∉ Metric.thickening ε_ch K_dom}
  have hZout_cl : IsClosed Z_out_ch := by
    have hcl : IsClosed {q : ClosedD2 | (r_self ≤ ‖q.1‖ ∨ q ∈ K_far) ∧ Ψ_ch.toEquiv.symm (qEmb q) ∉ Metric.thickening ε_ch K_dom} :=
      ((isClosed_le continuous_const continuous_subtype_val.norm).union hKfar_cl).inter
        (Metric.isOpen_thickening.isClosed_compl.preimage (Ψ_ch.contDiff_invFun.continuous.comp hqEmb_c))
    exact (hcl.isCompact.image C.disc.core.continuous).isClosed
  have hK_disj_Zout : K_dom ⊆ Metric.thickening ε_ch K_dom ∩ (Φ_ch_chart ⁻¹' Z_out_chᶜ) := by
    intro z hz
    refine ⟨Metric.self_subset_thickening hε0 K_dom hz, ?_⟩
    rw [hKeq] at hz; rcases hz with ⟨s, hs, rfl⟩
    rintro ⟨q, ⟨hq_ge, hq_out⟩, hEq⟩
    let chPt : ClosedD2 := ⟨v₀.1 + (s * t_max) • d, mem_closedBall_zero_iff.mpr ((hch_le s hs).trans hr_col.2.le)⟩
    have hEq' : C.disc.core q = C.disc.core chPt := by
      have h1 : Φ_ch_chart (WithLp.toLp 2 ![s, 0, 0, 0]) = C.disc.core chPt := by
        change C.disc.extMap (Ψ_ch.toEquiv _) = _
        rw [swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0 s]
        exact C.disc.extMap_eq (chPt, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact hEq.trans h1
    have hq_eq : q = chPt := by
      by_contra hne
      have hne1 : q.1 ≠ v₀.1 + (s * t_max) • d := fun hv => hne (Subtype.ext hv)
      have hEq_ext : C.disc.core q = C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, 0)) :=
        hEq'.trans ((C.disc.extMap_eq (chPt, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
      rcases hq_ge with hge | hfar
      · exact not_lt_of_ge hge (hself q s hs hne1 hEq_ext)
      · exact hKfar_self q hfar s hs hne1 hEq_ext
    apply hq_out
    have hqe : qEmb q = Ψ_ch.toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) := by
      rw [hq_eq, swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0 s]; rfl
    rw [hqe, Equiv.symm_apply_apply]
    exact Metric.self_subset_thickening hε0 K_dom ⟨hs, rfl, rfl, rfl⟩
  obtain ⟨ε_2, hε20, hε2_sub⟩ := s1pr_exists_thickening_subset_open hK_cpt
    (Metric.isOpen_thickening.inter (hZout_cl.isOpen_compl.preimage hΦ_cont)) hK_disj_Zout
  let r_lim : ℝ := min (min (ε_2 / 8) (s_ring / 4))
    (min ((1 - r_col) / (8 * (2 * t_max + 2))) (r_strip / (4 * (2 * t_max + 2))))
  have hr0 : 0 < r_lim := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (div_pos (by linarith [hr_col.2]) (by linarith)) (div_pos hrstrip0 (by linarith)))
  have hbox_thick2 : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_lim - r_lim) (s_ring + r_lim + r_lim) ∧
      z 1 ∈ Set.Icc (-r_lim) r_lim ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_lim} ⊆ Metric.thickening ε_2 K_dom := by
    intro z hz
    let s_cl : ℝ := max 0 (min s_ring (z 0))
    have hscl : s_cl ∈ Set.Icc 0 s_ring := ⟨le_max_left _ _, max_le hs0.le (min_le_left _ _)⟩
    have hdz0 : |z 0 - s_cl| ≤ 2 * r_lim := by
      by_cases h0 : z 0 ≤ 0
      · have hs0e : s_cl = 0 := le_antisymm (max_le le_rfl ((min_le_right _ _).trans h0)) (le_max_left _ _)
        rw [hs0e]; exact abs_le.mpr ⟨by linarith [hz.1.1], by linarith⟩
      · by_cases h1 : z 0 ≤ s_ring
        · have hsz : s_cl = z 0 := le_antisymm (max_le (by linarith) (min_le_right _ _))
            (le_max_of_le_right (le_min h1 le_rfl))
          rw [hsz, sub_self, abs_zero]; linarith
        · have hsr : s_cl = s_ring := le_antisymm (max_le hs0.le (min_le_left _ _))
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
    have hle_eps : 4 * r_lim ≤ ε_2 / 2 := by
      have : r_lim ≤ ε_2 / 8 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    nlinarith [norm_nonneg (z - WithLp.toLp 2 ![s_cl, 0, 0, 0])]
  have hbox_thick : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_lim - r_lim) (s_ring + r_lim + r_lim) ∧
      z 1 ∈ Set.Icc (-r_lim) r_lim ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_lim} ⊆ Metric.thickening ε_ch K_dom :=
    hbox_thick2.trans (hε2_sub.trans Set.inter_subset_left)
  obtain ⟨Φ_ch, hΦout, hΦmaps, hΦkeep, hΦact⟩ :=
    s1pr_guidedTube_slide_keepW Metric.isOpen_thickening (hΦ_cd.mono hε_sub)
      (fun z hz => hΦ_bij z (hε_sub hz)) hε_inj hs0 hr0 hr0 hr0 (half_pos hr0) (half_lt_self hr0) hbox_thick
  let boxOpen : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (0 - r_lim - r_lim) (s_ring + r_lim + r_lim) ∧
      z 1 ∈ Set.Ioo (-r_lim) r_lim ∧ ‖(euc4ToEuc2Prod z).2‖ < r_lim}
  let K_box : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (-2 * r_lim) (s_ring + 2 * r_lim) ∧
      z 1 ∈ Set.Icc (-r_lim) r_lim ∧ ‖euc4SndCLM z‖ ≤ r_lim}
  have hKeq2 : K_box = {z : Euc4 | z 0 ∈ Set.Icc (0 - r_lim - r_lim) (s_ring + r_lim + r_lim) ∧
      z 1 ∈ Set.Icc (-r_lim) r_lim ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_lim} := by
    ext z; simp only [K_box, mem_ofPred_eq]; constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩
    · exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    · exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
  have hbo_sub : boxOpen ⊆ K_box := fun z hz => by
    rw [hKeq2]; exact ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩
  have hΨ_snd (z : Euc4) : euc4SndCLM (Ψ_ch.toEquiv z) = euc4SndCLM z := by ext i; fin_cases i <;> rfl
  have hInvSet (S : Set ClosedD2) (hS : ∀ q ∈ S, r_self ≤ ‖q.1‖ ∨ q ∈ K_far) (x : M)
      (hmem : Φ_ch x ∈ C.disc.core '' S) :
      x ∈ C.disc.core '' S ∨
      x ∈ C.disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) s_ring,
        dist q.1 (v₀.1 + (s * t_max) • d) < r_strip} := by
    by_cases hbo : x ∈ Φ_ch_chart '' boxOpen
    · right
      rcases hbo with ⟨z, hz, rfl⟩
      obtain ⟨z', hz', hEq, _, h2, h3⟩ := hΦkeep z hz
      rcases hmem with ⟨q, hqS, hq_eq⟩
      have hq_notZ : C.disc.core q ∉ Z_out_ch := by
        rw [hq_eq, hEq]; exact (hε2_sub (hbox_thick2 (hKeq2 ▸ hbo_sub hz'))).2
      have hzq_in : Ψ_ch.toEquiv.symm (qEmb q) ∈ Metric.thickening ε_ch K_dom := by
        by_contra hout; exact hq_notZ ⟨q, ⟨hS q hqS, hout⟩, rfl⟩
      have hzq_eq : Φ_ch_chart (Ψ_ch.toEquiv.symm (qEmb q)) = Φ_ch_chart z' := by
        dsimp only [Φ_ch_chart, Function.comp_def]; rw [Equiv.apply_symm_apply]
        exact (C.disc.extMap_eq (q, ⟨0, mem_closedBall_self zero_le_one⟩)).trans (hq_eq.trans hEq)
      have hz'_eq : Ψ_ch.toEquiv.symm (qEmb q) = z' :=
        hε_inj hzq_in (hbox_thick (hKeq2 ▸ hbo_sub hz')) hzq_eq
      have hz'_snd : euc4SndCLM z' = 0 := by
        rw [← hz'_eq, ← hΨ_snd, Equiv.apply_symm_apply]; ext i; fin_cases i <;> rfl
      have hz_snd : euc4SndCLM z = 0 := by
        ext i; fin_cases i
        · exact h2.symm.trans (congrArg (fun v : Euc 2 => v 0) hz'_snd)
        · exact h3.symm.trans (congrArg (fun v : Euc 2 => v 1) hz'_snd)
      have hzK : z ∈ K_box := hbo_sub hz
      let s_cl : ℝ := max 0 (min s_ring (z 0))
      have hscl : s_cl ∈ Set.Icc 0 s_ring := ⟨le_max_left _ _, max_le hs0.le (min_le_left _ _)⟩
      have hdz0 : |z 0 - s_cl| ≤ 2 * r_lim := by
        by_cases h0 : z 0 ≤ 0
        · have hs0e : s_cl = 0 := le_antisymm (max_le le_rfl ((min_le_right _ _).trans h0)) (le_max_left _ _)
          rw [hs0e]; exact abs_le.mpr ⟨by linarith [hzK.1.1], by linarith⟩
        · by_cases h1 : z 0 ≤ s_ring
          · have hsz : s_cl = z 0 := le_antisymm (max_le (by linarith) (min_le_right _ _))
              (le_max_of_le_right (le_min h1 le_rfl))
            rw [hsz, sub_self, abs_zero]; linarith
          · have hsr : s_cl = s_ring := le_antisymm (max_le hs0.le (min_le_left _ _))
              (le_max_of_le_right (le_min le_rfl (le_of_not_ge h1)))
            rw [hsr]; exact abs_le.mpr ⟨by linarith, by linarith [hzK.1.2]⟩
      have hortho : ‖swAlphaBody05Ortho d‖ = 1 := by
        have hsq : ‖swAlphaBody05Ortho d‖ ^ 2 = ‖d‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [swAlphaBody05Ortho, Real.norm_eq_abs, sq_abs]; ring
        rw [hd] at hsq; nlinarith [norm_nonneg (swAlphaBody05Ortho d)]
      have hu_diff : dist (euc4ToEuc2Prod (Ψ_ch.toEquiv z)).1 (v₀.1 + (s_cl * t_max) • d) ≤ (2 * t_max + 1) * r_lim := by
        have hΨ_fst : (euc4ToEuc2Prod (Ψ_ch.toEquiv z)).1 = v₀.1 + (z 0 * t_max) • d + z 1 • swAlphaBody05Ortho d := by
          have htoF : Ψ_ch.toEquiv z = euc2ProdToEuc4 (v₀.1 + (z 0 * t_max) • d + z 1 • swAlphaBody05Ortho d,
              WithLp.toLp 2 ![z 2, z 3]) := rfl
          rw [htoF, euc4ToEuc2Prod_euc2ProdToEuc4]
        have heq : (euc4ToEuc2Prod (Ψ_ch.toEquiv z)).1 - (v₀.1 + (s_cl * t_max) • d) =
            ((z 0 - s_cl) * t_max) • d + z 1 • swAlphaBody05Ortho d := by
          rw [hΨ_fst]; ext k; simp [sub_mul]; ring
        rw [dist_eq_norm, heq]
        calc ‖((z 0 - s_cl) * t_max) • d + z 1 • swAlphaBody05Ortho d‖
            ≤ ‖((z 0 - s_cl) * t_max) • d‖ + ‖z 1 • swAlphaBody05Ortho d‖ := norm_add_le _ _
          _ = |z 0 - s_cl| * t_max + |z 1| := by
              rw [norm_smul, norm_smul, hd, hortho, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_mul, abs_of_pos ht0]
          _ ≤ (2 * t_max + 1) * r_lim := by nlinarith [abs_le.mpr hzK.2.1]
      have hpos2 : 0 < 2 * t_max + 2 := by linarith
      have h1 : (2 * t_max + 2) * r_lim ≤ (1 - r_col) / 8 := by
        have hle : r_lim ≤ (1 - r_col) / (8 * (2 * t_max + 2)) := (min_le_right _ _).trans (min_le_left _ _)
        have hm := mul_le_mul_of_nonneg_left hle hpos2.le
        have hs : (2 * t_max + 2) * ((1 - r_col) / (8 * (2 * t_max + 2))) = (1 - r_col) / 8 := by field_simp [hpos2.ne']
        linarith
      have h2 : (2 * t_max + 2) * r_lim ≤ r_strip / 4 := by
        have hle : r_lim ≤ r_strip / (4 * (2 * t_max + 2)) := (min_le_right _ _).trans (min_le_right _ _)
        have hm := mul_le_mul_of_nonneg_left hle hpos2.le
        have hs : (2 * t_max + 2) * (r_strip / (4 * (2 * t_max + 2))) = r_strip / 4 := by field_simp [hpos2.ne']
        linarith
      have hnorm_le1 : ‖(euc4ToEuc2Prod (Ψ_ch.toEquiv z)).1‖ ≤ 1 := by
        have hadd := norm_add_le ((euc4ToEuc2Prod (Ψ_ch.toEquiv z)).1 - (v₀.1 + (s_cl * t_max) • d)) (v₀.1 + (s_cl * t_max) • d)
        rw [sub_add_cancel] at hadd
        rw [dist_eq_norm] at hu_diff
        linarith [hch_le s_cl hscl, hr_col.2, hu_diff, h1, hr0]
      let q_z : ClosedD2 := ⟨(euc4ToEuc2Prod (Ψ_ch.toEquiv z)).1, mem_closedBall_zero_iff.mpr hnorm_le1⟩
      refine ⟨q_z, ⟨s_cl, hscl, by linarith [hu_diff, h2, hr0]⟩, ?_⟩
      have hqz_e : Ψ_ch.toEquiv z = handleToEuc4 (q_z, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        have hsnd0 : euc4SndCLM (Ψ_ch.toEquiv z) = 0 := (hΨ_snd z).trans hz_snd
        ext k; fin_cases k
        · rfl
        · rfl
        · exact (congrArg (fun v : Euc 2 => v 0) hsnd0)
        · exact (congrArg (fun v : Euc 2 => v 1) hsnd0)
      change C.disc.core q_z = C.disc.extMap (Ψ_ch.toEquiv z)
      rw [hqz_e, C.disc.extMap_eq]; rfl
    · left; rwa [hΦout x hbo] at hmem
  refine ⟨r_lim, Φ_ch, hr0, (s1pr_isCompact_box _ _ _ _).image hΦ_cont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (hε_sub (hbox_thick (hKeq2 ▸ hz))).2
  · intro x hx; exact hΦout x fun hm => hx (Set.image_mono hbo_sub hm)
  · intro x hx
    by_cases hbo : x ∈ Φ_ch_chart '' boxOpen
    · exact Set.image_mono hbo_sub (hΦmaps hbo)
    · rw [hΦout x hbo]; exact hx
  · exact fun x r_lo hrlo hmem => hInvSet _ (fun q hq => Or.inl (hrlo.trans hq)) x hmem
  · exact fun x hmem => hInvSet K_far (fun _ hq => Or.inr hq) x hmem
  · intro w hw
    have hact := hΦact 0 0 w (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) hw
    rw [add_zero, add_zero] at hact
    have hev (s : ℝ) : Φ_ch_chart (WithLp.toLp 2 ![s, 0, w 0, w 1]) =
        C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, w)) := by
      change C.disc.extMap (euc2ProdToEuc4 (v₀.1 + (s * t_max) • d + (0 : ℝ) • swAlphaBody05Ortho d,
        WithLp.toLp 2 ![w 0, w 1])) = _
      congr 1; congr 1; apply Prod.ext
      · simp
      · ext i; fin_cases i <;> rfl
    rw [hev 0, hev s_ring] at hact; simpa using hact

end PreRouteB1A

#print axioms s1pr_exists_thickening_subset_open
#print axioms s1pr_chord_slide_coreInv

end Poincare4DModern.Core
