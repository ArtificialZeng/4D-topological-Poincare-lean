import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A1_LocalHomeoDegree4D

/-!
# CaseASep Module 08A2: Zero-Smoothness Local Crossing Homotopy
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A2_CrossingHomotopy4D`)

Proves `caseASep08A_crossing_localDegree_pm_one`: via the 1-line homotopy
`H_t(du, dv) = h(du, -t • dv) - h(0, (1 - t) • dv)`, any continuous injection `h` on `ball 0 δ`
representing `f_S(c₀ + w) = h(w.1, 0) - h(0, w.2)` forces `localSphereDegree = ±1` at `c₀`
with ZERO smoothness assumptions on `h`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

section CrossingHomotopy

/-- Zero-smoothness local crossing homotopy: any continuous injection `h` on `Metric.ball 0 δ`
representing `f_S(c₀ + w) = h(w.1, 0) - h(0, w.2)` forces `localSphereDegree = ±1` at `c₀`. -/
theorem caseASep08A_crossing_localDegree_pm_one
    (f_S : C(stdSphere 4, stdSphere 4))
    (c₀ : Euc4) {δ : ℝ} (hδ : 0 < δ)
    (h : Euc4 → Euc4)
    (hh_cont : ContinuousOn h (Metric.ball (0 : Euc4) δ))
    (hh_inj : Set.InjOn h (Metric.ball (0 : Euc4) δ))
    (hf_loc : ∀ w ∈ Metric.ball (0 : Euc4) δ,
      f_S (stereoInv 4 (c₀ + w)) =
        stereoInv 4 (h (euc2ProdToEuc4 (euc4FstCLM w, 0)) - h (euc2ProdToEuc4 (0, euc4SndCLM w))))
    (U : Set (stdSphere 4)) (hU : IsOpen U) (hcU : stereoInv 4 c₀ ∈ U)
    (hpre : ∀ y ∈ U, f_S y = northPole 4 → y = stereoInv 4 c₀) :
    localSphereDegree 4 (by decide) f_S U hU (stereoInv 4 c₀) hcU (northPole 4) hpre = 1 ∨
      localSphereDegree 4 (by decide) f_S U hU (stereoInv 4 c₀) hcU (northPole 4) hpre = -1 := by
  have hNS_open : IsOpen {z : stdSphere 4 | z ≠ southPole 4} := isClosed_singleton.isOpen_compl
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp
    ((hU.preimage (continuous_stereoInv 4)).inter isOpen_ball) c₀
    ⟨hcU, Metric.mem_ball_self hδ⟩
  have hδ'_le : δ' ≤ δ := by
    by_contra hgt; push Not at hgt
    have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; norm_num
    have hmem : c₀ + (δ • (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4)) ∈ Metric.ball c₀ δ' := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
        hn, mul_one]; exact hgt
    have hbd := (hδ'_sub hmem).2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
      hn, mul_one] at hbd
    exact lt_irrefl _ hbd
  let r_cut : ℝ := δ' / 2
  have hrcut_eq : r_cut = δ' / 2 := rfl
  have hrcut_pos : 0 < r_cut := half_pos hδ'_pos
  let V_E : Set Euc4 := Metric.ball c₀ δ'
  let V_E' : Set Euc4 := Metric.ball c₀ r_cut
  let V' : Set (stdSphere 4) := stereoInv 4 '' V_E'
  have hV'U : V' ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hδ'_sub (Metric.ball_subset_ball (by linarith [hrcut_eq] : r_cut ≤ δ') hy)).1
  have hV'_open : IsOpen V' := caseASep08A_stereoInv_isOpen_image V_E' isOpen_ball
  have hcV' : stereoInv 4 c₀ ∈ V' := ⟨c₀, Metric.mem_ball_self hrcut_pos, rfl⟩
  rw [localSphereDegree_of_subset 4 (by decide) f_S hU hV'_open hV'U (stereoInv 4 c₀) hcV' (northPole 4) hpre]
  let g_E : Euc4 → Euc4 := fun y => h (caseASep08A_Lneg (y - c₀)) - h 0
  have hLneg_norm (w : Euc4) : ‖caseASep08A_Lneg w‖ = ‖w‖ := by
    have hsq : ‖caseASep08A_Lneg w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [caseASep08A_Lneg, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (caseASep08A_Lneg w), norm_nonneg w]
  have hVE_mem (y : Euc4) (hy : y ∈ V_E) : caseASep08A_Lneg (y - c₀) ∈ Metric.ball (0 : Euc4) δ := by
    rw [mem_ball_zero_iff, hLneg_norm]; exact (Metric.mem_ball.mp hy).trans_le hδ'_le
  have hgE_cont : ContinuousOn g_E V_E :=
    (hh_cont.comp (caseASep08A_Lneg.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).continuousOn hVE_mem).sub continuousOn_const
  have hgE_inj : Set.InjOn g_E V_E := fun y₁ hy₁ y₂ hy₂ hEq =>
    sub_left_inj.mp (caseASep08A_Lneg.injective (hh_inj (hVE_mem y₁ hy₁) (hVE_mem y₂ hy₂)
      (sub_left_inj.mp hEq)))
  have hgE_zero : g_E c₀ = 0 := by simp [g_E]
  let clamp : Euc4 → Euc4 := fun y => c₀ + (min 1 (r_cut / max r_cut ‖y - c₀‖)) • (y - c₀)
  have hclamp_cont : Continuous clamp :=
    continuous_const.add ((continuous_const.min (continuous_const.div
      (continuous_const.max (continuous_id.sub continuous_const).norm)
      fun y => ne_of_gt (lt_of_lt_of_le hrcut_pos (le_max_left _ _)))).smul
      (continuous_id.sub continuous_const))
  have hclamp_mem (y : Euc4) : clamp y ∈ V_E := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hpos : 0 < max r_cut ‖y - c₀‖ := lt_of_lt_of_le hrcut_pos (le_max_left _ _)
    rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hrcut_pos.le hpos.le))]
    have h1 : min 1 (r_cut / max r_cut ‖y - c₀‖) * ‖y - c₀‖ ≤
        (r_cut / max r_cut ‖y - c₀‖) * ‖y - c₀‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    have h2 : (r_cut / max r_cut ‖y - c₀‖) * ‖y - c₀‖ ≤ r_cut := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hrcut_pos.le
    linarith [hrcut_eq]
  have hclamp_eq (y : Euc4) (hy : y ∈ V_E') : clamp y = y := by
    have hmax : max r_cut ‖y - c₀‖ = r_cut := max_eq_left (Metric.mem_ball.mp hy).le
    dsimp only [clamp]; rw [hmax, div_self hrcut_pos.ne', min_self, one_smul, add_sub_cancel]
  let e_ref : Euc4 := WithLp.toLp 2 ![r_cut, 0, 0, 0]
  have he_ref_norm : ‖e_ref‖ = r_cut := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp only [e_ref, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hrcut_pos.le]
  let blend : Euc4 → Euc4 := fun y =>
    let s := max (0 : ℝ) (min 1 (2 - ‖y - c₀‖ / r_cut))
    s • clamp y + (1 - s) • (c₀ + e_ref)
  have hblend_cont : Continuous blend := by
    have hs : Continuous (fun y : Euc4 => max (0 : ℝ) (min 1 (2 - ‖y - c₀‖ / r_cut))) :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub (((continuous_id.sub continuous_const).norm).div_const r_cut)))
    exact (hs.smul hclamp_cont).add ((continuous_const.sub hs).smul continuous_const)
  have hblend_mem (y : Euc4) : blend y ∈ V_E := by
    have hs0 : 0 ≤ max (0 : ℝ) (min 1 (2 - ‖y - c₀‖ / r_cut)) := le_max_left _ _
    have hs1 : max (0 : ℝ) (min 1 (2 - ‖y - c₀‖ / r_cut)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hcb : c₀ + e_ref ∈ V_E := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he_ref_norm]; linarith [hrcut_eq]
    exact (convex_ball c₀ δ') (hclamp_mem y) hcb hs0 (by linarith) (by ring)
  have hblend_on_V' (y : Euc4) (hy : y ∈ V_E') : blend y = y := by
    have hdiv : ‖y - c₀‖ / r_cut < 1 := (div_lt_one hrcut_pos).mpr (Metric.mem_ball.mp hy)
    have hs1 : max (0 : ℝ) (min 1 (2 - ‖y - c₀‖ / r_cut)) = 1 := by
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    dsimp only [blend]; rw [hs1, sub_self, zero_smul, add_zero, one_smul, hclamp_eq y hy]
  have hblend_far (y : Euc4) (hy : 2 * r_cut ≤ ‖y - c₀‖) : blend y = c₀ + e_ref := by
    have hdiv : 2 ≤ ‖y - c₀‖ / r_cut := (le_div_iff₀ hrcut_pos).mpr hy
    have hs0 : max (0 : ℝ) (min 1 (2 - ‖y - c₀‖ / r_cut)) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    dsimp only [blend]; rw [hs0, sub_zero, zero_smul, zero_add, one_smul]
  let g_S : C(stdSphere 4, stdSphere 4) :=
    ⟨fun z => if hz : z ≠ southPole 4 then stereoInv 4 (g_E (blend (stereoFwd 4 ⟨z, hz⟩)))
        else stereoInv 4 (g_E (c₀ + e_ref)), by
      rw [continuous_iff_continuousAt]; intro z₀
      by_cases hz : z₀ ≠ southPole 4
      · have hev : (fun z : stdSphere 4 =>
            if h : z ≠ southPole 4 then stereoInv 4 (g_E (blend (stereoFwd 4 ⟨z, h⟩)))
            else stereoInv 4 (g_E (c₀ + e_ref))) =ᶠ[𝓝 z₀]
            fun z : stdSphere 4 =>
              stereoInv 4 (g_E (blend ((1 + z.1 (Fin.last 4))⁻¹ • initEuc 4 z.1))) := by
          filter_upwards [hNS_open.mem_nhds hz] with z hzs; exact dite_eq_left hzs
        rw [continuousAt_congr hev]
        have hlast : ContinuousAt (fun z : stdSphere 4 => 1 + z.1 (Fin.last 4)) z₀ :=
          (continuous_const.add
            ((PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) (Fin.last 4)).comp continuous_subtype_val)).continuousAt
        have hx : ContinuousAt (fun z : stdSphere 4 => (1 + z.1 (Fin.last 4))⁻¹ • initEuc 4 z.1) z₀ :=
          (hlast.inv₀ (ne_of_gt (one_add_last_pos_of_ne_southPole hz))).smul
            ((continuous_initEuc 4).comp continuous_subtype_val).continuousAt
        have hblend_x : ContinuousAt (fun z : stdSphere 4 =>
            blend ((1 + z.1 (Fin.last 4))⁻¹ • initEuc 4 z.1)) z₀ :=
          ContinuousAt.comp (g := blend) hblend_cont.continuousAt hx
        exact (continuous_stereoInv 4).continuousAt.comp
          (ContinuousAt.comp (g := g_E) (hgE_cont.continuousAt (isOpen_ball.mem_nhds (hblend_mem _))) hblend_x)
      · push Not at hz; subst hz
        let R : ℝ := ‖c₀‖ + 2 * r_cut + 1
        have hR_pos : 0 < R := by positivity
        let W : Set (stdSphere 4) := {z : stdSphere 4 | z.1 (Fin.last 4) < (1 - R ^ 2) / (1 + R ^ 2)}
        have hW_open : IsOpen W :=
          isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) (Fin.last 4)).comp continuous_subtype_val)
            continuous_const
        have hSW : southPole 4 ∈ W := by
          simp [W, southPole]
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + R ^ 2)]; nlinarith
        have hev : (fun z : stdSphere 4 =>
            if h : z ≠ southPole 4 then stereoInv 4 (g_E (blend (stereoFwd 4 ⟨z, h⟩)))
            else stereoInv 4 (g_E (c₀ + e_ref))) =ᶠ[𝓝 (southPole 4)]
            fun _ => stereoInv 4 (g_E (c₀ + e_ref)) := by
          filter_upwards [hW_open.mem_nhds hSW] with z hzW
          by_cases hzs : z ≠ southPole 4
          · have hzW' : z.1 (Fin.last 4) < (1 - R ^ 2) / (1 + R ^ 2) := hzW
            have ht_pos : 0 < 1 + z.1 (Fin.last 4) := one_add_last_pos_of_ne_southPole hzs
            have hnorm : ‖z.1‖ = 1 := by
              simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using z.2
            have hinit_sq : ‖initEuc 4 z.1‖ ^ 2 = 1 - (z.1 (Fin.last 4)) ^ 2 := by
              have := norm_sq_eq_init_add_last 4 z.1; rw [hnorm, one_pow] at this; linarith
            have hfwd_sq : ‖stereoFwd 4 ⟨z, hzs⟩‖ ^ 2 = (1 - z.1 (Fin.last 4)) / (1 + z.1 (Fin.last 4)) := by
              change ‖(1 + z.1 (Fin.last 4))⁻¹ • initEuc 4 z.1‖ ^ 2 = _
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow, hinit_sq]
              field_simp [ht_pos.ne']; ring
            have hR2 : R ^ 2 < ‖stereoFwd 4 ⟨z, hzs⟩‖ ^ 2 := by
              rw [hfwd_sq, lt_div_iff₀ ht_pos]
              have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + R ^ 2)).mp hzW'
              nlinarith
            have hRle : R ≤ ‖stereoFwd 4 ⟨z, hzs⟩‖ := by
              nlinarith [norm_nonneg (stereoFwd 4 ⟨z, hzs⟩)]
            have hfar : 2 * r_cut ≤ ‖stereoFwd 4 ⟨z, hzs⟩ - c₀‖ := by
              have := norm_sub_norm_le (stereoFwd 4 ⟨z, hzs⟩) c₀
              dsimp only [R] at hRle; linarith
            rw [dite_eq_left hzs, hblend_far _ hfar]
          · simp [hzs]
        rw [continuousAt_congr hev]; exact continuousAt_const⟩
  have hgS_on_V' (y : Euc4) (hy : y ∈ V_E') : g_S (stereoInv 4 y) = stereoInv 4 (g_E y) := by
    change (if h : stereoInv 4 y ≠ southPole 4 then _ else _) = _
    rw [dite_eq_left (stereoInv_ne_southPole 4 y), stereoFwd_stereoInv, hblend_on_V' y hy]
  have hSubV' (z : (Set.univ \ V'ᶜ : Set (stdSphere 4))) : z.1 ≠ southPole 4 := by
    have hz : z.1 ∈ V' := by simpa using z.2.2
    rcases hz with ⟨w, _, hEq⟩; rw [← hEq]; exact stereoInv_ne_southPole 4 w
  have hFwdV' (z : (Set.univ \ V'ᶜ : Set (stdSphere 4))) : stereoFwd 4 ⟨z.1, hSubV' z⟩ ∈ V_E' := by
    have hz : z.1 ∈ V' := by simpa using z.2.2
    rcases hz with ⟨w, hw, hEq⟩
    have h1 : (⟨z.1, hSubV' z⟩ : {q : stdSphere 4 // q ≠ southPole 4}) =
        ⟨stereoInv 4 w, stereoInv_ne_southPole 4 w⟩ := Subtype.ext hEq.symm
    rw [h1, stereoFwd_stereoInv]; exact hw
  have hArg1 (t : unitInterval) (w : Euc4) (hw : ‖w‖ < δ) :
      euc2ProdToEuc4 (euc4FstCLM w, -(t : ℝ) • euc4SndCLM w) ∈ Metric.ball (0 : Euc4) δ := by
    rw [mem_ball_zero_iff]
    have hsq1 : ‖euc2ProdToEuc4 (euc4FstCLM w, -(t : ℝ) • euc4SndCLM w)‖ ^ 2 =
        ‖euc4FstCLM w‖ ^ 2 + (t : ℝ) ^ 2 * ‖euc4SndCLM w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hsqw : ‖w‖ ^ 2 = ‖euc4FstCLM w‖ ^ 2 + ‖euc4SndCLM w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    have ht2 : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (euc4FstCLM w, -(t : ℝ) • euc4SndCLM w)),
      norm_nonneg w, sq_nonneg ‖euc4SndCLM w‖]
  have hArg2 (t : unitInterval) (w : Euc4) (hw : ‖w‖ < δ) :
      euc2ProdToEuc4 (0, (1 - (t : ℝ)) • euc4SndCLM w) ∈ Metric.ball (0 : Euc4) δ := by
    rw [mem_ball_zero_iff]
    have hsq2 : ‖euc2ProdToEuc4 (0, (1 - (t : ℝ)) • euc4SndCLM w)‖ ^ 2 =
        (1 - (t : ℝ)) ^ 2 * ‖euc4SndCLM w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hsqw : ‖w‖ ^ 2 = ‖euc4FstCLM w‖ ^ 2 + ‖euc4SndCLM w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    have ht2 : (1 - (t : ℝ)) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (0, (1 - (t : ℝ)) • euc4SndCLM w)),
      norm_nonneg w, sq_nonneg ‖euc4FstCLM w‖, sq_nonneg ‖euc4SndCLM w‖]
  let wOf : (Set.univ \ V'ᶜ : Set (stdSphere 4)) → Euc4 := fun z => stereoFwd 4 ⟨z.1, hSubV' z⟩ - c₀
  have hwOf_cont : Continuous wOf :=
    ((continuous_stereoFwd 4).comp (continuous_subtype_val.subtype_mk hSubV')).sub continuous_const
  have hwOf_lt (z : (Set.univ \ V'ᶜ : Set (stdSphere 4))) : ‖wOf z‖ < δ := by
    have h1 : ‖wOf z‖ < r_cut := Metric.mem_ball.mp (hFwdV' z); linarith [hrcut_eq]
  let H_loc : C(unitInterval × (Set.univ \ V'ᶜ : Set (stdSphere 4)), stdSphere 4) :=
    ⟨fun p => stereoInv 4
        (h (euc2ProdToEuc4 (euc4FstCLM (wOf p.2), -(p.1 : ℝ) • euc4SndCLM (wOf p.2))) -
         h (euc2ProdToEuc4 (0, (1 - (p.1 : ℝ)) • euc4SndCLM (wOf p.2)))), by
      have ha1 : Continuous (fun p : unitInterval × (Set.univ \ V'ᶜ : Set (stdSphere 4)) =>
          euc2ProdToEuc4 (euc4FstCLM (wOf p.2), -(p.1 : ℝ) • euc4SndCLM (wOf p.2))) :=
        continuous_euc2ProdToEuc4.comp
          ((euc4FstCLM.continuous.comp (hwOf_cont.comp continuous_snd)).prodMk
            (((continuous_subtype_val.comp continuous_fst).neg).smul
              (euc4SndCLM.continuous.comp (hwOf_cont.comp continuous_snd))))
      have ha2 : Continuous (fun p : unitInterval × (Set.univ \ V'ᶜ : Set (stdSphere 4)) =>
          euc2ProdToEuc4 (0, (1 - (p.1 : ℝ)) • euc4SndCLM (wOf p.2))) :=
        continuous_euc2ProdToEuc4.comp
          (continuous_const.prodMk
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (euc4SndCLM.continuous.comp (hwOf_cont.comp continuous_snd))))
      exact (continuous_stereoInv 4).comp
        ((hh_cont.comp_continuous ha1 fun p => hArg1 p.1 (wOf p.2) (hwOf_lt p.2)).sub
          (hh_cont.comp_continuous ha2 fun p => hArg2 p.1 (wOf p.2) (hwOf_lt p.2)))⟩
  have hStereo_inj : Function.Injective (stereoInv 4) := fun a b hab => by
    have h1 : (⟨stereoInv 4 a, stereoInv_ne_southPole 4 a⟩ : {z : stdSphere 4 // z ≠ southPole 4}) =
        ⟨stereoInv 4 b, stereoInv_ne_southPole 4 b⟩ := Subtype.ext hab
    simpa [stereoFwd_stereoInv] using congrArg (stereoFwd 4) h1
  obtain ⟨_, hg_pre, hg_deg⟩ := caseASep08A_stereo_localHomeo_of_open_injOn g_S g_E V_E'
    isOpen_ball c₀ (Metric.mem_ball_self hrcut_pos)
    (hgE_cont.mono (Metric.ball_subset_ball (by linarith [hrcut_eq])))
    (hgE_inj.mono (Metric.ball_subset_ball (by linarith [hrcut_eq]))) hgE_zero hgS_on_V'
  have hEqDeg : localSphereDegree 4 (by decide) f_S V' hV'_open (stereoInv 4 c₀) hcV' (northPole 4)
        (fun y hy => hpre y (hV'U hy)) =
      localSphereDegree 4 (by decide) g_S V' hV'_open (stereoInv 4 c₀) hcV' (northPole 4) hg_pre := by
    refine localSphereDegree_eq_of_localHomotopy 4 (by decide) V' hV'_open (stereoInv 4 c₀) hcV'
      (northPole 4) _ hg_pre H_loc ?_ ?_ ?_
    · intro z
      have hcw : c₀ + wOf z = stereoFwd 4 ⟨z.1, hSubV' z⟩ := add_sub_cancel c₀ _
      have hz_eq : stereoInv 4 (c₀ + wOf z) = z.1 := by rw [hcw, stereoInv_stereoFwd]
      have hloc := hf_loc (wOf z) (mem_ball_zero_iff.mpr (hwOf_lt z))
      rw [hz_eq] at hloc
      change stereoInv 4 _ = f_S z.1
      rw [hloc]; simp
    · intro z
      have h0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      have hL : euc2ProdToEuc4 (euc4FstCLM (wOf z), -(euc4SndCLM (wOf z))) = caseASep08A_Lneg (wOf z) := rfl
      change stereoInv 4
        (h (euc2ProdToEuc4 (euc4FstCLM (wOf z), -(1 : ℝ) • euc4SndCLM (wOf z))) -
         h (euc2ProdToEuc4 (0, (1 - (1 : ℝ)) • euc4SndCLM (wOf z)))) = g_S z.1
      rw [show g_S z.1 = g_S (stereoInv 4 (stereoFwd 4 ⟨z.1, hSubV' z⟩)) by rw [stereoInv_stereoFwd],
        hgS_on_V' _ (hFwdV' z)]
      simp only [neg_smul, one_smul, sub_self, zero_smul, hL, h0]; rfl
    · intro t z hz_ne hHit
      rw [← stereoInv_zero 4] at hHit
      have hEq0 : h (euc2ProdToEuc4 (euc4FstCLM (wOf z), -(t : ℝ) • euc4SndCLM (wOf z))) =
          h (euc2ProdToEuc4 (0, (1 - (t : ℝ)) • euc4SndCLM (wOf z))) :=
        sub_eq_zero.mp (hStereo_inj hHit)
      have hArgEq := hh_inj (hArg1 t (wOf z) (hwOf_lt z)) (hArg2 t (wOf z) (hwOf_lt z)) hEq0
      have hfst : euc4FstCLM (wOf z) = 0 := by
        have := congrArg euc4FstCLM hArgEq; simpa [euc4FstCLM] using this
      have hsnd : -(t : ℝ) • euc4SndCLM (wOf z) = (1 - (t : ℝ)) • euc4SndCLM (wOf z) := by
        have := congrArg euc4SndCLM hArgEq; simpa [euc4SndCLM] using this
      have hsnd0 : euc4SndCLM (wOf z) = 0 := by
        have h1 : (1 - (t : ℝ)) • euc4SndCLM (wOf z) - (-(t : ℝ)) • euc4SndCLM (wOf z) = 0 :=
          sub_eq_zero.mpr hsnd.symm
        rw [← sub_smul, show (1 - (t : ℝ)) - -(t : ℝ) = (1 : ℝ) by ring, one_smul] at h1
        exact h1
      have hw0 : wOf z = 0 := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (wOf z)]
        have hp : euc4ToEuc2Prod (wOf z) = (0, 0) := Prod.ext hfst hsnd0
        rw [hp]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      exact hz_ne (by rw [← stereoInv_stereoFwd 4 ⟨z.1, hSubV' z⟩, sub_eq_zero.mp hw0])
  rw [hEqDeg]; exact hg_deg

end CrossingHomotopy

#print axioms caseASep08A_crossing_localDegree_pm_one

end Poincare4DModern.Core
