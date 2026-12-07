import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_03A1_Stage6ShiftedBase4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01B_CoreAvoidStep4D

/-!
# Pillar 1B Direct V2 Step 3A — Shifted Outer-Contracted Tower Lift (`03A2`)
(`OAI_SwarmP1BDirect_Step3_Sub1DClose_03A2_ShiftedTowerLift4D`)

Provides the inductive tower lift and top `extCollar` lift for `P1BStep3ShiftedOuterLiftSpec`:
1. **`p1bStep3_extPolarCollarMap_strict_outer_bounds`**: certifies that on `1 - η / 2 < ‖u‖ ≤ 1`,
   `‖v‖ ≤ 1`, `q := p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z` satisfies `1 - η / 2 - 2 * ρ < ‖q.1‖ < 1`,
   `‖q.2‖ ≤ 2 * ρ`, and `v ≠ 0 → q.2 ≠ 0`.
2. **`p1bStep3_shiftedOuter_child_hZ_collar`**: propagates `hZ_in_U`, real-normal collar avoidance
   `hZ_collar`, AND strict-interior collar avoidance `hZ_strict_in_collar` from any admissible
   `.uncapped` attachment `Tower.attach r h` to every child `h o`.
3. **`p1bStep3_shiftedOuter_tower_step`**: uniform inductive step `d → d + 1` for
   `P1BStep3ShiftedOuterLiftSpec` with external caps `(E_caps, E_open)` and obstacle `Z_avoid`.
4. **`p1bStep3_shiftedOuter_extCollar_step`**: top `extCollar` step `d → d + 1` building `G_body`
   plus a clean rotated-shifted grope factory `G_sh` on `(G_body.shrinkOuterCollar hc0 hc).1`'s
   rotated shifted boundary avoiding `Z_avoid` (reused by both Step 0 and Step 3).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `extPolarCollarMap` Strict Outer Bounds & Child Collar Propagation -/

section ChildCollarPropagation

/-- On the outer collar `1 - η / 2 < ‖u‖ ≤ 1`, `‖v‖ ≤ 1`, `q := p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z`
satisfies `1 - η / 2 - 2 * ρ < ‖q.1‖ < 1`, `‖q.2‖ ≤ 2 * ρ`, and `v ≠ 0 → q.2 ≠ 0`! -/
lemma p1bStep3_extPolarCollarMap_strict_outer_bounds {η δ ρ Λ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8)
    (hρ0 : 0 < ρ) (hρ_δ : ρ < δ / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1)
    {z : Euc4} (hu_gt : 1 - η / 2 < ‖(euc4ToEuc2Prod z).1‖)
    (hu_le : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hv_le : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    let q := p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z
    1 - η / 2 - 2 * ρ < ‖q.1‖ ∧ ‖q.1‖ < 1 ∧ ‖q.2‖ ≤ 2 * ρ ∧
    ((euc4ToEuc2Prod z).2 ≠ 0 → q.2 ≠ 0) := by
  intro q
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hρ_rad : ρ < (1 - η / 2) / 2 := by linarith
  have hq_re : q.2.re = (ρ / 8) * v 0 := by
    by_cases hle : ‖u‖ ≤ 1 - δ / 2
    · rw [show q = p1bStep3_polarCollarMap η ρ sgn z from p1bStep3A_extPolarCollarMap_eq_polar hle]
      exact fplus_polarCollarMap_re_eq η ρ sgn z
    · have hge : 1 - δ ≤ ‖u‖ := by linarith
      rw [show q = _ from p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 hge]
  have hv_ne_imp : v ≠ 0 → q.2 ≠ 0 := by
    intro hvne hq0
    apply hvne
    ext i; fin_cases i
    · have h0 : q.2.re = 0 := by rw [hq0]; rfl
      rw [hq_re] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    · have h0 : q.2.im = 0 := by rw [hq0]; rfl
      exact (p1bStep3A_extPolarCollarMap_im_eq_zero_iff hη0 hδ0 hρ0 hΛ0 hΛ2 hsgn
        (by linarith) (by linarith)).mp h0
  by_cases hle : ‖u‖ ≤ 1 - δ / 2
  · have hq_eq : q = p1bStep3_polarCollarMap η ρ sgn z := p1bStep3A_extPolarCollarMap_eq_polar hle
    have hbd_out := p1bStep3_polarCollarMap_outerBand_dist hη0 (by linarith) hρ0 hsgn hρ_rad hu_gt hu_le hv_le
    have hz_eq : z = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    have hbd_h := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad hu_le hv_le
    rw [← hz_eq] at hbd_h
    rw [hq_eq]
    have habs := abs_le.mp hbd_out.1
    refine ⟨by linarith, lt_of_le_of_lt hbd_h.1 (by linarith), hbd_out.2, fun hvne => hq_eq ▸ hv_ne_imp hvne⟩
  · push Not at hle
    have hge : 1 - δ ≤ ‖u‖ := by linarith
    have hout := p1bStep3A_extPolarCollarMap_eq_outer (η := η) (δ := δ) (ρ := ρ) (Λ := Λ) (sgn := sgn)
      hη0 hδ0 hδ_η hδ8 hge
    set rn := p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1)
    have hamp_lo : 1 / 2 ≤ p1bStep3A_extAmp δ Λ ‖u‖ :=
      p1bStep3A_extRadNorm2D_amp_pos hΛ0 hΛ2 (by linarith)
    have ⟨hc0, hc1⟩ := p1bStep3A_extChi_mem_Icc δ ‖u‖
    have hamp_hi : p1bStep3A_extAmp δ Λ ‖u‖ ≤ 2 := by
      unfold p1bStep3A_extAmp
      have h1 : p1bStep3A_extChi δ ‖u‖ * Λ ≤ 1 / 2 := by nlinarith
      nlinarith
    have hcos_ge : 7 / 8 ≤ Real.cos (v 1 / 8) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := v 1 / 8)
      have hv2 : (v 1) ^ 2 ≤ 1 := by rw [← sq_abs (v 1)]; nlinarith [abs_nonneg (v 1)]
      nlinarith
    have hcos_le : Real.cos (v 1 / 8) ≤ 1 := Real.cos_le_one _
    have hsin_le : |Real.sin (v 1 / 8)| ≤ 1 / 4 := by
      calc |Real.sin (v 1 / 8)| ≤ |v 1 / 8| := Real.abs_sin_le_abs
        _ = |v 1| / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        _ ≤ 1 / 4 := by linarith
    have hconv_lo : ‖u‖ ≤ (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ := by nlinarith
    have hconv_hi : (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ ≤ 1 := by nlinarith
    have hrn1_hi : rn.1 < 1 := by
      dsimp only [rn, p1bStep3A_extRadNorm2D]
      have hpos : 0 < ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8) := by positivity
      linarith
    have hrn1_lo : 1 - η / 2 - 2 * ρ < rn.1 := by
      dsimp only [rn, p1bStep3A_extRadNorm2D]
      have hmul : ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8) ≤ 2 * ρ := by
        have h1 : p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8) ≤ 2 := by nlinarith
        nlinarith
      linarith
    have hu_pos : 0 < ‖u‖ := by linarith
    have hrn1_pos : 0 < rn.1 := by linarith
    have hq1_norm : ‖q.1‖ = rn.1 := by
      have h1 : q.1 = (rn.1 / ‖u‖) • euc2ToComplex_A9 u := congrArg Prod.fst hout
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hrn1_pos hu_pos), euc2ToComplex_A9.norm_map]
      field_simp [hu_pos.ne']
    have hq2_norm : ‖q.2‖ ≤ 2 * ρ := by
      have h2 : q.2 = ⟨(ρ / 8) * v 0, rn.2⟩ := congrArg Prod.snd hout
      rw [h2]
      have hre_abs : |(ρ / 8) * v 0| ≤ ρ / 8 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith
      have him_abs : |rn.2| ≤ ρ / 2 := by
        dsimp only [rn, p1bStep3A_extRadNorm2D]
        rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ * p1bStep3A_extAmp δ Λ ‖u‖)]
        have hprod : ρ * p1bStep3A_extAmp δ Λ ‖u‖ ≤ 2 * ρ := by nlinarith [hamp_hi, hρ0]
        calc ρ * p1bStep3A_extAmp δ Λ ‖u‖ * |Real.sin (v 1 / 8)|
            ≤ (2 * ρ) * (1 / 4) := mul_le_mul hprod hsin_le (abs_nonneg _) (by positivity)
          _ = ρ / 2 := by ring
      calc ‖(⟨(ρ / 8) * v 0, rn.2⟩ : ℂ)‖ ≤ |(ρ / 8) * v 0| + |rn.2| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 * ρ := by linarith
    exact ⟨hq1_norm ▸ hrn1_lo, hq1_norm ▸ hrn1_hi, hq2_norm, hv_ne_imp⟩

/-- **Universal Child Collar Invariant Propagation (`p1bStep3_shiftedOuter_child_hZ_collar`)**:
From `Z_avoid ∩ Φ '' U_box ⊆ Φ '' (Tower.attach r h).support` on any admissible `.uncapped`
attachment `Tower.attach r h`, propagates ALL THREE invariants to any child `h o` with
side-separated box `U_c ⊆ U_box`:
1. `Z_avoid ∩ Φ '' U_c ⊆ Φ '' (h o).support`,
2. Real-normal collar avoidance (`|‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z → w.2.im ≠ 0 → ∉ Z_avoid`),
3. Strict-interior collar avoidance (`1 - δ_z < ‖w.1‖ → ‖w.1‖ < 1 → ‖w.2‖ < δ_z → w.2 ≠ 0 → ∉ Z_avoid`). -/
theorem p1bStep3_shiftedOuter_child_hZ_collar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : TowerStage .uncapped) (h : r.Outlet → Tower)
    (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W) (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r h).support ⊆ W)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : (Tower.attach r h).interiorSupport ⊆ U_box)
    {Z_avoid : Set M}
    (hZ_in_U : Z_avoid ∩ Φ '' U_box ⊆ Φ '' (Tower.attach r h).support)
    (o : r.Outlet) {U_c : Set complexTwoSpace}
    (hUc_sub : U_c ⊆ U_box)
    (hUc_disj_r : Disjoint U_c r.support)
    (hUc_disj_sib : ∀ o' : r.Outlet, o' ≠ o → Disjoint U_c (h o').support) :
    (Z_avoid ∩ Φ '' U_c ⊆ Φ '' (h o).support) ∧
    (∃ δ_z > 0, ∀ w : complexTwoSpace,
      |‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z → w.2.im ≠ 0 →
      Φ ((h o).attachingBoundary.chart w) ∉ Z_avoid) ∧
    (∃ δ_z > 0, ∀ w : complexTwoSpace,
      1 - δ_z < ‖w.1‖ → ‖w.1‖ < 1 → ‖w.2‖ < δ_z → w.2 ≠ 0 →
      Φ ((h o).attachingBoundary.chart w) ∉ Z_avoid) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  -- Part 1: `Z_avoid ∩ Φ '' U_c ⊆ Φ '' (h o).support`.
  have hPart1 : Z_avoid ∩ Φ '' U_c ⊆ Φ '' (h o).support := by
    rintro y ⟨hyZ, ⟨x, hxUc, rfl⟩⟩
    obtain ⟨x', hx'T, hΦeq⟩ := hZ_in_U ⟨hyZ, ⟨x, hUc_sub hxUc, rfl⟩⟩
    have hx_eq : x' = x := hΦ_inj (hT_W hx'T) (hUbox_W (hUc_sub hxUc)) hΦeq
    subst hx_eq
    rcases hx'T with hr | hch
    · exact absurd hr (Set.disjoint_left.mp hUc_disj_r hxUc)
    · rcases mem_iUnion.mp hch with ⟨o', ho'⟩
      by_cases hEq : o' = o
      · subst hEq; exact ⟨_, ho', rfl⟩
      · exact absurd ho' (Set.disjoint_left.mp (hUc_disj_sib o' hEq) hxUc)
  -- Setup global surface tube `e_r` and split all children `(h o').support`.
  obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, hUsurf_o, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
    p1bStep3_oai_stage_openTube r.surface hWo hr_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose δ_z0 hδz0_pos _ hδz0_eq using fun o' : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o')
  choose K_ho hKho_cpt hKho_int hKho_split using fun o' : r.Outlet =>
    p1bStep3_towerSupport_split (hadm.sub o') (lt_min (hδz0_pos o') (by positivity : 0 < ρ_tube0 / 2))
  have hOutChart_eq : ∀ o' : r.Outlet,
      (r.outletCircle o').chart =
        r.surface.chart ∘ r.surface.sites.outletChart o'.1.1.1 o'.1.2 1 := fun o' => by
    rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o'.1 o'.2]
  let K_all : Set complexTwoSpace := ⋃ o' : r.Outlet, K_ho o'
  have hKall_cl : IsClosed K_all := (isCompact_iUnion hKho_cpt).isClosed
  have hKall_disj_r : Disjoint K_all r.surface.image := by
    refine disjoint_iUnion_left.mpr fun o' => ?_
    rw [Set.disjoint_left]; intro x hxK hxr
    have hcont : x ∈ (h o').attachingBoundary.support :=
      (hadm.contact o') ▸ ⟨subset_union_left hxr, (hKho_int o' hxK).1⟩
    exact (hKho_int o' hxK).2 hcont
  let O_open : Set complexTwoSpace := U_box ∩ K_allᶜ
  have hOopen_o : IsOpen O_open := hUbox_o.inter hKall_cl.isOpen_compl
  have hbdy_Oopen : (h o).attachingBoundary.support ⊆ O_open := by
    intro x hx
    rw [(hadm.entry o).framedCircle_image_eq] at hx
    have hint := r.surface.outgoingBoundary_subset_interior o.1 hx
    refine ⟨hUbox_sub (Tower.stageInterior_subset h (Or.inl hint)),
      Set.disjoint_right.mp hKall_disj_r hint.1⟩
  -- Open neighborhood of `attachingCircle` where `(h o).attachingBoundary.chart` agrees with `outletChart` and lands in `O_open`.
  obtain ⟨e_ho, heho_src, _, heho_eq⟩ := (h o).attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨V_g, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp (hadm.entry o)
  obtain ⟨V_g', hVg'_o, hVg'_sub, hVg'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
  let V_ok : Set complexTwoSpace := V_g' ∩ (e_ho.source ∩ (h o).attachingBoundary.chart ⁻¹' O_open)
  have hVok_o : IsOpen V_ok :=
    hVg'_o.inter ((heho_eq ▸ e_ho.continuousOn).isOpen_inter_preimage e_ho.open_source hOopen_o)
  have hVok_sub : attachingCircle ⊆ V_ok := fun w hw =>
    ⟨hVg'_sub hw, heho_src hw, hbdy_Oopen ⟨w, hw, rfl⟩⟩
  obtain ⟨ε_v, hεv_pos, hεv_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVok_o hVok_sub
  let δ_z : ℝ := min (min (ε_v / 2) (ρ_tube0 / 4)) (min (δ_pt / 2) (1 / 4))
  have hδz_pos : 0 < δ_z := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  -- Common core fact for any `w` with `|‖w.1‖ - 1| < δ_z`, `‖w.2‖ < δ_z`:
  have hw_core : ∀ w : complexTwoSpace, |‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z →
      let x := (h o).attachingBoundary.chart w
      let t_w := (o.1.2.outletCoordinates w).1
      let n_w := (o.1.2.outletCoordinates w).2
      x ∈ U_box ∧ x ∉ K_all ∧
      x = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t_w, n_w) ∧
      (r.surface.sites.torusInclusion o.1.1.1 t_w, n_w) ∈ e_r.source ∧
      n_w.im = w.2.im ∧
      n_w.re = o.1.2.signedDistance (1 - ‖w.1‖) ∧
      t_w ∈ puncturedTorus ∧
      ∀ (o' : r.Outlet) (z : ℂ), 1 - min (δ_z0 o') (ρ_tube0 / 2) < ‖z‖ → ‖z‖ ≤ 1 →
        x = (h o').attachingBoundary.chart (z, 0) →
        n_w.im = 0 ∧
        (o' = o → w.2 = 0) ∧
        (o' ≠ o → o'.1.1 = o.1.1 ∧ o'.1.2 ≠ o.1.2 ∧
          n_w.re = o'.1.2.signedDistance (1 - ‖z‖)) := by
    intro w h1 h2 x t_w n_w
    have hδ_ε : δ_z ≤ ε_v / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_ρ : δ_z ≤ ρ_tube0 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_pt : δ_z ≤ δ_pt / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_4 : δ_z ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hw_Vok : w ∈ V_ok := by
      have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
      refine hεv_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
      have hsc := scale_radialDirection w.1
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
      exact max_lt (by linarith) (by linarith)
    have hx_eq : x = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t_w, n_w) := by
      change (h o).attachingBoundary.chart w = _
      rw [hVg_eq w (hVg'_mem hw_Vok.1), hOutChart_eq o]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]; rfl
    have hre_abs : |w.2.re| < δ_pt := lt_of_le_of_lt (Complex.abs_re_le_norm w.2) (by linarith)
    have ht_pt : t_w ∈ puncturedTorus := by
      dsimp only [t_w, TorusFactor.outletCoordinates]
      exact hδpt o.1.2 (radialDirection w.1) w.2.re hre_abs
    have hnw_norm : ‖n_w‖ < ρ_tube0 := by
      have hre_n : |n_w.re| = |1 - ‖w.1‖| := by
        change |(toComplex (o.1.2.signedDistance (1 - ‖w.1‖)) w.2.im).re| = _
        rw [toComplex_re]; cases o.1.2
        · rfl
        · exact abs_neg (1 - ‖w.1‖)
      have him_n : |n_w.im| ≤ ‖w.2‖ := by
        change |(toComplex (o.1.2.signedDistance (1 - ‖w.1‖)) w.2.im).im| ≤ _
        rw [toComplex_im]; exact Complex.abs_im_le_norm w.2
      have h1' : |1 - ‖w.1‖| < δ_z := by rwa [abs_sub_comm]
      calc ‖n_w‖ ≤ |n_w.re| + |n_w.im| := Complex.norm_le_abs_re_add_abs_im _
        _ < δ_z + δ_z := by linarith
        _ < ρ_tube0 := by linarith
    have hsrc_w : (r.surface.sites.torusInclusion o.1.1.1 t_w, n_w) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface o.1.1.2 _ ht_pt), mem_ball_zero_iff.mpr hnw_norm⟩).1
    refine ⟨hw_Vok.2.2.1, hw_Vok.2.2.2, hx_eq, hsrc_w, by simp [n_w, TorusFactor.outletCoordinates],
      by simp [n_w, TorusFactor.outletCoordinates], ht_pt, fun o' z hlo hhi hEqz => ?_⟩
    have hg0 : (h o').attachingBoundary.chart (z, 0) =
        r.surface.chart (r.surface.sites.outletChart o'.1.1.1 o'.1.2 1 (z, 0)) := by
      rw [hδz0_eq o' z (by linarith [min_le_left (δ_z0 o') (ρ_tube0 / 2)]) hhi, hOutChart_eq o']; rfl
    rw [hx_eq, hg0, fplus_outletChart_zero_eq] at hEqz
    have hpt_z := axes_subset_puncturedTorus (coordinateCircle_axes o'.1.2 (radialDirection z))
    have hwn_z : ‖toComplex (o'.1.2.signedDistance (1 - ‖z‖)) 0‖ < ρ_tube0 := by
      rw [fplus_signedDistance_norm hhi]; linarith [min_le_right (δ_z0 o') (ρ_tube0 / 2)]
    have hsrc_z : (r.surface.sites.torusInclusion o'.1.1.1 (o'.1.2.coordinateCircle (radialDirection z)),
        toComplex (o'.1.2.signedDistance (1 - ‖z‖)) 0) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface o'.1.1.2 _ hpt_z), mem_ball_zero_iff.mpr hwn_z⟩).1
    have hpair := e_r.injOn hsrc_w hsrc_z (by rw [congrFun he_eq, congrFun he_eq]; exact hEqz)
    have hnw_eq : n_w = toComplex (o'.1.2.signedDistance (1 - ‖z‖)) 0 := congrArg Prod.snd hpair
    have him0 : n_w.im = 0 := by rw [hnw_eq]; simp
    have hteq := r.surface.sites.torusInclusion_eq o.1.1.2 o'.1.1.2
      (puncturedTorus_subset_chart ht_pt) (puncturedTorus_subset_chart hpt_z) (congrArg Prod.fst hpair)
    refine ⟨him0, ?_, ?_⟩
    · intro hEqo
      subst hEqo
      have hw_im0 : w.2.im = 0 := by simpa [n_w, TorusFactor.outletCoordinates] using him0
      have hcoord : o'.1.2.permute (radialDirection w.1, circleParam w.2.re) =
          o'.1.2.coordinateCircle (radialDirection z) := hteq.2
      have hcp0 : circleParam w.2.re = circleParam 0 := by
        have h1 := congrArg o'.1.2.permute hcoord
        rw [TorusFactor.permute_permute] at h1
        have h2 : o'.1.2.permute (o'.1.2.coordinateCircle (radialDirection z)) = (radialDirection z, circleParam 0) := by
          cases o'.1.2 <;> simp [TorusFactor.coordinateCircle, TorusFactor.permute]
        rw [h2] at h1
        exact congrArg Prod.snd h1
      have hw_re0 : w.2.re = 0 := by
        have hmem : w.2.re ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
          have habs : |w.2.re| < 1 / 4 := lt_of_le_of_lt (Complex.abs_re_le_norm w.2) (by linarith)
          exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
        have h0mem : (0 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by norm_num
        have harg := congrArg (argumentLift (-1 / 2)) hcp0
        rwa [argumentLift_circleParam hmem, argumentLift_circleParam h0mem] at harg
      exact Complex.ext hw_re0 hw_im0
    · intro hne'
      have hsite : o'.1.1 = o.1.1 := Subtype.ext hteq.1.symm
      have hfac : o'.1.2 ≠ o.1.2 := fun hf => hne' (Subtype.ext (Prod.ext hsite hf))
      exact ⟨hsite, hfac, by rw [hnw_eq]; simp⟩
  -- Part 2 & Part 3 both follow immediately from `hw_core`!
  refine ⟨hPart1, ⟨δ_z, hδz_pos, fun w h1 h2 him_ne hyZ => ?_⟩, ⟨δ_z, hδz_pos, fun w hlo hhi h2 hw_ne hyZ => ?_⟩⟩
  · obtain ⟨hxU, hxK, hx_eq, hsrc_w, him_eq, _, _, hch_eq⟩ := hw_core w h1 h2
    obtain ⟨x', hx'T, hΦeq⟩ := hZ_in_U ⟨hyZ, ⟨_, hxU, rfl⟩⟩
    have hx_is : x' = (h o).attachingBoundary.chart w := hΦ_inj (hT_W hx'T) (hUbox_W hxU) hΦeq
    rw [hx_is] at hx'T
    rcases hx'T with hr | hch
    · rw [hr_supp_eq] at hr
      rcases hr with ⟨s, hs, hEqs⟩
      rw [hx_eq] at hEqs
      have hsrc_s : (s, (0 : ℂ)) ∈ e_r.source :=
        (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρt0_pos)⟩).1
      have hpair := e_r.injOn hsrc_w hsrc_s (by rw [congrFun he_eq, congrFun he_eq]; exact hEqs.symm)
      have h0 : (o.1.2.outletCoordinates w).2 = 0 := congrArg Prod.snd hpair
      exact him_ne (by rw [← him_eq, h0]; rfl)
    · rcases mem_iUnion.mp hch with ⟨o', ho'⟩
      rcases hKho_split o' _ ho' with hzK | ⟨z, hlo', hhi', hEqz⟩
      · exact hxK (mem_iUnion.mpr ⟨o', hzK⟩)
      · exact him_ne (him_eq ▸ (hch_eq o' z hlo' hhi' hEqz).1)
  · have h1 : |‖w.1‖ - 1| < δ_z := abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨hxU, hxK, hx_eq, hsrc_w, _, hre_eq, _, hch_eq⟩ := hw_core w h1 h2
    obtain ⟨x', hx'T, hΦeq⟩ := hZ_in_U ⟨hyZ, ⟨_, hxU, rfl⟩⟩
    have hx_is : x' = (h o).attachingBoundary.chart w := hΦ_inj (hT_W hx'T) (hUbox_W hxU) hΦeq
    rw [hx_is] at hx'T
    rcases hx'T with hr | hch
    · rw [hr_supp_eq] at hr
      rcases hr with ⟨s, hs, hEqs⟩
      rw [hx_eq] at hEqs
      have hsrc_s : (s, (0 : ℂ)) ∈ e_r.source :=
        (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρt0_pos)⟩).1
      have hpair := e_r.injOn hsrc_w hsrc_s (by rw [congrFun he_eq, congrFun he_eq]; exact hEqs.symm)
      have h0 : (o.1.2.outletCoordinates w).2.re = 0 := by rw [congrArg Prod.snd hpair]; rfl
      rw [hre_eq] at h0
      cases hf : o.1.2 <;> rw [hf] at h0 <;> simp [TorusFactor.signedDistance] at h0 <;> linarith
    · rcases mem_iUnion.mp hch with ⟨o', ho'⟩
      rcases hKho_split o' _ ho' with hzK | ⟨z, hlo', hhi', hEqz⟩
      · exact hxK (mem_iUnion.mpr ⟨o', hzK⟩)
      · by_cases hEq : o' = o
        · exact hw_ne ((hch_eq o' z hlo' hhi' hEqz).2.1 hEq)
        · obtain ⟨_, hfac, hre'⟩ := (hch_eq o' z hlo' hhi' hEqz).2.2 hEq
          rw [hre_eq] at hre'
          cases hf1 : o.1.2 <;> cases hf2 : o'.1.2 <;> rw [hf1, hf2] at hre' hfac
          · exact hfac rfl
          · simp [TorusFactor.signedDistance] at hre'; linarith
          · simp [TorusFactor.signedDistance] at hre'; linarith
          · exact hfac rfl

end ChildCollarPropagation

/-! ## Section 2 — Inductive Tower Step (`d → d + 1`) for `P1BStep3ShiftedOuterLiftSpec` -/

section ShiftedOuterTowerStep

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 2400000 in
/-- **Shifted Outer-Contracted Inductive Step (`d → d + 1`)**:
Lifts any admissible positive-genus `.uncapped` attachment `Tower.attach r h` inside `U_box ⊆ W`
over child `P1BStep3ShiftedOuterLiftSpec d` lifts with external caps `(E_caps o, E_open o)` and
obstacle `Z_avoid`. -/
theorem p1bStep3_shiftedOuter_tower_step
    {K : Set M} {d : ℕ}
    (r : TowerStage .uncapped) (hne : r.surface.sites.sites.Nonempty)
    (h : r.Outlet → Tower) (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r h).support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : (Tower.attach r h).interiorSupport ⊆ U_box)
    {Z_avoid : Set M}
    (hZ_in_U : Z_avoid ∩ Φ '' U_box ⊆ Φ '' (Tower.attach r h).support)
    (hZ_collar : ∃ δ_z > 0, ∀ w : complexTwoSpace,
      |‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z → w.2.im ≠ 0 →
      Φ (r.surface.attachingBoundary.chart w) ∉ Z_avoid)
    (E_caps E_open : r.Outlet → Set M)
    (hEc_cl : ∀ o, IsClosed (E_caps o))
    (hEo_sub : ∀ o, E_open o ⊆ E_caps o)
    (hEc_surf : ∀ o, Disjoint (E_caps o) (Φ '' r.surface.image))
    (hEc_sib : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' (h o').support))
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      (Z_avoid ∩ Φ '' U_c ⊆ Φ '' (h o).support) →
      (∃ δ_z > 0, ∀ w : complexTwoSpace,
        |‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z → w.2.im ≠ 0 →
        Φ ((h o).attachingBoundary.chart w) ∉ Z_avoid) →
      P1BStep3ShiftedOuterLiftSpec (K := K) d (h o) W U_c Φ (E_caps o) (E_open o) Z_avoid) :
    P1BStep3ShiftedOuterLiftSpec (K := K) (d + 1) (Tower.attach r h) W U_box Φ
      (⋃ o : r.Outlet, E_caps o) (⋃ o : r.Outlet, E_open o) Z_avoid := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  obtain ⟨δ_z_top, hδzt_pos, hZ_col_top⟩ := hZ_collar
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_sub, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  let U_c : r.Outlet → Set complexTwoSpace := fun o' =>
    U_c0 o' ∩ (W ∩ Φ ⁻¹' (⋃ o : {o : r.Outlet // o ≠ o'}, E_caps o.1)ᶜ)
  have hUc_o : ∀ o', IsOpen (U_c o') := fun o' =>
    (hUc0_o o').inter (hΦ_cd.continuousOn.isOpen_inter_preimage hWo
      (isClosed_iUnion_of_finite fun (o : {o : r.Outlet // o ≠ o'}) => hEc_cl o.1).isOpen_compl)
  have hUc_sub : ∀ o', U_c o' ⊆ U_box := fun o' => inter_subset_left.trans (hUc0_sub o')
  have hUc_int : ∀ o', (h o').interiorSupport ⊆ U_c o' := fun o' x hx => by
    refine ⟨hUc0_int o' hx, hT_W (Tower.child_subset h o' ((h o').nostrict hx)), ?_⟩
    intro hmem; rcases mem_iUnion.mp hmem with ⟨⟨o, hne'⟩, ho⟩
    exact Set.disjoint_left.mp (hEc_sib o o' hne') ho ⟨x, (h o').nostrict hx, rfl⟩
  have hUc_disj_r : ∀ o', Disjoint (U_c o') r.support := fun o' =>
    (hUc0_disj o').mono_left inter_subset_left
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj_r o').mono_right ((hadm.entry o').framedCircle_image_eq ▸ ((r.tips o').trans r.nostrict))
  have hUc_pw : Pairwise (fun o₁ o₂ => Disjoint (U_c o₁) (U_c o₂)) :=
    fun _ _ hne' => (hUc0_pw hne').mono inter_subset_left inter_subset_left
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj_r o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  have hEc_disj_Uc : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' U_c o') := by
    intro o o' hne'; rw [Set.disjoint_right]
    rintro _ ⟨x, hx, rfl⟩ hmem
    exact hx.2.2 (mem_iUnion.mpr ⟨⟨o, hne'⟩, hmem⟩)
  -- Separate `⋃ o, E_caps o` from `r.surface` BEFORE choosing `η_c`.
  have hEc_open : IsOpen (W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo (isClosed_iUnion_of_finite hEc_cl).isOpen_compl
  have hEc_surf_sub : r.surface.chart '' (r.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hr_W ⟨s, hs, rfl⟩, fun hmem => ?_⟩
    rcases mem_iUnion.mp hmem with ⟨o, ho⟩
    exact Set.disjoint_left.mp (hEc_surf o) ho ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨ρ_ec, hρec_pos, hρec_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hEc_open hEc_surf_sub
  have hEc_disj_tube : ∀ o : r.Outlet,
      Disjoint (E_caps o) (Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_ec)))) := by
    intro o; rw [Set.disjoint_right]; rintro _ ⟨_, hx, rfl⟩ hm
    exact (hρec_sub hx).2 (mem_iUnion.mpr ⟨o, hm⟩)
  -- Propagate `hZ_in_U` and `hZ_collar` to every child `h o` and gather child specs!
  have hSpec_c (o : r.Outlet) := by
    obtain ⟨hZc_in, hZc_col, _⟩ := p1bStep3_shiftedOuter_child_hZ_collar r h hadm hWo hΦ_inj hT_W
      hUbox_o hUbox_W hUbox_sub hZ_in_U o (hUc_sub o) (hUc_disj_r o) (fun o' hne' => hUc_disj_sib o o' hne'.symm)
    exact hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o) hZc_in hZc_col
  choose η_max_c hηc_pos _ hLift_c using hSpec_c
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.surface.sites
  obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
    p1bStep3_oai_stage_openTube r.surface hWo hr_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    p1bStep3_towerSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube0 / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj_r o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  let η_max : ℝ := min η₀ (δ_z_top / 2)
  have hηmax_pos : 0 < η_max := lt_min hη₀_pos (by positivity)
  have hηmax_le : η_max ≤ 1 / 2 := (min_le_left _ _).trans hη₀_half.le
  refine ⟨η_max, hηmax_pos, hηmax_le, fun {η} hη0 hη_lt => ?_⟩
  have hη_lt₀ : η < η₀ := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_ltz : η < δ_z_top / 2 := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hη1 : η < 1 / 2 := lt_trans hη_lt₀ hη₀_half
  have hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
    fun p hp => by linarith [hη₀_sites p hp]
  obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj hr_W hW_K hη0 hη1 hη_sites
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  let η_sc : ℝ := min (min (1 / 4 : ℝ) (ρ_tube / 2)) (min (min (ρ_tube0 / 2) (4 * ρ_Os)) (min (4 * ρ_side) (4 * ρ_ec)))
  have hηsc_pos : 0 < η_sc :=
    lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  let S_η : Finset ℝ :=
    insert η_sc
      ((Finset.univ.image fun o : r.Outlet => η_max_c o / 2) ∪
       (Finset.univ.image fun o : r.Outlet => δ_germ o / 2))
  let η_c : ℝ := S_η.min' (Finset.insert_nonempty _ _)
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · exact hηsc_pos
    · exact div_pos (hηc_pos o) two_pos
    · exact div_pos (hδg_pos o) two_pos
  have hηc_le : ∀ x ∈ S_η, η_c ≤ x := fun x hx => Finset.min'_le S_η x hx
  have hηc_sc : η_c ≤ η_sc := hηc_le η_sc (Finset.mem_insert_self _ _)
  have hηc_4 : η_c ≤ 1 / 4 := hηc_sc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηc_tube : η_c ≤ ρ_tube / 2 := hηc_sc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηc_tube0 : η_c ≤ ρ_tube0 / 2 := hηc_sc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hηc_Os : η_c ≤ 4 * ρ_Os := hηc_sc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hηc_side : η_c ≤ 4 * ρ_side := hηc_sc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηc_ec : η_c ≤ 4 * ρ_ec := hηc_sc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 := hηc_le (η_max_c o / 2) (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 := hηc_le (δ_germ o / 2) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))
    linarith [hδg_pos o]
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub hKextc_cpt hKextc_sub hGc using
    fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj_r o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  have hKb_cpt : IsCompact K_body := hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt)
  have hKb_sub : K_body ⊆ U_box := union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o))
  have hKext_cpt : IsCompact K_ext := isCompact_iUnion hKextc_cpt
  have hKext_sub : K_ext ⊆ ⋃ o : r.Outlet, E_open o := iUnion_mono hKextc_sub
  let ρ_sc : ℝ :=
    min (min (min ρ_surf (η / 2)) (min (δ_z_top / 4) (1 / (2 * Real.pi))))
        (min (min (min δ_pt (ρ_tube / 2)) (min (ρ_tube0 / 2) ρ_Os))
             (min (min ρ_side ρ_ec) (4 * (1 - η_c / 8))))
  have hρsc_pos : 0 < ρ_sc :=
    lt_min
      (lt_min (lt_min hρsurf_pos (by positivity)) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (lt_min hδpt_pos (by positivity)) (lt_min (by positivity) hρOs_pos))
              (lt_min (lt_min hρside_pos hρec_pos) (by linarith)))
  let R_all : Finset ℝ :=
    insert ρ_sc
      ((Finset.univ.image fun o : r.Outlet => 8 * ρ_c o) ∪
       (Finset.univ.image fun o : r.Outlet => 8 * δ_germ o) ∪
       (Finset.univ.image ρ_sep_b) ∪
       (Finset.univ.image ρ_sep_ho))
  let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ((⟨o, rfl⟩ | ⟨o, rfl⟩) | ⟨o, rfl⟩) | ⟨o, rfl⟩
    · exact hρsc_pos
    · exact mul_pos (by norm_num) (hρc_pos o)
    · exact mul_pos (by norm_num) (hδg_pos o)
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, K_ext, hρmax_pos, hKb_cpt, hKb_sub, hKext_cpt, hKext_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_le : ∀ x ∈ R_all, ρ_base < x := fun x hx => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all x hx)
  have hρ_sc : ρ_base < ρ_sc := hρ_le ρ_sc (Finset.mem_insert_self _ _)
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_sc ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρ_eta : ρ_base < η / 2 := lt_of_lt_of_le hρ_sc ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ_z4 : ρ_base < δ_z_top / 4 := lt_of_lt_of_le hρ_sc ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_sc ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hρ_ec : ρ_base < ρ_ec := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_c_lt : ∀ o : r.Outlet, ρ_base < 8 * ρ_c o := fun o => hρ_le (8 * ρ_c o) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))))
  have hρ_g_lt : ∀ o : r.Outlet, ρ_base < 8 * δ_germ o := fun o => hρ_le (8 * δ_germ o) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))))
  have hρ_sb_lt : ∀ o : r.Outlet, ρ_base < ρ_sep_b o := fun o => hρ_le (ρ_sep_b o) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩))))
  have hρ_sho_lt : ∀ o : r.Outlet, ρ_base < ρ_sep_ho o := fun o => hρ_le (ρ_sep_ho o) (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))
  obtain ⟨e, S, hG, hS_W, hS_tube, hS_twoZone, hS_torSub, hS_torNorm, hS_basis, hS_torus, _, hS_base⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor, ρ_tor]
    have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
    linarith
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  let outOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → r.Outlet :=
    Sum.elim (fun j => ⟨(e (j.cast hG), .first), Or.inl rfl⟩)
      (fun j => ⟨(e (j.cast hG), .second), Or.inl rfl⟩)
  let sgnOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → ℝ :=
    Sum.elim (fun _ => sgn) (fun _ => -sgn)
  let bdyOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → FramedDiskBoundary M K :=
    Sum.elim S.toThickened.basisA S.toThickened.basisB
  have houtOf_inj : Function.Injective outOf := by
    rintro (j₁ | j₁) (j₂ | j₂) hEq
    · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
  have hsgnOf : ∀ x, |sgnOf x| = 1 := by rintro (j | j) <;> simp [sgnOf, hsgn]
  have hOutChart_eq : ∀ o : r.Outlet,
      (r.outletCircle o).chart = r.surface.chart ∘ r.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o.1 o.2]
  have hb_match : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : attachingRegion),
      (bdyOf x).map p = Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p.1)))) := by
    rintro (j | j) p
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).1
      have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
      rw [hcast] at h1
      have hgerm_eq := hδg_eq (outOf (Sum.inl j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inl j))])
        hsgn hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      dsimp only [bdyOf, sgnOf]; simp only [Sum.elim_inl]
      rw [h1, hgerm_eq, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).2
      have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
      rw [hcast] at h1
      have hgerm_eq := hδg_eq (outOf (Sum.inr j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inr j))])
        (by rwa [abs_neg]) hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      dsimp only [bdyOf, sgnOf]; simp only [Sum.elim_inr]
      rw [h1, hgerm_eq, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
  choose G_x hGx_W hGx_body hGx_open hGx_sh using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_c_lt (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  have hCol_props : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : StandardHandle),
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h o).attachingBoundary.chart w_pol = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_ec ∧ ‖w‖ ≤ 2 * ρ_Os ∧
      ‖w‖ < ρ_tube ∧ ‖w‖ < ρ_tube0 ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖w‖) := by
    intro x p hge o w_pol t w
    set u_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    set v_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv0 : |v_t 0| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
    have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
    have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (hsgnOf x)
      hρtor_rad hu_lo hu_le hv0 hv1 o.1.2
    have hwnorm : ‖w‖ ≤ η_c / 8 + ρ_base / 4 := by
      dsimp only [w]; rw [hw_eq]; have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1; linarith
    have hgerm_eq : (h o).attachingBoundary.chart w_pol =
        r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) := by
      rw [hδg_eq o hηc0 (hηc_germ o) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt o])
        (hsgnOf x) hTWn_norm hTWn_snd p hge, hOutChart_eq o]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith, by linarith, by linarith,
      by dsimp [w]; rw [hw_eq]; exact hout.1, by dsimp [w]; rw [hw_eq]; exact hout.2.1, fun hlt => ?_⟩
    · dsimp only [t]; rw [hw_eq]
      exact hδpt o.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
    · dsimp only [w]; rw [hw_eq]
      exact p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (hsgnOf x)
        hρtor_rad hu_lo (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt) hv1 o.1.2
  have hCol_in_Osurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      (h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))) ∈ O_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, _, hOs, _, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact hρOs_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(outOf x).1.1.1, (outOf x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr hOs⟩, rfl⟩
  have hCol_pw_disj : ∀ x₁ x₂ (p₁ p₂ : StandardHandle), x₁ ≠ x₂ →
      1 - η_c / 8 ≤ ‖(p₁.1 : Euc2)‖ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₁)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₁) (TW_n (handleToEuc4 p₁)))) ≠
        Φ ((h (outOf x₂)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) := by
    intro x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
    obtain ⟨heq₁, ht₁, _, _, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    have h1 := hΦ_inj (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₁ p₁ hge₁))))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    rw [heq₁, heq₂] at h1
    have h1_src : (r.surface.sites.torusInclusion (outOf x₁).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₁).1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩).1
    have h2_src : (r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩).1
    have h2 := e_r.injOn h1_src h2_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h3 := r.surface.sites.torusInclusion_eq (outOf x₁).1.1.2 (outOf x₂).1.1.2
      (puncturedTorus_subset_chart ht₁) (puncturedTorus_subset_chart ht₂) (congrArg Prod.fst h2)
    have hf_ne : (outOf x₁).1.2 ≠ (outOf x₂).1.2 := fun hf =>
      hne' (houtOf_inj (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf)))
    cases hf1 : (outOf x₁).1.2 <;> cases hf2 : (outOf x₂).1.2
    · exact hf_ne (hf1.trans hf2.symm)
    · linarith [hpos₁ hf1, hneg₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · linarith [hneg₁ hf1, hpos₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · exact hf_ne (hf1.trans hf2.symm)
  have hKc_disj_col : ∀ o₁ x₂ (p₂ : StandardHandle), o₁ ≠ outOf x₂ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₂)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) ∉ Φ '' U_c o₁ := by
    intro o₁ x₂ p₂ hne' hge₂ ⟨y, hy, hEq⟩
    have h1 := hΦ_inj (hUbox_W (hUc_sub _ hy))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    obtain ⟨heq₂, ht₂, hside₂, _, _, _, _, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at h1
    exact hUc0_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hy.1)
  have hEc_disj_col : ∀ o₁ x₂ (p₂ : StandardHandle), 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₂)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) ∉ E_caps o₁ := by
    intro o₁ x₂ p₂ hge₂ hmem
    obtain ⟨heq₂, ht₂, _, hec₂, _, _, _, _, _, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at hmem
    exact Set.disjoint_left.mp (hEc_disj_tube o₁) hmem
      ⟨_, ⟨(r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _),
        ⟨r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂, mem_closedBall_zero_iff.mpr hec₂⟩, rfl⟩, rfl⟩
  -- Reusable open-caps separation (works for BOTH `G_body` AND every shifted `G_sh`!).
  have hOpenZone_disj_S : ∀ x (A : Set M),
      (∀ y ∈ A, y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      Disjoint A S.toThickened.thickening := by
    intro x A hA; rw [Set.disjoint_left]; intro y hyA hyS
    rcases hA y hyA with (⟨z, hz, rfl⟩ | hke) | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · exact Set.disjoint_left.mp (hEc_disj_tube (outOf x)) (hEo_sub _ (hKextc_sub _ hke))
        (image_mono (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))) (hS_tube hyS))
    · obtain ⟨heq, ht, _, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
      rw [heq] at hyS
      have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
        (by rcases x with j | j <;> exact hyS) htube
      have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
  have hOpenZone_disj_otherBody : ∀ x y_idx (A : Set M), x ≠ y_idx →
      (∀ y ∈ A, y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      Disjoint A (SmoothModelGrope4D.bodyCarrier (G_x y_idx)) := by
    intro x y_idx A hxy hA; rw [Set.disjoint_left]; intro y hyA hyB
    rcases hA y hyA with (⟨z₁, hz₁, rfl⟩ | hke) | ⟨p₁, hge₁, _, rfl⟩
    · rcases hGx_body y_idx _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
      · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
    · rcases hGx_body y_idx _ hyB with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
      · exact Set.disjoint_left.mp (hEc_disj_Uc (outOf x) (outOf y_idx) (fun h => hxy (houtOf_inj h)))
          (hEo_sub _ (hKextc_sub _ hke)) ⟨z₂, hKc_sub _ hz₂, rfl⟩
      · exact hEc_disj_col (outOf x) y_idx p₂ hge₂ (hEo_sub _ (hKextc_sub _ hke))
    · rcases hGx_body y_idx _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact hKc_disj_col (outOf y_idx) x p₁ (fun h => Ne.symm hxy (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
      · exact hCol_pw_disj x y_idx p₁ p₂ hxy hge₁ hge₂ hEq
  have hChild_inter_stage : ∀ x,
      SmoothModelGrope4D.bodyCarrier (G_x x) ∩ S.toThickened.thickening = Set.range (bdyOf x).map := by
    intro x
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_x x))
      (by rcases x with j | j; exact S.toThickened.basisA_subset j; exact S.toThickened.basisB_subset j))
    rintro y ⟨hy_b, hy_S⟩
    rcases hGx_body x _ hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
        rw [heq] at hy_S
        have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
          (by rcases x with j | j <;> exact hy_S) htube
        have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, by simpa [TW_n] using hb_match x ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hChild_pw : Pairwise (fun x₁ x₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_x x₁)) (SmoothModelGrope4D.bodyCarrier (G_x x₂))) := by
    intro x₁ x₂ hne'; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases hGx_body x₁ _ hy₁ with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc_pw fun h => hne' (houtOf_inj h)) (hKc_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
      · exact hKc_disj_col (outOf x₁) x₂ p₂ (fun h => hne' (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact hKc_disj_col (outOf x₂) x₁ p₁ (fun h => hne'.symm (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
      · exact hCol_pw_disj x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
  let G_body : SmoothModelGrope4D b (d + 1) :=
    { stage := S
      childA := fun j => G_x (Sum.inl j)
      childB := fun j => G_x (Sum.inr j)
      childA_inter_stage := fun j => hChild_inter_stage (Sum.inl j)
      childB_inter_stage := fun j => hChild_inter_stage (Sum.inr j)
      child_body_pw := by rintro (j₁ | j₁) (j₂ | j₂) hne <;> exact hChild_pw hne
      child_openCaps_disj_body := by
        rintro (j | j)
        · exact Disjoint.union_right (Disjoint.union_right (hOpenZone_disj_S (Sum.inl j) _ (hGx_open (Sum.inl j)))
            (disjoint_iUnion_right.mpr fun k => by
              by_cases hEq : j = k
              · subst hEq; exact p1bStep3_grope_openCaps_disj_body (G_x (Sum.inl j))
              · exact hOpenZone_disj_otherBody (Sum.inl j) (Sum.inl k) _ (fun h => hEq (Sum.inl.inj h)) (hGx_open (Sum.inl j))))
            (disjoint_iUnion_right.mpr fun k =>
              hOpenZone_disj_otherBody (Sum.inl j) (Sum.inr k) _ (by simp) (hGx_open (Sum.inl j)))
        · exact Disjoint.union_right (Disjoint.union_right (hOpenZone_disj_S (Sum.inr j) _ (hGx_open (Sum.inr j)))
            (disjoint_iUnion_right.mpr fun k =>
              hOpenZone_disj_otherBody (Sum.inr j) (Sum.inl k) _ (by simp) (hGx_open (Sum.inr j))))
            (disjoint_iUnion_right.mpr fun k => by
              by_cases hEq : j = k
              · subst hEq; exact p1bStep3_grope_openCaps_disj_body (G_x (Sum.inr j))
              · exact hOpenZone_disj_otherBody (Sum.inr j) (Sum.inr k) _ (fun h => hEq (Sum.inr.inj h)) (hGx_open (Sum.inr j))) }
  have hS_zone_K : ∀ y ∈ S.toThickened.thickening, y ∈ Φ '' K_body ∨
      ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ (r.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
    intro y hy
    rcases hS_twoZone y hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
    · exact Or.inl ⟨_, Or.inl (subset_closure (hρOs_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩)), rfl⟩
    · exact Or.inr hcol
  have hGx_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body := by
    rintro x y (⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩)
    · exact ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  refine ⟨G_body, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_open (Sum.inl j) y hj with (hK | hE) | ⟨p, hge, _, hEq⟩
      · exact Or.inl (Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hE⟩))
      · exact Or.inl (Or.inl (hGx_in_K (Sum.inl j) y (Or.inr ⟨p, hge, hEq⟩)))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_open (Sum.inr j) y hj with (hK | hE) | ⟨p, hge, _, hEq⟩
      · exact Or.inl (Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hE⟩))
      · exact Or.inl (Or.inl (hGx_in_K (Sum.inr j) y (Or.inr ⟨p, hge, hEq⟩)))
  · -- Shifted grope factory `G_sh` avoiding `Z_avoid` with identical `bodyCarrier`!
    intro β ρ hβ0 hβ hρs0 hρs
    have hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    have hβ16 : |β| ≤ 1 / 16 := hβ200.trans (by norm_num)
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hβ16 hρs
    obtain ⟨hβA0, hβA, hρA⟩ := fplus_arcsin_eight_shift hβ0 hβ hρs
    have hβB0 : 0 < |-Real.arcsin (8 * β)| := by rwa [abs_neg]
    have hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    have hρB : ρ ≤ |Real.sin (-Real.arcsin (8 * β))| / 4 := by rwa [Real.sin_neg, abs_neg]
    let S' : SmoothModelSurfaceStage4D (b.subDisc hβ16 hρs0 hρ32) := S.subStage hβ200 hρs0 hρ32
    have hS'_sub : S'.toThickened.thickening ⊆ S.toThickened.thickening := S.subStage_thickening_subset hβ200 hρs0 hρ32
    -- Call child shifted factories on `basisA j` and `basisB j`:
    have hShA_ex : ∀ j : Fin S.toThickened.genus,
        ∃ GA : SmoothModelGrope4D (S'.toThickened.basisA j) d,
          SmoothModelGrope4D.bodyCarrier GA =
            SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1 ∧
          SmoothModelGrope4D.capsCarrier GA ⊆
            Φ '' K_c (outOf (Sum.inl j)) ∪ E_caps (outOf (Sum.inl j)) ∪
            (Φ '' ((h (outOf (Sum.inl j))).attachingBoundary.chart ''
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf (Sum.inl j)) ''
                (TW_n '' (handleToEuc4 '' {p : StandardHandle | 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖}))))) ∧
          SmoothModelGrope4D.openCapsCarrier GA ⊆
            Φ '' K_c (outOf (Sum.inl j)) ∪ K_ext_c (outOf (Sum.inl j)) ∪
            (Φ '' ((h (outOf (Sum.inl j))).attachingBoundary.chart ''
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf (Sum.inl j)) ''
                (TW_n '' (handleToEuc4 '' {p : StandardHandle | 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}))))) ∧
          Disjoint GA.carrier Z_avoid ∧
          Disjoint (SmoothModelGrope4D.openCapsCarrier GA) (SmoothModelGrope4D.bodyCarrier (G_x (Sum.inl j))) :=
      fun j => hGx_sh (Sum.inl j) hβA0 hβA hρs0 hρA
    have hShB_ex : ∀ j : Fin S.toThickened.genus,
        ∃ GB : SmoothModelGrope4D (S'.toThickened.basisB j) d,
          SmoothModelGrope4D.bodyCarrier GB =
            SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1 ∧
          SmoothModelGrope4D.capsCarrier GB ⊆
            Φ '' K_c (outOf (Sum.inr j)) ∪ E_caps (outOf (Sum.inr j)) ∪
            (Φ '' ((h (outOf (Sum.inr j))).attachingBoundary.chart ''
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf (Sum.inr j)) ''
                (TW_n '' (handleToEuc4 '' {p : StandardHandle | 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖}))))) ∧
          SmoothModelGrope4D.openCapsCarrier GB ⊆
            Φ '' K_c (outOf (Sum.inr j)) ∪ K_ext_c (outOf (Sum.inr j)) ∪
            (Φ '' ((h (outOf (Sum.inr j))).attachingBoundary.chart ''
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf (Sum.inr j)) ''
                (TW_n '' (handleToEuc4 '' {p : StandardHandle | 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}))))) ∧
          Disjoint GB.carrier Z_avoid ∧
          Disjoint (SmoothModelGrope4D.openCapsCarrier GB) (SmoothModelGrope4D.bodyCarrier (G_x (Sum.inr j))) :=
      fun j => hGx_sh (Sum.inr j) hβB0 hβB hρs0 hρB
    choose GA hGA_body hGA_caps hGA_open hGA_Z hGA_oc_body using hShA_ex
    choose GB hGB_body hGB_caps hGB_open hGB_Z hGB_oc_body using hShB_ex
    let G_sub0 := (G_body.subGrope hβ hρs0 hρ32).1
    have hOpenZone_sh : ∀ x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus,
        ∀ y ∈ Sum.elim (fun j => SmoothModelGrope4D.openCapsCarrier (GA j))
                       (fun j => SmoothModelGrope4D.openCapsCarrier (GB j)) x,
          y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
          ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
            y = Φ ((h (outOf x)).attachingBoundary.chart
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro (j | j) y hy
      · rcases hGA_open j hy with h1 | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, ⟨hge, hlt⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p, hge, hlt, rfl⟩
      · rcases hGB_open j hy with h1 | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, ⟨hge, hlt⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p, hge, hlt, rfl⟩
    let G_sh : SmoothModelGrope4D (b.subDisc hβ16 hρs0 hρ32) (d + 1) :=
      { stage := S'
        childA := GA
        childB := GB
        childA_inter_stage := fun j => by
          change SmoothModelGrope4D.bodyCarrier (GA j) ∩ S'.toThickened.thickening = _
          rw [hGA_body j]; exact G_sub0.childA_inter_stage j
        childB_inter_stage := fun j => by
          change SmoothModelGrope4D.bodyCarrier (GB j) ∩ S'.toThickened.thickening = _
          rw [hGB_body j]; exact G_sub0.childB_inter_stage j
        child_body_pw := fun x y hxy => by
          have h1 := G_sub0.child_body_pw hxy
          have hEq_s : ∀ z, Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (GA j))
              (fun j => SmoothModelGrope4D.bodyCarrier (GB j)) z =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1)
              (fun j => SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1) z := by
            rintro (j | j); exact hGA_body j; exact hGB_body j
          change Disjoint
            (Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (GA j))
              (fun j => SmoothModelGrope4D.bodyCarrier (GB j)) x)
            (Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (GA j))
              (fun j => SmoothModelGrope4D.bodyCarrier (GB j)) y)
          rw [hEq_s x, hEq_s y]; exact h1
        child_openCaps_disj_body := fun x => by
          refine Disjoint.union_right (Disjoint.union_right
            ((hOpenZone_disj_S x _ (hOpenZone_sh x)).mono_right hS'_sub)
            (disjoint_iUnion_right.mpr fun k => by
              change Disjoint _ (SmoothModelGrope4D.bodyCarrier (GA k))
              by_cases hEq : x = Sum.inl k
              · subst hEq; exact p1bStep3_grope_openCaps_disj_body (GA k)
              · rw [hGA_body k]
                exact (hOpenZone_disj_otherBody x (Sum.inl k) _ hEq (hOpenZone_sh x)).mono_right
                  ((G_x (Sum.inl k)).subGrope hβA hρs0 hρ32).2.1))
            (disjoint_iUnion_right.mpr fun k => by
              change Disjoint _ (SmoothModelGrope4D.bodyCarrier (GB k))
              by_cases hEq : x = Sum.inr k
              · subst hEq; exact p1bStep3_grope_openCaps_disj_body (GB k)
              · rw [hGB_body k]
                exact (hOpenZone_disj_otherBody x (Sum.inr k) _ hEq (hOpenZone_sh x)).mono_right
                  ((G_x (Sum.inr k)).subGrope hβB hρs0 hρ32).2.1) }
    have hGsh_body_eq : SmoothModelGrope4D.bodyCarrier G_sh = SmoothModelGrope4D.bodyCarrier G_sub0 := by
      change S'.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (GA j)) ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (GB j)) =
        S'.toThickened.thickening ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1) ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1)
      simp only [hGA_body, hGB_body]; rfl
    -- Prove `Disjoint S'.toThickened.thickening (Φ '' (Tower.attach r h).support)` and `Disjoint S'.thickening Z_avoid`:
    have hAvoid := (fplus_oaiStage_subStage_avoid r.surface hΦ_inj he_eq hsurf_sub htube_sub0
      hη0 hη1 hρ0 hsgn (by linarith) hρ_eta hTW_norm hTW_snd hTW_id hη_sites hlam1 e S hG
      hS_torus hS_base hβ0 hβ200 hρs0 hρs).1
    have hS_disj_Kho : ∀ o, Disjoint S.toThickened.thickening (Φ '' K_ho o) := by
      intro o; rw [Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
      rcases hS_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_ho o)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sho_lt o])))
      exact Set.disjoint_left.mp (hSep_ho o) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hUc_int o (hKho_int o hz)))) hz'W hEq.symm) ▸ hsub hz')
    have hS'_disj_supp : Disjoint S'.toThickened.thickening (Φ '' (Tower.attach r h).support) := by
      have hsup_eq : Φ '' (Tower.attach r h).support = Φ '' r.surface.image ∪ ⋃ o : r.Outlet, Φ '' (h o).support := by
        change Φ '' (r.support ∪ ⋃ o, (h o).support) = _; rw [hr_supp_eq, image_union, image_iUnion]
      rw [hsup_eq]
      refine Disjoint.union_right hAvoid.1 (disjoint_iUnion_right.mpr fun o => ?_)
      rw [Set.disjoint_left]; rintro y hyS ⟨zb, hzb, rfl⟩
      rcases hKho_split o zb hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_Kho o) (hS'_sub hyS) ⟨zb, hzK, rfl⟩
      · have hg0 : (h o).attachingBoundary.chart (zc, 0) =
            r.surface.chart (r.surface.sites.outletChart o.1.1.1 o.1.2 1 (zc, 0)) := by
          rw [hδz_eq o zc (by linarith [min_le_left (δ_z o) (ρ_tube0 / 2)]) hhi, hOutChart_eq o]; rfl
        rw [hg0] at hyS
        exact hAvoid.2 o.1.1.1 o.1.1.2 o.1.2 zc (by linarith [min_le_right (δ_z o) (ρ_tube0 / 2)]) hhi hyS
    have hS'_disj_Z : Disjoint S'.toThickened.thickening Z_avoid := by
      rw [Set.disjoint_left]; intro y hyS hyZ
      have hth_eq := S'.thickening_eq
      rw [hth_eq] at hyS
      rcases hyS with hbase | htor
      · rcases hbase with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have hv'_ne : normalStripBlendMap β ρ p.1.1 p.2.1 1 ≠ 0 :=
          fplus_normalStripBlend_y_ne_zero hβ0 hβ16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
        let v' : ClosedD2 := ⟨normalStripBlendMap β ρ p.1.1 p.2.1,
          mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hβ16 hρs0 hρ32
            (mem_closedBall_zero_iff.mp p.2.2))⟩
        have hy_eq : S'.baseMap (handleToEuc4 p) = S.baseMap (handleToEuc4 (p.1, v')) := by
          change S.baseMap (baseStripMap4D β ρ (handleToEuc4 p)) = _
          congr 1; simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
        obtain ⟨u', hu'_rad, hu'_eq⟩ := hS_base (p.1, v') hp
        have hy_w : S'.baseMap (handleToEuc4 p) =
            Φ (r.surface.attachingBoundary.chart
              (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v'))))) := by
          rw [hy_eq, hu'_eq, r.surface.attachingBoundary_eq]; rfl
        by_cases hle : ‖(u' : Euc2)‖ ≤ 1 - η / 2
        · have hTW_eq : TW (handleToEuc4 (u', v')) = handleToEuc4 (u', v') :=
            hTW_id _ (by simpa [handleToEuc4] using hle)
          have hpol_in := p1bStep3_polarCollarMap_eq_inner (η := η) (ρ := ρ_base) (sgn := sgn)
            (z := handleToEuc4 (u', v')) (by simpa [handleToEuc4] using hle)
          have hw_norm2 : ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v')))).2‖ ≤ 2 * ρ_Os := by
            have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn (by linarith)
              (u := u'.1) (v := v'.1) (mem_closedBall_zero_iff.mp u'.2) (mem_closedBall_zero_iff.mp v'.2)
            rw [hTW_eq]; exact hbd.2.1.trans (by linarith)
          have hu'_pd : euc2ToComplex_A9 u'.1 ∈ r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8) := by
            refine ⟨⟨mem_closedUnitDisk_iff.mpr (by rw [euc2ToComplex_A9.norm_map]; exact mem_closedBall_zero_iff.mp u'.2),
              ?_⟩, mem_closedBall_zero_iff.mpr (by rw [euc2ToComplex_A9.norm_map]; linarith)⟩
            rw [r.surface.sites.mem_puncturedPlane_iff]
            intro q hq
            have hsub : q.radius • q.inverse.parametrize (euc2ToComplex_A9 u'.1) = euc2ToComplex_A9 u'.1 - q.center :=
              eq_sub_of_add_eq' (ScaledDisk.parametrize_op q (euc2ToComplex_A9 u'.1))
            have hnorm := congrArg norm hsub
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos q.radius_pos] at hnorm
            have hrad := hu'_rad (e.symm ⟨q, hq⟩); rw [e.apply_symm_apply] at hrad
            nlinarith [q.radius_pos]
          have hy_U : S'.baseMap (handleToEuc4 p) ∈ Φ '' U_box := by
            rw [hy_w, r.surface.attachingBoundary_eq]
            refine mem_image_of_mem Φ (hOsurf_cl_sub (subset_closure (hρOs_sub
              ⟨(r.surface.sites.planeInclusion (euc2ToComplex_A9 u'.1),
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v')))).2),
                ⟨Or.inl ⟨euc2ToComplex_A9 u'.1, hu'_pd, rfl⟩, mem_closedBall_zero_iff.mpr hw_norm2⟩, ?_⟩)))
            congr 1; apply Prod.ext
            · change r.surface.sites.planeInclusion (euc2ToComplex_A9 u'.1) =
                r.surface.sites.planeInclusion (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v')))).1
              rw [hTW_eq, hpol_in]; simp [handleToEuc4]
            · rfl
          exact Set.disjoint_left.mp hS'_disj_supp
            (hth_eq ▸ Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩) (hZ_in_U ⟨hyZ, hy_U⟩)
        · push Not at hle
          have hbd_out := p1bStep3_polarCollarMap_outerBand_dist hη0 (by linarith) hρ0 hsgn (by linarith)
            (z := TW (handleToEuc4 (u', v')))
            (by rw [hTW_norm]; simpa [handleToEuc4] using hle)
            (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp u'.2)
            (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp v'.2)
          have him_ne : (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v')))).2.im ≠ 0 :=
            fplus_polarCollarMap_im_ne_zero hρ0 hsgn
              (by rw [hTW_snd]
                  exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 (u', v'))).2 (1 : Fin 2)).trans
                    (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp v'.2))
              (by rw [hTW_snd]; simpa [handleToEuc4, v'] using hv'_ne)
          rw [hy_w] at hyZ
          exact hZ_col_top _ (by linarith [hbd_out.1]) (by linarith [hbd_out.2]) him_ne hyZ
      · rcases mem_iUnion.mp htor with ⟨j, hj⟩
        have hj' : y ∈ S.torusMap j '' modelPuncturedTorus4D := by
          change y ∈ (S.torusMap j ∘ torusStripMap β ρ) '' modelPuncturedTorus4D at hj
          rw [Set.image_comp] at hj
          exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hβ16 hρs0 hρ32) hj
        rcases hS_torSub j hj' with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
        have hy_U : Φ (r.surface.chart (s, w)) ∈ Φ '' U_box :=
          mem_image_of_mem Φ (hOsurf_cl_sub (subset_closure (hρOs_sub ⟨(s, w),
            ⟨Or.inr hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩)))
        exact Set.disjoint_left.mp hS'_disj_supp (hth_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, hj⟩)) (hZ_in_U ⟨hyZ, hy_U⟩)
    refine ⟨G_sh, hGsh_body_eq, ?_, ?_, ?_, ?_⟩
    · rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        rcases hGA_caps j hj with (hK | hE) | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl (Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK)))
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hE⟩))
        · exact Or.inl (Or.inl (hGx_in_K (Sum.inl j) _ (Or.inr ⟨p, hge, rfl⟩)))
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        rcases hGB_caps j hj with (hK | hE) | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl (Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK)))
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hE⟩))
        · exact Or.inl (Or.inl (hGx_in_K (Sum.inr j) _ (Or.inr ⟨p, hge, rfl⟩)))
    · rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        rcases hOpenZone_sh (Sum.inl j) y hj with (hK | hE) | ⟨p, hge, _, hEq⟩
        · exact Or.inl (Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK)))
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hE⟩))
        · exact Or.inl (Or.inl (hGx_in_K (Sum.inl j) y (Or.inr ⟨p, hge, hEq⟩)))
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        rcases hOpenZone_sh (Sum.inr j) y hj with (hK | hE) | ⟨p, hge, _, hEq⟩
        · exact Or.inl (Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK)))
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hE⟩))
        · exact Or.inl (Or.inl (hGx_in_K (Sum.inr j) y (Or.inr ⟨p, hge, hEq⟩)))
    · have hcar_sub : G_sh.carrier ⊆ S'.toThickened.thickening ∪
          (⋃ j, SmoothModelGrope4D.carrier (GA j)) ∪ (⋃ j, SmoothModelGrope4D.carrier (GB j)) := by
        rintro y (((h1 | h2) | h3) | (h4 | h5))
        · exact Or.inl (Or.inl h1)
        · rcases mem_iUnion.mp h2 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
        · rcases mem_iUnion.mp h3 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
        · rcases mem_iUnion.mp h4 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
        · rcases mem_iUnion.mp h5 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
      exact Disjoint.mono_left hcar_sub (Disjoint.union_left
        (Disjoint.union_left hS'_disj_Z (disjoint_iUnion_left.mpr hGA_Z))
        (disjoint_iUnion_left.mpr hGB_Z))
    · refine Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => Disjoint.union_right (Disjoint.union_right
          (hOpenZone_disj_S (Sum.inl j) _ (hOpenZone_sh (Sum.inl j)))
          (disjoint_iUnion_right.mpr fun k => by
            by_cases hEq : j = k
            · subst hEq; exact hGA_oc_body j
            · exact hOpenZone_disj_otherBody (Sum.inl j) (Sum.inl k) _ (fun h => hEq (Sum.inl.inj h)) (hOpenZone_sh (Sum.inl j))))
          (disjoint_iUnion_right.mpr fun k =>
            hOpenZone_disj_otherBody (Sum.inl j) (Sum.inr k) _ (by simp) (hOpenZone_sh (Sum.inl j))))
        (disjoint_iUnion_left.mpr fun j => Disjoint.union_right (Disjoint.union_right
          (hOpenZone_disj_S (Sum.inr j) _ (hOpenZone_sh (Sum.inr j)))
          (disjoint_iUnion_right.mpr fun k =>
            hOpenZone_disj_otherBody (Sum.inr j) (Sum.inl k) _ (by simp) (hOpenZone_sh (Sum.inr j))))
          (disjoint_iUnion_right.mpr fun k => by
            by_cases hEq : j = k
            · subst hEq; exact hGB_oc_body j
            · exact hOpenZone_disj_otherBody (Sum.inr j) (Sum.inr k) _ (fun h => hEq (Sum.inr.inj h)) (hOpenZone_sh (Sum.inr j))))

end ShiftedOuterTowerStep

/-! ## Section 3 — Top `extCollar` Shifted Outer Lift Step (`d → d + 1`) -/

section ShiftedOuterExtCollarStep

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

abbrev p1bStep3_gropeBdry {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (_ : SmoothModelGrope4D b a) : FramedDiskBoundary M K := b

private lemma p1bStep3_shrinkOuterCollar_stage_props
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let G_cut := (G.shrinkOuterCollar hc0 hc).1
    (∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q)) ∧
    (∀ (j : Fin G.stage.toThickened.genus) (z : Euc4), G_cut.stage.torusMap j z = G.stage.torusMap j z) ∧
    G_cut.stage.toThickened.thickening ⊆ G.stage.toThickened.thickening := by
  intro G_cut
  have hbase : ∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q) := by
    intro p hp
    have hcs := (G.shrinkOuterCollar hc0 hc).2.2.2.2 p hp
    have hnf : ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ = collarShrink1D c ‖(p.1 : Euc2)‖ := by
      rw [collarShrink4D_norm_fst hc0.le hc, euc4ToEuc2Prod_handleToEuc4]
    have hle : collarShrink1D c ‖(p.1 : Euc2)‖ ≤ 1 - c := by
      rw [← collarShrink1D_one c]
      exact (strictMono_collarShrink1D hc0.le hc).monotone (mem_closedBall_zero_iff.mp p.1.2)
    let q_h : StandardHandle :=
      (⟨(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, mem_closedBall_zero_iff.mpr (by rw [hnf]; linarith)⟩, p.2)
    have hq_eq : handleToEuc4 q_h = collarShrink4D c (handleToEuc4 p) := by
      have hsnd : (p.2 : Euc2) = (euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).2 := by
        rw [collarShrink4D_snd, euc4ToEuc2Prod_handleToEuc4]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, (p.2 : Euc2)) = _
      rw [hsnd]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
    have hq_pb : q_h ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := by
      by_cases hhalf : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · have hid : collarShrink4D c (handleToEuc4 p) = handleToEuc4 p :=
          collarShrink4D_eq_self (by simpa [handleToEuc4] using hhalf)
        have hqp : q_h = p := isEmbedding_handleToEuc4.injective (hq_eq.trans hid)
        rwa [hqp]
      · push Not at hhalf
        have hge_half : (1 / 2 : ℝ) < ‖(q_h.1 : Euc2)‖ := by
          change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖
          rw [hnf]
          have hgt := strictMono_collarShrink1D hc0.le hc hhalf
          rwa [collarShrink1D_eq_self le_rfl] at hgt
        intro l; by_contra hlt; push Not at hlt
        have hlt4 := punctureBall_norm_lt_quarter G.stage.genus_pos l hlt.le
        linarith
    exact ⟨q_h, hq_pb, rfl, hcs.trans (congrArg G.stage.baseMap hq_eq.symm)⟩
  refine ⟨hbase, fun _ _ => rfl, ?_⟩
  intro y hy
  rw [G_cut.stage.thickening_eq] at hy
  rw [G.stage.thickening_eq]
  rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | htor
  · obtain ⟨q, hq, _, hEq⟩ := hbase p hp
    exact Or.inl ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, hEq.symm⟩
  · exact Or.inr htor

set_option maxHeartbeats 2800000 in
/-- **Top `extCollar` Shifted Outer Lift Step (`d → d + 1`)**:
Builds `G_body : SmoothModelGrope4D b (d + 1)` matching `p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn ∘ TW`
on `1 - η_col ≤ ‖u‖ ≤ 1`, TOGETHER with a clean rotated-shifted grope factory producing for EVERY
`c ∈ (0, 1/32]`, `β ≠ 0`, `|β| ≤ gropeShiftBound (d + 1)`, `0 < ρ_s ≤ |sin β| / 8` a
`G_sh : SmoothModelGrope4D ((G_body.shrinkOuterCollar hc0 hc).1.stage.toThickened.b.subDiscRot ...) (d + 1)`
whose `bodyCarrier = ((G_body.shrinkOuterCollar hc0 hc).1.subGropeRot ...).1.bodyCarrier` and whose
entire `carrier` is **100% disjoint from `Z_avoid`**! -/
theorem p1bStep3_shiftedOuter_extCollar_step
    {K : Set M} {d : ℕ}
    (r : TowerStage .uncapped) (hne : r.surface.sites.sites.Nonempty)
    (h : r.Outlet → Tower) (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r h).support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : (Tower.attach r h).interiorSupport ⊆ U_box)
    {Z_avoid : Set M}
    (hZ_in_U : Z_avoid ∩ Φ '' U_box ⊆ Φ '' (Tower.attach r h).support)
    (E_caps E_open : r.Outlet → Set M)
    (hEc_cl : ∀ o, IsClosed (E_caps o))
    (hEo_sub : ∀ o, E_open o ⊆ E_caps o)
    (hEc_surf : ∀ o, Disjoint (E_caps o) (Φ '' r.surface.image))
    (hEc_sib : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' (h o').support))
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      (Z_avoid ∩ Φ '' U_c ⊆ Φ '' (h o).support) →
      (∃ δ_z > 0, ∀ w : complexTwoSpace,
        |‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z → w.2.im ≠ 0 →
        Φ ((h o).attachingBoundary.chart w) ∉ Z_avoid) →
      P1BStep3ShiftedOuterLiftSpec (K := K) d (h o) W U_c Φ (E_caps o) (E_open o) Z_avoid)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    {δ_z_top : ℝ} (hδzt_pos : 0 < δ_z_top) (hη_ltz : η < δ_z_top)
    (hZ_strict : ∀ w : complexTwoSpace,
      1 - δ_z_top < ‖w.1‖ → ‖w.1‖ < 1 → ‖w.2‖ < δ_z_top → w.2 ≠ 0 →
      Φ (r.surface.attachingBoundary.chart w) ∉ Z_avoid) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
      IsCompact K_ext ∧ K_ext ⊆ ⋃ o : r.Outlet, E_open o ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (r.surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G_body : SmoothModelGrope4D b (d + 1)) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G_body.stage.baseMap (handleToEuc4 p) =
                Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G_body ⊆ Φ '' W ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G_body,
              y ∈ Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.openCapsCarrier G_body ⊆ Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound (d + 1))
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hβ16 : |β| ≤ 1 / 16 := (hβ.trans (gropeShiftBound_le_200 (d + 1))).trans (by norm_num)
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 (d + 1)))
                linarith
              ∃ G_sh : SmoothModelGrope4D
                  ((p1bStep3_gropeBdry (G_body.shrinkOuterCollar hc0 hc).1).subDiscRot hβ16 hρs0 hρ32) (d + 1),
                SmoothModelGrope4D.bodyCarrier G_sh =
                  SmoothModelGrope4D.bodyCarrier ((G_body.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1 ∧
                SmoothModelGrope4D.capsCarrier G_sh ⊆ Φ '' K_body ∪ ⋃ o : r.Outlet, E_caps o ∧
                SmoothModelGrope4D.openCapsCarrier G_sh ⊆ Φ '' K_body ∪ K_ext ∧
                Disjoint G_sh.carrier Z_avoid ∧
                Disjoint (SmoothModelGrope4D.openCapsCarrier G_sh) (SmoothModelGrope4D.bodyCarrier G_body)) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_sub, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  let U_c : r.Outlet → Set complexTwoSpace := fun o' =>
    U_c0 o' ∩ (W ∩ Φ ⁻¹' (⋃ o : {o : r.Outlet // o ≠ o'}, E_caps o.1)ᶜ)
  have hUc_o : ∀ o', IsOpen (U_c o') := fun o' =>
    (hUc0_o o').inter (hΦ_cd.continuousOn.isOpen_inter_preimage hWo
      (isClosed_iUnion_of_finite fun (o : {o : r.Outlet // o ≠ o'}) => hEc_cl o.1).isOpen_compl)
  have hUc_sub : ∀ o', U_c o' ⊆ U_box := fun o' => inter_subset_left.trans (hUc0_sub o')
  have hUc_int : ∀ o', (h o').interiorSupport ⊆ U_c o' := fun o' x hx => by
    refine ⟨hUc0_int o' hx, hT_W (Tower.child_subset h o' ((h o').nostrict hx)), ?_⟩
    intro hmem; rcases mem_iUnion.mp hmem with ⟨⟨o, hne'⟩, ho⟩
    exact Set.disjoint_left.mp (hEc_sib o o' hne') ho ⟨x, (h o').nostrict hx, rfl⟩
  have hUc_disj_r : ∀ o', Disjoint (U_c o') r.support := fun o' => (hUc0_disj o').mono_left inter_subset_left
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj_r o').mono_right ((hadm.entry o').framedCircle_image_eq ▸ ((r.tips o').trans r.nostrict))
  have hUc_pw : Pairwise (fun o₁ o₂ => Disjoint (U_c o₁) (U_c o₂)) :=
    fun _ _ hne' => (hUc0_pw hne').mono inter_subset_left inter_subset_left
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj_r o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  have hEc_disj_Uc : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' U_c o') := by
    intro o o' hne'; rw [Set.disjoint_right]
    rintro _ ⟨x, hx, rfl⟩ hmem; exact hx.2.2 (mem_iUnion.mpr ⟨⟨o, hne'⟩, hmem⟩)
  have hEc_open : IsOpen (W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo (isClosed_iUnion_of_finite hEc_cl).isOpen_compl
  have hEc_surf_sub : r.surface.chart '' (r.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hr_W ⟨s, hs, rfl⟩, fun hmem => ?_⟩
    rcases mem_iUnion.mp hmem with ⟨o, ho⟩
    exact Set.disjoint_left.mp (hEc_surf o) ho ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨ρ_ec, hρec_pos, hρec_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hEc_open hEc_surf_sub
  have hEc_disj_tube : ∀ o : r.Outlet,
      Disjoint (E_caps o) (Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_ec)))) := by
    intro o; rw [Set.disjoint_right]; rintro _ ⟨_, hx, rfl⟩ hm
    exact (hρec_sub hx).2 (mem_iUnion.mpr ⟨o, hm⟩)
  have hSpec_c (o : r.Outlet) := by
    obtain ⟨hZc_in, hZc_col, _⟩ := p1bStep3_shiftedOuter_child_hZ_collar r h hadm hWo hΦ_inj hT_W
      hUbox_o hUbox_W hUbox_sub hZ_in_U o (hUc_sub o) (hUc_disj_r o) (fun o' hne' => hUc_disj_sib o o' hne'.symm)
    exact hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o) hZc_in hZc_col
  choose η_max_c hηc_pos _ hLift_c using hSpec_c
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨e_r, U_surf, ρ_surf, ρ_tube, he_eq, hsurf_sub, htube_sub, hρsurf_pos, hρtube_pos, h2ρ_le, hSurf⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj
      hr_W hW_K hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    p1bStep3_towerSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj_r o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  let η_sc : ℝ := min (min (1 / 4 : ℝ) (ρ_tube / 2)) (min (4 * ρ_Os) (min (4 * ρ_side) (4 * ρ_ec)))
  have hηsc_pos : 0 < η_sc :=
    lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let S_η : Finset ℝ :=
    insert η_sc
      ((Finset.univ.image fun o : r.Outlet => η_max_c o / 2) ∪
       (Finset.univ.image fun o : r.Outlet => δ_germ o / 2))
  let η_c : ℝ := S_η.min' (Finset.insert_nonempty _ _)
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · exact hηsc_pos
    · exact div_pos (hηc_pos o) two_pos
    · exact div_pos (hδg_pos o) two_pos
  have hηc_le : ∀ x ∈ S_η, η_c ≤ x := fun x hx => Finset.min'_le S_η x hx
  have hηc_sc : η_c ≤ η_sc := hηc_le η_sc (Finset.mem_insert_self _ _)
  have hηc_4 : η_c ≤ 1 / 4 := hηc_sc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηc_tube : η_c ≤ ρ_tube / 2 := hηc_sc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηc_Os : η_c ≤ 4 * ρ_Os := hηc_sc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc_side : η_c ≤ 4 * ρ_side := hηc_sc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηc_ec : η_c ≤ 4 * ρ_ec := hηc_sc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 := hηc_le (η_max_c o / 2) (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 := hηc_le (δ_germ o / 2) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))
    linarith [hδg_pos o]
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub hKextc_cpt hKextc_sub hGc using
    fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj_r o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  have hKb_cpt : IsCompact K_body := hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt)
  have hKb_sub : K_body ⊆ U_box := union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o))
  have hKext_cpt : IsCompact K_ext := isCompact_iUnion hKextc_cpt
  have hKext_sub : K_ext ⊆ ⋃ o : r.Outlet, E_open o := iUnion_mono hKextc_sub
  let ρ_sc : ℝ :=
    min (min (min ρ_surf (δ / 8)) (min ((δ_z_top - η / 2) / 4) (δ_z_top / 4)))
        (min (min (min (1 / (2 * Real.pi)) δ_pt) (min (ρ_tube / 2) ρ_Os))
             (min (min ρ_side ρ_ec) (4 * (1 - η_c / 8))))
  have hρsc_pos : 0 < ρ_sc :=
    lt_min
      (lt_min (lt_min hρsurf_pos (by positivity)) (lt_min (by linarith) (by positivity)))
      (lt_min (lt_min (lt_min (by positivity) hδpt_pos) (lt_min (by positivity) hρOs_pos))
              (lt_min (lt_min hρside_pos hρec_pos) (by linarith)))
  let R_all : Finset ℝ :=
    insert ρ_sc
      ((Finset.univ.image fun o : r.Outlet => 8 * ρ_c o) ∪
       (Finset.univ.image fun o : r.Outlet => 8 * δ_germ o) ∪
       (Finset.univ.image ρ_sep_b) ∪
       (Finset.univ.image ρ_sep_ho))
  let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ((⟨o, rfl⟩ | ⟨o, rfl⟩) | ⟨o, rfl⟩) | ⟨o, rfl⟩
    · exact hρsc_pos
    · exact mul_pos (by norm_num) (hρc_pos o)
    · exact mul_pos (by norm_num) (hδg_pos o)
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, K_ext, hρmax_pos, hKb_cpt, hKb_sub, hKext_cpt, hKext_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_le : ∀ x ∈ R_all, ρ_base < x := fun x hx => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all x hx)
  have hρ_sc : ρ_base < ρ_sc := hρ_le ρ_sc (Finset.mem_insert_self _ _)
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_sc ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρ_δ8 : ρ_base < δ / 8 := lt_of_lt_of_le hρ_sc ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ_zgap : ρ_base < (δ_z_top - η / 2) / 4 := lt_of_lt_of_le hρ_sc ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_z4 : ρ_base < δ_z_top / 4 := lt_of_lt_of_le hρ_sc ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hρ_ec : ρ_base < ρ_ec := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_sc ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_c_lt : ∀ o : r.Outlet, ρ_base < 8 * ρ_c o := fun o => hρ_le (8 * ρ_c o) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))))
  have hρ_g_lt : ∀ o : r.Outlet, ρ_base < 8 * δ_germ o := fun o => hρ_le (8 * δ_germ o) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))))
  have hρ_sb_lt : ∀ o : r.Outlet, ρ_base < ρ_sep_b o := fun o => hρ_le (ρ_sep_b o) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩))))
  have hρ_sho_lt : ∀ o : r.Outlet, ρ_base < ρ_sep_ho o := fun o => hρ_le (ρ_sep_ho o) (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)))
  obtain ⟨g, e, S, hG, hS_W, hS_tube, hS_twoZone, hS_torNorm, hS_basis, _,
      ⟨η_col, hηcol0, hηcol_le, hS_col⟩, hS_base, hS_tor⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor, ρ_tor]
    have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
    linarith
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  let outOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → r.Outlet :=
    Sum.elim (fun j => ⟨(e (j.cast hG), .first), Or.inl rfl⟩)
      (fun j => ⟨(e (j.cast hG), .second), Or.inl rfl⟩)
  let sgnOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → ℝ :=
    Sum.elim (fun _ => sgn) (fun _ => -sgn)
  let bdyOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → FramedDiskBoundary M K :=
    Sum.elim S.toThickened.basisA S.toThickened.basisB
  have houtOf_inj : Function.Injective outOf := by
    rintro (j₁ | j₁) (j₂ | j₂) hEq
    · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
  have hsgnOf : ∀ x, |sgnOf x| = 1 := by rintro (j | j) <;> simp [sgnOf, hsgn]
  have hOutChart_eq : ∀ o : r.Outlet,
      (r.outletCircle o).chart = r.surface.chart ∘ r.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o.1 o.2]
  have hb_match : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : attachingRegion),
      (bdyOf x).map p = Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p.1)))) := by
    rintro (j | j) p
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).1
      have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
      rw [hcast] at h1
      have hgerm_eq := hδg_eq (outOf (Sum.inl j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inl j))])
        hsgn hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      dsimp only [bdyOf, sgnOf]; simp only [Sum.elim_inl]
      rw [h1, hgerm_eq, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).2
      have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
      rw [hcast] at h1
      have hgerm_eq := hδg_eq (outOf (Sum.inr j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inr j))])
        (by rwa [abs_neg]) hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      dsimp only [bdyOf, sgnOf]; simp only [Sum.elim_inr]
      rw [h1, hgerm_eq, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
  choose G_x hGx_W hGx_body hGx_open hGx_sh using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_c_lt (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  have hCol_props : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : StandardHandle),
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h o).attachingBoundary.chart w_pol = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_ec ∧ ‖w‖ ≤ 2 * ρ_Os ∧ ‖w‖ < ρ_tube ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖w‖) := by
    intro x p hge o w_pol t w
    set u_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    set v_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv0 : |v_t 0| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
    have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
    have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (hsgnOf x)
      hρtor_rad hu_lo hu_le hv0 hv1 o.1.2
    have hwnorm : ‖w‖ ≤ η_c / 8 + ρ_base / 4 := by
      dsimp only [w]; rw [hw_eq]; have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1; linarith
    have hgerm_eq : (h o).attachingBoundary.chart w_pol =
        r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) := by
      rw [hδg_eq o hηc0 (hηc_germ o) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt o])
        (hsgnOf x) hTWn_norm hTWn_snd p hge, hOutChart_eq o]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith, by linarith,
      by dsimp [w]; rw [hw_eq]; exact hout.1, by dsimp [w]; rw [hw_eq]; exact hout.2.1, fun hlt => ?_⟩
    · dsimp only [t]; rw [hw_eq]
      exact hδpt o.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
    · dsimp only [w]; rw [hw_eq]
      exact p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (hsgnOf x)
        hρtor_rad hu_lo (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt) hv1 o.1.2
  have hCol_in_Osurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      (h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))) ∈ O_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, _, hOs, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact hρOs_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(outOf x).1.1.1, (outOf x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr hOs⟩, rfl⟩
  have hCol_pw_disj : ∀ x₁ x₂ (p₁ p₂ : StandardHandle), x₁ ≠ x₂ →
      1 - η_c / 8 ≤ ‖(p₁.1 : Euc2)‖ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₁)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₁) (TW_n (handleToEuc4 p₁)))) ≠
        Φ ((h (outOf x₂)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) := by
    intro x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
    obtain ⟨heq₁, ht₁, _, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    have h1 := hΦ_inj (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₁ p₁ hge₁))))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    rw [heq₁, heq₂] at h1
    have h1_src : (r.surface.sites.torusInclusion (outOf x₁).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₁).1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩).1
    have h2_src : (r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩).1
    have h2 := e_r.injOn h1_src h2_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h3 := r.surface.sites.torusInclusion_eq (outOf x₁).1.1.2 (outOf x₂).1.1.2
      (puncturedTorus_subset_chart ht₁) (puncturedTorus_subset_chart ht₂) (congrArg Prod.fst h2)
    have hf_ne : (outOf x₁).1.2 ≠ (outOf x₂).1.2 := fun hf =>
      hne' (houtOf_inj (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf)))
    cases hf1 : (outOf x₁).1.2 <;> cases hf2 : (outOf x₂).1.2
    · exact hf_ne (hf1.trans hf2.symm)
    · linarith [hpos₁ hf1, hneg₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · linarith [hneg₁ hf1, hpos₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · exact hf_ne (hf1.trans hf2.symm)
  have hKc_disj_col : ∀ o₁ x₂ (p₂ : StandardHandle), o₁ ≠ outOf x₂ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₂)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) ∉ Φ '' U_c o₁ := by
    intro o₁ x₂ p₂ hne' hge₂ ⟨y, hy, hEq⟩
    have h1 := hΦ_inj (hUbox_W (hUc_sub _ hy))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    obtain ⟨heq₂, ht₂, hside₂, _, _, _, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at h1
    exact hUc0_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hy.1)
  have hEc_disj_col : ∀ o₁ x₂ (p₂ : StandardHandle), 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₂)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) ∉ E_caps o₁ := by
    intro o₁ x₂ p₂ hge₂ hmem
    obtain ⟨heq₂, ht₂, _, hec₂, _, _, _, _, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at hmem
    exact Set.disjoint_left.mp (hEc_disj_tube o₁) hmem
      ⟨_, ⟨(r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _),
        ⟨r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂, mem_closedBall_zero_iff.mpr hec₂⟩, rfl⟩, rfl⟩
  have hOpenZone_disj_S : ∀ x (A : Set M),
      (∀ y ∈ A, y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      Disjoint A S.toThickened.thickening := by
    intro x A hA; rw [Set.disjoint_left]; intro y hyA hyS
    rcases hA y hyA with (⟨z, hz, rfl⟩ | hke) | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · exact Set.disjoint_left.mp (hEc_disj_tube (outOf x)) (hEo_sub _ (hKextc_sub _ hke))
        (image_mono (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))) (hS_tube hyS))
    · obtain ⟨heq, ht, _, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
      rw [heq] at hyS
      have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
        (by rcases x with j | j <;> exact hyS) htube
      have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
  have hOpenZone_disj_otherBody : ∀ x y_idx (A : Set M), x ≠ y_idx →
      (∀ y ∈ A, y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      Disjoint A (SmoothModelGrope4D.bodyCarrier (G_x y_idx)) := by
    intro x y_idx A hxy hA; rw [Set.disjoint_left]; intro y hyA hyB
    rcases hA y hyA with (⟨z₁, hz₁, rfl⟩ | hke) | ⟨p₁, hge₁, _, rfl⟩
    · rcases hGx_body y_idx _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
      · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
    · rcases hGx_body y_idx _ hyB with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
      · exact Set.disjoint_left.mp (hEc_disj_Uc (outOf x) (outOf y_idx) (fun h => hxy (houtOf_inj h)))
          (hEo_sub _ (hKextc_sub _ hke)) ⟨z₂, hKc_sub _ hz₂, rfl⟩
      · exact hEc_disj_col (outOf x) y_idx p₂ hge₂ (hEo_sub _ (hKextc_sub _ hke))
    · rcases hGx_body y_idx _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact hKc_disj_col (outOf y_idx) x p₁ (fun h => Ne.symm hxy (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
      · exact hCol_pw_disj x y_idx p₁ p₂ hxy hge₁ hge₂ hEq
  have hChild_inter_stage : ∀ x,
      SmoothModelGrope4D.bodyCarrier (G_x x) ∩ S.toThickened.thickening = Set.range (bdyOf x).map := by
    intro x
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_x x))
      (by rcases x with j | j; exact S.toThickened.basisA_subset j; exact S.toThickened.basisB_subset j))
    rintro y ⟨hy_b, hy_S⟩
    rcases hGx_body x _ hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
        rw [heq] at hy_S
        have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
          (by rcases x with j | j <;> exact hy_S) htube
        have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, by simpa [TW_n] using hb_match x ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hChild_pw : Pairwise (fun x₁ x₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_x x₁)) (SmoothModelGrope4D.bodyCarrier (G_x x₂))) := by
    intro x₁ x₂ hne'; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases hGx_body x₁ _ hy₁ with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc_pw fun h => hne' (houtOf_inj h)) (hKc_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
      · exact hKc_disj_col (outOf x₁) x₂ p₂ (fun h => hne' (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact hKc_disj_col (outOf x₂) x₁ p₁ (fun h => hne'.symm (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
      · exact hCol_pw_disj x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
  let G_body : SmoothModelGrope4D b (d + 1) :=
    { stage := S
      childA := fun j => G_x (Sum.inl j)
      childB := fun j => G_x (Sum.inr j)
      childA_inter_stage := fun j => hChild_inter_stage (Sum.inl j)
      childB_inter_stage := fun j => hChild_inter_stage (Sum.inr j)
      child_body_pw := by rintro (j₁ | j₁) (j₂ | j₂) hne <;> exact hChild_pw hne
      child_openCaps_disj_body := by
        rintro (j | j)
        · exact Disjoint.union_right (Disjoint.union_right (hOpenZone_disj_S (Sum.inl j) _ (hGx_open (Sum.inl j)))
            (disjoint_iUnion_right.mpr fun k => by
              by_cases hEq : j = k
              · subst hEq; exact p1bStep3_grope_openCaps_disj_body (G_x (Sum.inl j))
              · exact hOpenZone_disj_otherBody (Sum.inl j) (Sum.inl k) _ (fun h => hEq (Sum.inl.inj h)) (hGx_open (Sum.inl j))))
            (disjoint_iUnion_right.mpr fun k =>
              hOpenZone_disj_otherBody (Sum.inl j) (Sum.inr k) _ (by simp) (hGx_open (Sum.inl j)))
        · exact Disjoint.union_right (Disjoint.union_right (hOpenZone_disj_S (Sum.inr j) _ (hGx_open (Sum.inr j)))
            (disjoint_iUnion_right.mpr fun k =>
              hOpenZone_disj_otherBody (Sum.inr j) (Sum.inl k) _ (by simp) (hGx_open (Sum.inr j))))
            (disjoint_iUnion_right.mpr fun k => by
              by_cases hEq : j = k
              · subst hEq; exact p1bStep3_grope_openCaps_disj_body (G_x (Sum.inr j))
              · exact hOpenZone_disj_otherBody (Sum.inr j) (Sum.inr k) _ (fun h => hEq (Sum.inr.inj h)) (hGx_open (Sum.inr j))) }
  have hS_zone_K : ∀ y ∈ S.toThickened.thickening, y ∈ Φ '' K_body ∨
      ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ (r.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p)))) := by
    intro y hy
    rcases hS_twoZone y hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
    · exact Or.inl ⟨_, Or.inl (subset_closure (hρOs_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩)), rfl⟩
    · exact Or.inr hcol
  have hGx_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body := by
    rintro x y (⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩)
    · exact ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  refine ⟨G_body, η_col, hηcol0, hηcol_le, hS_col, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_open (Sum.inl j) y hj with (hK | hE) | ⟨p, hge, _, hEq⟩
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hE⟩)
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr ⟨p, hge, hEq⟩))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_open (Sum.inr j) y hj with (hK | hE) | ⟨p, hge, _, hEq⟩
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hE⟩)
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr ⟨p, hge, hEq⟩))
  · -- Rotated-shifted grope factory on `G_cut := (G_body.shrinkOuterCollar hc0 hc).1` avoiding `Z_avoid`!
    intro c hc0 hc β ρ_s hβ0 hβ hρs0 hρs
    have hβ_pos : 0 < |β| := abs_pos.mpr hβ0
    have hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    have hβ16 : |β| ≤ 1 / 16 := hβ200.trans (by norm_num)
    have hρs4 : ρ_s ≤ |Real.sin β| / 4 := by linarith [abs_nonneg (Real.sin β)]
    have hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hβ16 hρs4
    obtain ⟨hβA0, hβA, hρA⟩ := fplus_arcsin_eight_shift hβ_pos hβ hρs4
    have hβB0 : 0 < |-Real.arcsin (8 * β)| := by rwa [abs_neg]
    have hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    have hρB : ρ_s ≤ |Real.sin (-Real.arcsin (8 * β))| / 4 := by rwa [Real.sin_neg, abs_neg]
    let G_cut := (G_body.shrinkOuterCollar hc0 hc).1
    obtain ⟨hScut_base_rel, hScut_tor_eq, hScut_sub_S⟩ := p1bStep3_shrinkOuterCollar_stage_props G_body hc0 hc
    let S_rot' := G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32
    have hSrot'_sub_S : S_rot'.toThickened.thickening ⊆ S.toThickened.thickening :=
      (G_cut.stage.rotNegPiDivTwo.subStage_thickening_subset hβ200 hρs0 hρ32).trans hScut_sub_S
    have hShA_ex : ∀ j : Fin G_cut.stage.toThickened.genus,
        ∃ GA : SmoothModelGrope4D (S_rot'.toThickened.basisA j) d,
          SmoothModelGrope4D.bodyCarrier GA =
            SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1 ∧
          SmoothModelGrope4D.capsCarrier GA ⊆
            Φ '' K_c (outOf (Sum.inl j)) ∪ E_caps (outOf (Sum.inl j)) ∪
            (Φ '' ((h (outOf (Sum.inl j))).attachingBoundary.chart ''
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf (Sum.inl j)) ''
                (TW_n '' (handleToEuc4 '' {p : StandardHandle | 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖}))))) ∧
          SmoothModelGrope4D.openCapsCarrier GA ⊆
            Φ '' K_c (outOf (Sum.inl j)) ∪ K_ext_c (outOf (Sum.inl j)) ∪
            (Φ '' ((h (outOf (Sum.inl j))).attachingBoundary.chart ''
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf (Sum.inl j)) ''
                (TW_n '' (handleToEuc4 '' {p : StandardHandle | 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}))))) ∧
          Disjoint GA.carrier Z_avoid ∧
          Disjoint (SmoothModelGrope4D.openCapsCarrier GA) (SmoothModelGrope4D.bodyCarrier (G_x (Sum.inl j))) :=
      fun j => hGx_sh (Sum.inl j) hβA0 hβA hρs0 hρA
    have hShB_ex : ∀ j : Fin G_cut.stage.toThickened.genus,
        ∃ GB : SmoothModelGrope4D (S_rot'.toThickened.basisB j) d,
          SmoothModelGrope4D.bodyCarrier GB =
            SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1 ∧
          SmoothModelGrope4D.capsCarrier GB ⊆
            Φ '' K_c (outOf (Sum.inr j)) ∪ E_caps (outOf (Sum.inr j)) ∪
            (Φ '' ((h (outOf (Sum.inr j))).attachingBoundary.chart ''
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf (Sum.inr j)) ''
                (TW_n '' (handleToEuc4 '' {p : StandardHandle | 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖}))))) ∧
          SmoothModelGrope4D.openCapsCarrier GB ⊆
            Φ '' K_c (outOf (Sum.inr j)) ∪ K_ext_c (outOf (Sum.inr j)) ∪
            (Φ '' ((h (outOf (Sum.inr j))).attachingBoundary.chart ''
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf (Sum.inr j)) ''
                (TW_n '' (handleToEuc4 '' {p : StandardHandle | 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}))))) ∧
          Disjoint GB.carrier Z_avoid ∧
          Disjoint (SmoothModelGrope4D.openCapsCarrier GB) (SmoothModelGrope4D.bodyCarrier (G_x (Sum.inr j))) :=
      fun j => hGx_sh (Sum.inr j) hβB0 hβB hρs0 hρB
    choose GA hGA_body hGA_caps hGA_open hGA_Z hGA_oc_body using hShA_ex
    choose GB hGB_body hGB_caps hGB_open hGB_Z hGB_oc_body using hShB_ex
    let G_sub0 := (G_cut.rotNegPiDivTwo.subGrope hβ hρs0 hρ32).1
    have hOpenZone_sh : ∀ x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus,
        ∀ y ∈ Sum.elim (fun j => SmoothModelGrope4D.openCapsCarrier (GA j))
                       (fun j => SmoothModelGrope4D.openCapsCarrier (GB j)) x,
          y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
          ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
            y = Φ ((h (outOf x)).attachingBoundary.chart
              (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro (j | j) y hy
      · rcases hGA_open j hy with h1 | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, ⟨hge, hlt⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p, hge, hlt, rfl⟩
      · rcases hGB_open j hy with h1 | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, ⟨hge, hlt⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p, hge, hlt, rfl⟩
    let G_sh0 : SmoothModelGrope4D ((p1bStep3_gropeBdry G_cut).rotNegPiDivTwo.subDisc hβ16 hρs0 hρ32) (d + 1) :=
      { stage := S_rot'
        childA := GA
        childB := GB
        childA_inter_stage := fun j => by
          change SmoothModelGrope4D.bodyCarrier (GA j) ∩ S_rot'.toThickened.thickening = _
          rw [hGA_body j]; exact G_sub0.childA_inter_stage j
        childB_inter_stage := fun j => by
          change SmoothModelGrope4D.bodyCarrier (GB j) ∩ S_rot'.toThickened.thickening = _
          rw [hGB_body j]; exact G_sub0.childB_inter_stage j
        child_body_pw := fun x y hxy => by
          have h1 := G_sub0.child_body_pw hxy
          have hEq_s : ∀ z, Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (GA j))
              (fun j => SmoothModelGrope4D.bodyCarrier (GB j)) z =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1)
              (fun j => SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1) z := by
            rintro (j | j); exact hGA_body j; exact hGB_body j
          change Disjoint
            (Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (GA j))
              (fun j => SmoothModelGrope4D.bodyCarrier (GB j)) x)
            (Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (GA j))
              (fun j => SmoothModelGrope4D.bodyCarrier (GB j)) y)
          rw [hEq_s x, hEq_s y]; exact h1
        child_openCaps_disj_body := fun x => by
          refine Disjoint.union_right (Disjoint.union_right
            ((hOpenZone_disj_S x _ (hOpenZone_sh x)).mono_right hSrot'_sub_S)
            (disjoint_iUnion_right.mpr fun k => by
              change Disjoint _ (SmoothModelGrope4D.bodyCarrier (GA k))
              by_cases hEq : x = Sum.inl k
              · subst hEq; exact p1bStep3_grope_openCaps_disj_body (GA k)
              · rw [hGA_body k]
                exact (hOpenZone_disj_otherBody x (Sum.inl k) _ hEq (hOpenZone_sh x)).mono_right
                  ((G_x (Sum.inl k)).subGrope hβA hρs0 hρ32).2.1))
            (disjoint_iUnion_right.mpr fun k => by
              change Disjoint _ (SmoothModelGrope4D.bodyCarrier (GB k))
              by_cases hEq : x = Sum.inr k
              · subst hEq; exact p1bStep3_grope_openCaps_disj_body (GB k)
              · rw [hGB_body k]
                exact (hOpenZone_disj_otherBody x (Sum.inr k) _ hEq (hOpenZone_sh x)).mono_right
                  ((G_x (Sum.inr k)).subGrope hβB hρs0 hρ32).2.1) }
    -- Prove `Disjoint S_rot'.toThickened.thickening (Φ '' (Tower.attach r h).support)` and `Disjoint S_rot'.thickening Z_avoid`:
    have hScut_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase G_cut.stage.toThickened.genus G_cut.stage.genus_pos →
        ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ r.surface.sites.planeChartSource ∧
          let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
          q.1 ∈ r.surface.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
          G_cut.stage.baseMap (handleToEuc4 p) = Φ (r.surface.chart (r.surface.sites.thickenedBase q)) := by
      intro p hp
      obtain ⟨q_h, hq_pb, hq_snd, hbase_eq⟩ := hScut_base_rel p hp
      obtain ⟨u', hu'_src, hq_pd, hq_n, hEq⟩ := hS_base q_h hq_pb
      refine ⟨u', hu'_src, ?_, ?_, ?_⟩
      · rwa [← hq_snd]
      · rwa [← hq_snd]
      · rw [hbase_eq, hEq, hq_snd]
    have hScut_tor : ∀ (j : Fin G_cut.stage.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
        ∃ (s_t : r.surface.sites.sites) (t : twoTorus), t ∈ puncturedTorus ∧
          let v := torusThickInvV z
          let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
          ‖w‖ ≤ ρ_base / 4 ∧
          G_cut.stage.torusMap j z = Φ (r.surface.chart (r.surface.sites.torusInclusion s_t.1 t, w)) := fun j z hz => by
      obtain ⟨s_t, t, ht, hw, hEq⟩ := hS_tor j z hz
      exact ⟨s_t, t, ht, hw, (hScut_tor_eq j z).trans hEq⟩
    have hScut_rot_disj_r : Disjoint S_rot'.toThickened.thickening (Φ '' r.surface.image) :=
      p1bStep3A_rotSubStage_disj_oaiImage r.surface hWo hΦ_inj hr_W he_eq hsurf_sub htube_sub
        G_cut.stage hη0 hδ0 hρ0 (by linarith) hΛ0 hΛ2 hsgn hTW_norm hTW_snd hScut_base hScut_tor
        hβ0 hβ200 hρs0 hρs
    have hScut_rot_disj_ex : ∀ (p_s : ScaledDisk) (_hp : p_s ∈ r.surface.sites.sites) (f : TorusFactor) (z_c : ℂ),
        1 - ρ_tube < ‖z_c‖ → ‖z_c‖ ≤ 1 →
        Φ (r.surface.chart (r.surface.sites.outletChart p_s f 1 (z_c, 0))) ∉ S_rot'.toThickened.thickening := by
      intro p_s hp_s f z_c hzc_lo hzc_hi hyS
      rw [fplus_outletChart_zero_eq] at hyS
      have hpt_c := axes_subset_puncturedTorus (coordinateCircle_axes f (radialDirection z_c))
      have hwn_c : ‖toComplex (f.signedDistance (1 - ‖z_c‖)) 0‖ < ρ_tube := by
        rw [fplus_signedDistance_norm hzc_hi]; linarith
      have hsrc_c : (r.surface.sites.torusInclusion p_s (f.coordinateCircle (radialDirection z_c)),
          toComplex (f.signedDistance (1 - ‖z_c‖)) 0) ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
        htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface hp_s _ hpt_c), mem_ball_zero_iff.mpr hwn_c⟩
      rw [S_rot'.thickening_eq] at hyS
      rcases hyS with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyTor
      · let v_strip : Euc2 := normalStripBlendMap β ρ_s p.1.1 p.2.1
        let v_rot_val : Euc2 := (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v_strip)))).2
        have hv_rot_norm : ‖v_rot_val‖ = ‖v_strip‖ := by dsimp [v_rot_val, collarRotMap]; simp [norm_rotAngle2D]
        let v' : ClosedD2 := ⟨v_rot_val, mem_closedBall_zero_iff.mpr (hv_rot_norm ▸
          normalStripBlendMap_maps_closedD2 hβ16 hρs0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
        obtain ⟨u', -, hq_pd, hq_n, hbase_eq⟩ := hScut_base (p.1, v') hp
        have harg : collarRotMap (-(Real.pi / 2)) (baseStripMap4D β ρ_s (handleToEuc4 p)) = handleToEuc4 (p.1, v') := by
          simp [baseStripMap4D, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v', v_rot_val, v_strip]
        change G_cut.stage.baseMap (collarRotMap (-(Real.pi / 2)) (baseStripMap4D β ρ_s (handleToEuc4 p))) = _ at hEq
        rw [harg, hbase_eq] at hEq
        set q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', v')))
        have hsrc_q : r.surface.sites.thickenedBase q ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
          htube_sub ⟨hsurf_sub (r.surface.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩
        have hch := hΦ_inj hsrc_q.2 hsrc_c.2 hEq
        have hpair := e_r.injOn hsrc_q.1 hsrc_c.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
        exact fplus_planeInclusion_ne_coordinateCircle hp_s hq_pd f (radialDirection z_c) (congrArg Prod.fst hpair)
      · have hdisj := p1bStep3A_subStage_disj_zeroImSlice r.surface hWo hΦ_inj hr_W he_eq hsurf_sub htube_sub
          G_cut.stage hη0 hδ0 hρ0 (by linarith) hΛ0 hΛ2 hsgn hTW_norm hTW_snd hScut_base hScut_tor
          hβ0 hβ200 hρs0 hρs
        dsimp only at hdisj
        have hsub : S_rot'.torusMap = (G_cut.stage.subStage hβ200 hρs0 hρ32).torusMap := rfl
        exact Set.disjoint_left.mp hdisj
          (by rw [(G_cut.stage.subStage hβ200 hρs0 hρ32).thickening_eq]; exact Or.inr (hsub ▸ hyTor))
          ⟨_, ⟨(_, toComplex (f.signedDistance (1 - ‖z_c‖)) 0),
            ⟨hsurf_sub (r.surface.sites.torus_mem_surface hp_s _ hpt_c), hwn_c, rfl⟩, rfl⟩, rfl⟩
    have hS_disj_Kho : ∀ o, Disjoint S.toThickened.thickening (Φ '' K_ho o) := by
      intro o; rw [Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
      rcases hS_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_ho o)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sho_lt o])))
      exact Set.disjoint_left.mp (hSep_ho o) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hUc_int o (hKho_int o hz)))) hz'W hEq.symm) ▸ hsub hz')
    have hSrot'_disj_supp : Disjoint S_rot'.toThickened.thickening (Φ '' (Tower.attach r h).support) := by
      have hsup_eq : Φ '' (Tower.attach r h).support = Φ '' r.surface.image ∪ ⋃ o : r.Outlet, Φ '' (h o).support := by
        change Φ '' (r.support ∪ ⋃ o, (h o).support) = _; rw [hr_supp_eq, image_union, image_iUnion]
      rw [hsup_eq]
      refine Disjoint.union_right hScut_rot_disj_r (disjoint_iUnion_right.mpr fun o => ?_)
      rw [Set.disjoint_left]; rintro y hyS ⟨zb, hzb, rfl⟩
      rcases hKho_split o zb hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_Kho o) (hSrot'_sub_S hyS) ⟨zb, hzK, rfl⟩
      · have hg0 : (h o).attachingBoundary.chart (zc, 0) =
            r.surface.chart (r.surface.sites.outletChart o.1.1.1 o.1.2 1 (zc, 0)) := by
          rw [hδz_eq o zc (by linarith [min_le_left (δ_z o) (ρ_tube / 2)]) hhi, hOutChart_eq o]; rfl
        rw [hg0] at hyS
        exact hScut_rot_disj_ex o.1.1.1 o.1.1.2 o.1.2 zc (by linarith [min_le_right (δ_z o) (ρ_tube / 2)]) hhi hyS
    have hSrot'_disj_Z : Disjoint S_rot'.toThickened.thickening Z_avoid := by
      rw [Set.disjoint_left]; intro y hyS hyZ
      have hth_eq := S_rot'.thickening_eq
      rw [hth_eq] at hyS
      rcases hyS with hbase | htor
      · rcases hbase with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        let v_strip : Euc2 := normalStripBlendMap β ρ_s p.1.1 p.2.1
        have hv_strip_ne : v_strip 1 ≠ 0 :=
          fplus_normalStripBlend_y_ne_zero hβ_pos hβ16 hρs0 hρs4 (mem_closedBall_zero_iff.mp p.2.2)
        let v_rot_val : Euc2 := (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v_strip)))).2
        have hv_rot_norm : ‖v_rot_val‖ = ‖v_strip‖ := by dsimp [v_rot_val, collarRotMap]; simp [norm_rotAngle2D]
        have hv_rot_ne : v_rot_val ≠ 0 := by
          intro h0
          have h1 : ‖v_strip‖ = 0 := by rw [← hv_rot_norm, h0, norm_zero]
          have h2 : v_strip = 0 := norm_eq_zero.mp h1
          exact hv_strip_ne (by rw [h2]; rfl)
        let v' : ClosedD2 := ⟨v_rot_val, mem_closedBall_zero_iff.mpr (hv_rot_norm ▸
          normalStripBlendMap_maps_closedD2 hβ16 hρs0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
        obtain ⟨u', -, hq_pd, hq_n, hbase_eq⟩ := hScut_base (p.1, v') hp
        have harg : collarRotMap (-(Real.pi / 2)) (baseStripMap4D β ρ_s (handleToEuc4 p)) = handleToEuc4 (p.1, v') := by
          simp [baseStripMap4D, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v', v_rot_val, v_strip]
        have hy_w : S_rot'.baseMap (handleToEuc4 p) =
            Φ (r.surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', v'))))) := by
          change G_cut.stage.baseMap (collarRotMap (-(Real.pi / 2)) (baseStripMap4D β ρ_s (handleToEuc4 p))) = _
          rw [harg, hbase_eq, r.surface.attachingBoundary_eq]; rfl
        set q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', v')))
        by_cases hle : ‖(u' : Euc2)‖ ≤ 1 - η / 2
        · have hTW_eq : TW (handleToEuc4 (u', v')) = handleToEuc4 (u', v') :=
            hTW_id _ (by simpa [handleToEuc4] using hle)
          have hq_pol : q = p1bStep3_polarCollarMap η ρ_base sgn (handleToEuc4 (u', v')) := by
            dsimp only [q]; rw [hTW_eq]
            exact p1bStep3A_extPolarCollarMap_eq_polar (by simpa [handleToEuc4] using le_trans hle (by linarith))
          have hpol_in := p1bStep3_polarCollarMap_eq_inner (η := η) (ρ := ρ_base) (sgn := sgn)
            (z := handleToEuc4 (u', v')) (by simpa [handleToEuc4] using hle)
          have hq1_le : ‖q.1‖ ≤ 1 - η / 8 := by
            rw [hq_pol, hpol_in]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, euc2ToComplex_A9.norm_map]; linarith
          have hy_U : S_rot'.baseMap (handleToEuc4 p) ∈ Φ '' U_box := by
            rw [hy_w, r.surface.attachingBoundary_eq]
            exact mem_image_of_mem Φ (hOsurf_cl_sub (subset_closure (hρOs_sub
              ⟨(r.surface.sites.planeInclusion q.1, q.2),
                ⟨Or.inl ⟨q.1, ⟨hq_pd, mem_closedBall_zero_iff.mpr hq1_le⟩, rfl⟩,
                  mem_closedBall_zero_iff.mpr (hq_n.trans (by linarith))⟩, rfl⟩)))
          exact Set.disjoint_left.mp hSrot'_disj_supp
            (hth_eq ▸ Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩) (hZ_in_U ⟨hyZ, hy_U⟩)
        · push Not at hle
          have hbd := p1bStep3_extPolarCollarMap_strict_outer_bounds hη0 hη1 hδ0 hδ_η hρ0 hρ_δ8 hΛ0 hΛ2 hsgn
            (z := TW (handleToEuc4 (u', v')))
            (by rw [hTW_norm]; simpa [handleToEuc4] using hle)
            (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp u'.2)
            (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp v'.2)
          have hq2_ne : q.2 ≠ 0 := hbd.2.2.2 (by rw [hTW_snd]; simpa [handleToEuc4, v'] using hv_rot_ne)
          rw [hy_w] at hyZ
          exact hZ_strict q (by linarith [hbd.1]) hbd.2.1 (by linarith [hbd.2.2.1]) hq2_ne hyZ
      · rcases mem_iUnion.mp htor with ⟨j, hj⟩
        have hj' : y ∈ S.torusMap j '' modelPuncturedTorus4D := by
          change y ∈ (G_cut.stage.torusMap j ∘ torusStripMap β ρ_s) '' modelPuncturedTorus4D at hj
          rw [Set.image_comp] at hj
          have hEqj : G_cut.stage.torusMap j = S.torusMap j := funext (hScut_tor_eq j)
          rw [hEqj] at hj
          exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hβ16 hρs0 hρ32) hj
        rcases hj' with ⟨z_t, hz_t, rfl⟩
        obtain ⟨s_t, t, ht_pt, hw_le, hEq_t⟩ := hS_tor j z_t hz_t
        have hy_U : S.torusMap j z_t ∈ Φ '' U_box := by
          rw [hEq_t]
          exact mem_image_of_mem Φ (hOsurf_cl_sub (subset_closure (hρOs_sub
            ⟨(r.surface.sites.torusInclusion s_t.1 t, _),
              ⟨Or.inr (mem_iUnion₂.mpr ⟨s_t.1, s_t.2, ⟨t, ht_pt, rfl⟩⟩),
                mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩)))
        exact Set.disjoint_left.mp hSrot'_disj_supp (hth_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, hj⟩)) (hZ_in_U ⟨hyZ, hy_U⟩)
    let hEqB := (p1bStep3_gropeBdry G_cut).rotNegPiDivTwo_subDisc_eq_subDiscRot hβ16 hρs0 hρ32
    let G_sh : SmoothModelGrope4D ((p1bStep3_gropeBdry G_cut).subDiscRot hβ16 hρs0 hρ32) (d + 1) := hEqB ▸ G_sh0
    refine ⟨G_sh, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [G_sh]
      rw [eqRec_smoothModelGrope4D_bodyCarrier]
      unfold SmoothModelGrope4D.subGropeRot
      dsimp only
      rw [eqRec_smoothModelGrope4D_bodyCarrier]
      change S_rot'.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (GA j)) ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (GB j)) =
        S_rot'.toThickened.thickening ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1) ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1)
      simp only [hGA_body, hGB_body]; rfl
    · dsimp only [G_sh]
      rw [eqRec_smoothModelGrope4D_capsCarrier]
      rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        rcases hGA_caps j hj with (hK | hE) | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
        · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hE⟩)
        · exact Or.inl (hGx_in_K (Sum.inl j) _ (Or.inr ⟨p, hge, rfl⟩))
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        rcases hGB_caps j hj with (hK | hE) | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
        · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hE⟩)
        · exact Or.inl (hGx_in_K (Sum.inr j) _ (Or.inr ⟨p, hge, rfl⟩))
    · dsimp only [G_sh]
      rw [eqRec_smoothModelGrope4D_openCapsCarrier]
      rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        rcases hOpenZone_sh (Sum.inl j) y hj with (hK | hE) | ⟨p, hge, _, hEq⟩
        · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
        · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hE⟩)
        · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr ⟨p, hge, hEq⟩))
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        rcases hOpenZone_sh (Sum.inr j) y hj with (hK | hE) | ⟨p, hge, _, hEq⟩
        · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
        · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hE⟩)
        · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr ⟨p, hge, hEq⟩))
    · dsimp only [G_sh]
      unfold SmoothModelGrope4D.carrier
      rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
      have hcar_sub : G_sh0.bodyCarrier ∪ G_sh0.capsCarrier ⊆ S_rot'.toThickened.thickening ∪
          (⋃ j, SmoothModelGrope4D.carrier (GA j)) ∪ (⋃ j, SmoothModelGrope4D.carrier (GB j)) := by
        rintro y (((h1 | h2) | h3) | (h4 | h5))
        · exact Or.inl (Or.inl h1)
        · rcases mem_iUnion.mp h2 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
        · rcases mem_iUnion.mp h3 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
        · rcases mem_iUnion.mp h4 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
        · rcases mem_iUnion.mp h5 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
      exact Disjoint.mono_left hcar_sub (Disjoint.union_left
        (Disjoint.union_left hSrot'_disj_Z (disjoint_iUnion_left.mpr hGA_Z))
        (disjoint_iUnion_left.mpr hGB_Z))
    · dsimp only [G_sh]
      rw [eqRec_smoothModelGrope4D_openCapsCarrier]
      refine Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => Disjoint.union_right (Disjoint.union_right
          (hOpenZone_disj_S (Sum.inl j) _ (hOpenZone_sh (Sum.inl j)))
          (disjoint_iUnion_right.mpr fun k => by
            by_cases hEq : j = k
            · subst hEq; exact hGA_oc_body j
            · exact hOpenZone_disj_otherBody (Sum.inl j) (Sum.inl k) _ (fun h => hEq (Sum.inl.inj h)) (hOpenZone_sh (Sum.inl j))))
          (disjoint_iUnion_right.mpr fun k =>
            hOpenZone_disj_otherBody (Sum.inl j) (Sum.inr k) _ (by simp) (hOpenZone_sh (Sum.inl j))))
        (disjoint_iUnion_left.mpr fun j => Disjoint.union_right (Disjoint.union_right
          (hOpenZone_disj_S (Sum.inr j) _ (hOpenZone_sh (Sum.inr j)))
          (disjoint_iUnion_right.mpr fun k =>
            hOpenZone_disj_otherBody (Sum.inr j) (Sum.inl k) _ (by simp) (hOpenZone_sh (Sum.inr j))))
          (disjoint_iUnion_right.mpr fun k => by
            by_cases hEq : j = k
            · subst hEq; exact hGB_oc_body j
            · exact hOpenZone_disj_otherBody (Sum.inr j) (Sum.inr k) _ (fun h => hEq (Sum.inr.inj h)) (hOpenZone_sh (Sum.inr j))))

end ShiftedOuterExtCollarStep

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_extPolarCollarMap_strict_outer_bounds
#print axioms Poincare4DModern.Core.p1bStep3_shiftedOuter_child_hZ_collar
#print axioms Poincare4DModern.Core.p1bStep3_shiftedOuter_tower_step
#print axioms Poincare4DModern.Core.p1bStep3_shiftedOuter_extCollar_step
