import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExteriorHit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 3c): Master Kept-Body Exterior `T_minus` Builder
(`OAI_SwarmP1BDirect_Step1_ExteriorMaster4D`)

Combines `exists_exterior_puncturedSphereLikeGrope`, `step1_build_kept_GA`,
`extLinkAnn_subShift_unique_hit`, and `step1_extLinkAnn_transverse_extBasisB` into the single
master builder `step1_exterior_TMinus_with_kept_GA`, producing `(G_kept, T_ext, D_ext)` completely
disjoint from `S`, `S_B`, `K`, and `A_avoid`, with exact unique 4D-transverse hits of EVERY
normal-shifted meridian disc `s ∈ [-1/8, 1/8]` against `S_B.toThickened.coreSurface`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

section ExteriorTMinusWithKeptGA

private lemma step1_norm_zero_s_le_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
  nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]

private lemma step1_extAffMerid_ann_bounds (p : StandardHandle) :
    1 / 2 ≤ ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).1‖ ∧
    ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).1‖ ≤ 3 / 2 ∧
    ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).2‖ ≤ 1 := by
  simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hfx : ‖flipV2 (p.1 : Euc2)‖ = ‖(p.1 : Euc2)‖ := by
    have hsq : ‖flipV2 (p.1 : Euc2)‖ ^ 2 = ‖(p.1 : Euc2)‖ ^ 2 := by
      rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [flipV2]
    nlinarith [norm_nonneg (flipV2 (p.1 : Euc2)), norm_nonneg (p.1 : Euc2)]
  have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  refine ⟨?_, ?_, mem_closedBall_zero_iff.mp p.2.2⟩
  · have h := norm_sub_norm_le torusAntiE0 ((-(1 / 4 : ℝ)) • flipV2 (p.1 : Euc2))
    have hsub : torusAntiE0 - (-(1 / 4 : ℝ)) • flipV2 (p.1 : Euc2) =
        torusAntiE0 + (1 / 4 : ℝ) • flipV2 (p.1 : Euc2) := by
      ext i; fin_cases i <;> simp
    rw [hsub, norm_torusAntiE0, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num), hfx] at h
    linarith
  · calc ‖torusAntiE0 + (1 / 4 : ℝ) • flipV2 (p.1 : Euc2)‖
        ≤ ‖torusAntiE0‖ + ‖(1 / 4 : ℝ) • flipV2 (p.1 : Euc2)‖ := norm_add_le _ _
      _ = 1 + (1 / 4 : ℝ) * ‖(p.1 : Euc2)‖ := by
          rw [norm_torusAntiE0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hfx]
      _ ≤ 3 / 2 := by linarith

private lemma step1_extLinkAnn_extAffMerid_invV_lt
    {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (q : StandardHandle) :
    ‖torusThickInvV (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 q)))‖ < 1 + ε := by
  have hb := step1_extAffMerid_ann_bounds q
  have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ32 hb.1 hb.2.1 hb.2.2
  rw [extLinkingAnnulus4D, (extRadShift4D_torusInv hε0 hε8 hm.1).2.2.2.2]
  have hq1 : 3 / 4 ≤ ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 q))).1‖ ∧
      ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 q))).1‖ ≤ 5 / 4 := by
    simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hfx : ‖(1 / 4 : ℝ) • flipV2 q.1.1‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV2]
      nlinarith only [mem_closedBall_zero_iff.mp q.1.2]
    constructor
    · have := norm_sub_norm_le torusAntiE0 (-((1 / 4 : ℝ) • flipV2 q.1.1))
      rw [sub_neg_eq_add, norm_torusAntiE0, norm_neg] at this; linarith
    · calc _ ≤ ‖torusAntiE0‖ + ‖(1 / 4 : ℝ) • flipV2 q.1.1‖ := norm_add_le _ _
        _ ≤ 5 / 4 := by rw [norm_torusAntiE0]; linarith
  let z := extAffMerid (handleToEuc4 q)
  let s : ℝ := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)
  have hs_bd : -1 / 2 ≤ s ∧ s ≤ 1 / 2 := ⟨by dsimp [s]; linarith only [hq1.1], by dsimp [s]; linarith only [hq1.2]⟩
  have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hb.2.2
  have h1ms : 3 / 4 ≤ 1 - s ^ 2 := by nlinarith only [hs_bd.1, hs_bd.2]
  have h1ms1 : 1 - s ^ 2 ≤ 1 := by nlinarith only [sq_nonneg s]
  have hfac : 63 / 64 ≤ 1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1 ∧
      1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1 ≤ 65 / 64 := by
    constructor <;> nlinarith only [(abs_le.mp hv1).1, (abs_le.mp hv1).2, hρ0, hρ32]
  have hrad_pos : 0 < rad := by dsimp only [rad]; nlinarith only [h1ms, h1ms1, hfac.1, hfac.2]
  have hrad_lt1 : rad < 1 := by dsimp only [rad]; nlinarith only [h1ms, hfac.1]
  have hru_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hq1.1]
  have hθ1 : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos, inv_mul_cancel₀ hru_pos.ne']
  have hφ1 : ‖rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0‖ = rad := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hinv := torusThickMap_wide_inv_ext hθ1 hφ1 (by rw [hv_norm]; linarith only [hrad_lt1])
  have hM_eq : modelLinkingAnnulus4D α ρ z =
      torusThickMap (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
        (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0)
        (rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0) := rfl
  have hrad_lt : ‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖ < 1 := by
    rw [hM_eq, hinv.2.2.2, hv_norm]; exact hrad_lt1
  nlinarith only [hε0, hrad_lt]

set_option maxHeartbeats 800000 in
/-- Master kept-body exterior `T_minus` builder on a standardized `(G_A, S_B)` handle `(S, j)`:
simultaneously constructs `G_kept`, `T_ext`, `D_ext` with complete disjointness from `S`, `S_B`,
`K`, `A_avoid`, and exact unique 4D-transverse hits of EVERY normal shift `s ∈ [-1/8, 1/8]`
(including `D_ext` and all iterated `subCap` parallel copies!) against `S_B.toThickened.coreSurface`. -/
theorem step1_exterior_TMinus_with_kept_GA
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (G_A : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1))
    (S_B : SmoothModelSurfaceStage4D (S.toThickened.basisB j))
    {δ_A Λ_A δ_B Λ_B : ℝ}
    (hδA0 : 0 < δ_A) (hδA8 : δ_A ≤ 1 / 8) (hΛA0 : 0 < Λ_A) (hΛA2 : Λ_A ≤ 1 / 2)
    (hδB0 : 0 < δ_B) (_hδB8 : δ_B ≤ 1 / 8) (hΛB0 : 0 < Λ_B) (hΛB2 : Λ_B ≤ 1 / 2)
    (hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p))))
    (hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p))))
    (hGA_inter_S : SmoothModelGrope4D.bodyCarrier G_A ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisA j).map)
    (hSB_inter_S : S_B.toThickened.thickening ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisB j).map)
    (hGA_disj_SB : Disjoint (SmoothModelGrope4D.bodyCarrier G_A) S_B.toThickened.thickening)
    (hGA_openCaps_disj : Disjoint (SmoothModelGrope4D.openCapsCarrier G_A)
      (S.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier G_A))
    {ε_max α ρ : ℝ} (hεmax : 0 < ε_max)
    (hα0 : 0 < α) (hα : α ≤ gropeShiftBound (a + 1))
    (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (hVamb_openCaps : Disjoint V_amb (SmoothModelGrope4D.openCapsCarrier G_A))
    (A_avoid : Set M) (hA_closed : IsClosed A_avoid)
    (hA_disj_tor : Disjoint A_avoid (S.torusMap j '' modelPuncturedTorus4D)) :
    ∃ (ε δ_B' : ℝ) (b_ext : FramedDiskBoundary M K)
      (G_kept : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1))
      (T_ext : SmoothModelGrope4D b_ext (a + 1))
      (D_ext : SmoothCap4D b_ext),
      0 < ε ∧ ε ≤ ε_max ∧ ε ≤ 1 / 8 ∧ 0 < δ_B' ∧ δ_B' ≤ δ_B / 4 ∧ ε / Λ_B ≤ δ_B' / 2 ∧
      SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A ∧
      SmoothModelGrope4D.capsCarrier G_kept ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier G_kept ⊆ SmoothModelGrope4D.openCapsCarrier G_A ∧
      SmoothModelGrope4D.bodyCarrier T_ext ⊆ SmoothModelGrope4D.bodyCarrier G_A ∪ (V_amb \ (S.toThickened.thickening ∪ A_avoid)) ∧
      SmoothModelGrope4D.capsCarrier T_ext ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier T_ext ⊆ SmoothModelGrope4D.openCapsCarrier G_A ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S.toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S_B.toThickened.thickening ∧
      SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map ∧
      Set.InjOn D_ext.disc.framing Set.univ ∧
      Set.range D_ext.disc.framing ⊆ V_amb \ (S.toThickened.thickening ∪ A_avoid) ∧
      Disjoint (Set.range D_ext.disc.framing) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      Disjoint (Set.range D_ext.disc.framing)
        (S_B.baseMap '' (handleToEuc4 '' (puncturedDiscBase S_B.toThickened.genus S_B.genus_pos ∩
          {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_B'})) ∪
          ⋃ l : Fin S_B.toThickened.genus, S_B.torusMap l '' modelPuncturedTorus4D) ∧
      (∀ p : StandardHandle,
        D_ext.disc.framing p = S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p)))) ∧
      (∀ (s : ℝ) (hs : |s| ≤ 1 / 8),
        let u_h := extMeridHitPt ε Λ_B ρ s
        let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (step1_norm_zero_s_le_one hs)⟩
        1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
        D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
          S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
        (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
          D_ext.disc.framing (x, v_s) = y →
          x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
        IsManifoldTransverseAt 4
          (fun x : Euc2 => S.torusMap j (extLinkingAnnulus4D ε α ρ
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h) := by
  classical
  have hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  have hαabs16 : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα16
  have hρ4 : ρ ≤ Real.sin α / 4 := by
    have : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.two_le_pi])
    linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  -- Step 1: Common injectivity domain `W_B ⊇ thickening r_B modelPuncturedTorus4D` for `S.torusMap j`.
  obtain ⟨W_B, _, hWB_open, htor_WB, hWB_dom, hWB_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) step1_isCompact_modelPuncturedTorus4D
      (S.torus_subset_dom j) (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  obtain ⟨r_B, hrB_pos, hrB_sub⟩ :=
    step1_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open hWB_open htor_WB
  let δ_B' : ℝ := min (δ_B / 4) (min (1 / 32) (2 * r_B / Λ_B))
  have hδB'_pos : 0 < δ_B' := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδB'_4 : δ_B' ≤ δ_B / 4 := min_le_left _ _
  have hδB'_32 : δ_B' ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδB'_rB : Λ_B * δ_B' ≤ 2 * r_B := by
    have h1 : δ_B' ≤ 2 * r_B / Λ_B := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ hΛB0).mp h1; linarith
  -- Compact inner remainder of `S_B` outside `1 - δ_B' < ‖u‖ ≤ 1`, disjoint from `S.torusMap j '' modelPuncturedTorus4D`.
  let gB := S_B.toThickened.genus
  have hgB : 1 ≤ gB := S_B.genus_pos
  let S_B_in : Set M :=
    (S_B.baseMap '' (handleToEuc4 '' (puncturedDiscBase gB hgB ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_B'}))) ∪
    (⋃ l : Fin gB, S_B.torusMap l '' modelPuncturedTorus4D)
  have hSBin_cl : IsClosed S_B_in := by
    have h1 : IsCompact (handleToEuc4 '' (puncturedDiscBase gB hgB ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_B'})) :=
      ((isCompact_puncturedDiscBase gB hgB).inter_right
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    have hc1 : IsCompact (S_B.baseMap '' _) :=
      h1.image_of_continuousOn (S_B.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S_B.base_subset_dom))
    have hc2 : IsCompact (⋃ l : Fin gB, S_B.torusMap l '' modelPuncturedTorus4D) :=
      isCompact_iUnion fun l => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((S_B.contMDiffOn_torusMap l).continuousOn.mono (S_B.torus_subset_dom l))
    exact (hc1.union hc2).isClosed
  have hSBin_disj_tor : Disjoint S_B_in (S.torusMap j '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; intro y hyIn hyT
    have hySB : y ∈ S_B.toThickened.thickening := by
      rw [S_B.thickening_eq]
      rcases hyIn with ⟨_, ⟨p, ⟨hp, -⟩, rfl⟩, rfl⟩ | hy2
      · exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
      · exact Or.inr hy2
    have hyS : y ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hyT⟩)
    have hyB : y ∈ Set.range (S.toThickened.basisB j).map :=
      hSB_inter_S ▸ ⟨hySB, hyS⟩
    rcases hyIn with ⟨_, ⟨p, ⟨hp, hple⟩, rfl⟩, rfl⟩ | hy2
    · rcases hyB with ⟨r_att, hr⟩
      rw [← S_B.agrees_b r_att] at hr
      have hr_pb : r_att.1 ∈ puncturedDiscBase gB hgB := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter hgB l hlt.le
        rw [mem_sphere_zero_iff_norm.mp r_att.2] at this; linarith
      have hpq := isEmbedding_handleToEuc4.injective (S_B.injOn_base ⟨r_att.1, hr_pb, rfl⟩ ⟨p, hp, rfl⟩ hr)
      have hn1 : ‖(r_att.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp r_att.2
      rw [show (r_att.1.1 : Euc2) = (p.1 : Euc2) from congrArg (fun q : StandardHandle => (q.1 : Euc2)) hpq] at hn1
      have hple' : ‖(p.1 : Euc2)‖ ≤ 1 - δ_B' := hple
      linarith
    · rcases mem_iUnion.mp hy2 with ⟨l, hl⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy S_B l) hl hyB
  -- Compact inner remainder of `G_A` outside `1 - δ_A' < ‖u‖ ≤ 1`, disjoint from `S.torusMap j '' modelPuncturedTorus4D`.
  let δ_A' : ℝ := min (δ_A / 4) (min (1 / 32) (r_B / (2 * Λ_A)))
  have hδA'_pos : 0 < δ_A' := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδA'_4 : δ_A' ≤ δ_A / 4 := min_le_left _ _
  have hδA'_32 : δ_A' ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδA'_rB : Λ_A * δ_A' < r_B := by
    have h1 : δ_A' ≤ r_B / (2 * Λ_A) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ_A' * (2 * Λ_A) ≤ r_B := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  let gA := G_A.stage.toThickened.genus
  have hgA : 1 ≤ gA := G_A.stage.genus_pos
  let G_A_in : Set M :=
    (G_A.stage.baseMap '' (handleToEuc4 '' (puncturedDiscBase gA hgA ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_A'}))) ∪
    (⋃ l : Fin gA, G_A.stage.torusMap l '' modelPuncturedTorus4D) ∪
    (⋃ l : Fin gA, SmoothModelGrope4D.bodyCarrier (G_A.childA l) ∪ SmoothModelGrope4D.bodyCarrier (G_A.childB l))
  have hGAin_cl : IsClosed G_A_in := by
    have h1 : IsCompact (handleToEuc4 '' (puncturedDiscBase gA hgA ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_A'})) :=
      ((isCompact_puncturedDiscBase gA hgA).inter_right
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    have hc1 : IsCompact (G_A.stage.baseMap '' _) :=
      h1.image_of_continuousOn (G_A.stage.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans G_A.stage.base_subset_dom))
    have hc2 : IsCompact (⋃ l : Fin gA, G_A.stage.torusMap l '' modelPuncturedTorus4D) :=
      isCompact_iUnion fun l => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((G_A.stage.contMDiffOn_torusMap l).continuousOn.mono (G_A.stage.torus_subset_dom l))
    have hc3 : IsCompact (⋃ l : Fin gA, SmoothModelGrope4D.bodyCarrier (G_A.childA l) ∪ SmoothModelGrope4D.bodyCarrier (G_A.childB l)) :=
      isCompact_iUnion fun l => (SmoothModelGrope4D.isCompact_bodyCarrier (G_A.childA l)).union
        (SmoothModelGrope4D.isCompact_bodyCarrier (G_A.childB l))
    exact ((hc1.union hc2).union hc3).isClosed
  have hGAin_disj_tor : Disjoint G_A_in (S.torusMap j '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; intro y hyIn hyT
    have hyGA : y ∈ SmoothModelGrope4D.bodyCarrier G_A := by
      rcases hyIn with (⟨_, ⟨p, ⟨hp, -⟩, rfl⟩, rfl⟩ | hy2) | hy3
      · exact Or.inl (Or.inl (by rw [G_A.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩))
      · exact Or.inl (Or.inl (by rw [G_A.stage.thickening_eq]; exact Or.inr hy2))
      · rcases mem_iUnion.mp hy3 with ⟨l, hA | hB⟩
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hA⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨l, hB⟩)
    have hyS : y ∈ S.toThickened.thickening := by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hyT⟩)
    have hyA : y ∈ Set.range (S.toThickened.basisA j).map := hGA_inter_S ▸ ⟨hyGA, hyS⟩
    rcases hyIn with (⟨_, ⟨p, ⟨hp, hple⟩, rfl⟩, rfl⟩ | hy2) | hy3
    · rcases hyA with ⟨r_att, hr⟩
      rw [← G_A.stage.agrees_b r_att] at hr
      have hr_pb : r_att.1 ∈ puncturedDiscBase gA hgA := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter hgA l hlt.le
        rw [mem_sphere_zero_iff_norm.mp r_att.2] at this; linarith
      have hpq := isEmbedding_handleToEuc4.injective (G_A.stage.injOn_base ⟨r_att.1, hr_pb, rfl⟩ ⟨p, hp, rfl⟩ hr)
      have hn1 : ‖(r_att.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp r_att.2
      rw [show (r_att.1.1 : Euc2) = (p.1 : Euc2) from congrArg (fun q : StandardHandle => (q.1 : Euc2)) hpq] at hn1
      have hple' : ‖(p.1 : Euc2)‖ ≤ 1 - δ_A' := hple
      linarith
    · rcases mem_iUnion.mp hy2 with ⟨l, hl⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) hl hyA
    · have hySt : y ∈ G_A.stage.toThickened.thickening := by
        rcases hyA with ⟨r_att, rfl⟩
        rw [G_A.stage.thickening_eq]
        exact Or.inl ⟨handleToEuc4 r_att.1, ⟨r_att.1, fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter hgA l hlt.le
          rw [mem_sphere_zero_iff_norm.mp r_att.2] at this; linarith, rfl⟩, G_A.stage.agrees_b r_att⟩
      rcases mem_iUnion.mp hy3 with ⟨l, hA | hB⟩
      · have hb : y ∈ Set.range (G_A.stage.toThickened.basisA l).map := G_A.childA_inter_stage l ▸ ⟨hA, hySt⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) (G_A.stage.basisA_subset_bdry l hb).1 hyA
      · have hb : y ∈ Set.range (G_A.stage.toThickened.basisB l).map := G_A.childB_inter_stage l ▸ ⟨hB, hySt⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) (G_A.stage.basisB_subset_bdry l hb).1 hyA
  -- Step 2: Invoke `exists_exterior_puncturedSphereLikeGrope` with `A_avoid' := A_avoid ∪ (S_B_in ∪ G_A_in)` and `ε_max'`.
  let ε_max' : ℝ := min ε_max (min (Λ_B * δ_B' / 2) (2 * r_B))
  have hεmax'_pos : 0 < ε_max' := lt_min hεmax (lt_min (by positivity) (by positivity))
  obtain ⟨ε, W_tor, b_ext, b_cut, D_ext, hρ32', G_sub0, B_pm,
    hε0, hε_max', hε8, hcA_δA, hcA_32, _hW_open, _htor_W, hW_dom, hW_inj,
    hD_inj, hD_sub, _hD_center, hD_fr, _hD_uniq,
    hb_cut, hsub0_body, hsub0_caps, hsub0_open, hsub0_inter,
    hsub0_disj_Bpm, hBpm_cl, hBpm_sub_GA, hsub0_disj_gt, hBpm_disj_col,
    hAnn_W, hCol_W, hAnn_Vseam, hsub0_inter_ann, hT_mk⟩ :=
    exists_exterior_puncturedSphereLikeGrope S j G_A hδA0 hδA8 hΛA0 hΛA2 hGA_col hGA_inter_S hGA_openCaps_disj
      hεmax'_pos hα0 hα hρ0 hρ V_amb hVamb_open hVamb_tor hVamb_K hVamb_openCaps
      (A_avoid ∪ (S_B_in ∪ G_A_in)) (hA_closed.union (hSBin_cl.union hGAin_cl))
      (hA_disj_tor.union_left (hSBin_disj_tor.union_left hGAin_disj_tor))
  have hε_max : ε ≤ ε_max := hε_max'.trans (min_le_left _ _)
  have hεΛB : ε / Λ_B ≤ δ_B' / 2 := (div_le_iff₀ hΛB0).mpr (by
    have := hε_max'.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith)
  have hε_rB : ε < 4 * r_B := by
    have := hε_max'.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  -- Step 3: Build `G_kept` via `step1_build_kept_GA`.
  obtain ⟨G_kept, hGk_body, hGk_caps, hGk_open, hGk_disj_Bpm, hGk_disj_Ann⟩ :=
    step1_build_kept_GA S j G_A hδA0 hδA8 hΛA0 hΛA2 hGA_col
      (hGA_openCaps_disj.mono_right subset_union_right)
      hε0 hε8 hcA_32 hcA_δA hα0 hα16 hρ0 hρ4 hρ32' hW_dom hW_inj hAnn_W hCol_W
      hb_cut G_sub0 hsub0_body hsub0_caps hsub0_open hsub0_inter hsub0_disj_gt
      B_pm hBpm_cl hsub0_disj_Bpm hBpm_disj_col hsub0_inter_ann
  -- Step 4: Disjointness of `AnnOutsideMerid` from `S_B.toThickened.thickening`!
  have hAnnOut_disj_SB : Disjoint
      (S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro y ⟨_, ⟨z, ⟨hu1, hu2, hmer, hv⟩, rfl⟩, rfl⟩ hySB
    have hnot_in : S.torusMap j (extLinkingAnnulus4D ε α ρ z) ∉ S_B_in := fun hIn =>
      (hAnn_Vseam ⟨_, ⟨z, ⟨hu1, hu2, hv⟩, rfl⟩, rfl⟩).2 (Or.inr (Or.inr (Or.inl hIn)))
    rw [S_B.thickening_eq] at hySB
    rcases hySB with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyT
    · by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ_B'
      · exact hnot_in (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp, hle⟩, rfl⟩, hEq⟩)
      · push Not at hle
        rw [hSB_col p (by linarith)] at hEq
        have hmem1 : extLinkingAnnulus4D ε α ρ z ∈ W_B :=
          hrB_sub (extLinkAnn_mem_thickening hε0 hε8 hαabs16 hρ0 hρ32 hε_rB hu1 hu2 hv)
        have hmem2 : extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p)) ∈ W_B :=
          hrB_sub (extBasisB_collar_mem_thickening hΛB0 hΛB2 p (by linarith) (by nlinarith))
        have hEqW := hWB_inj hmem1 hmem2 hEq.symm
        have hnu_cl : ‖(euc4ToEuc2Prod (collarLinMap Λ_B (handleToEuc4 p))).1‖ = 1 - Λ_B * (1 - ‖(p.1 : Euc2)‖) := by
          rw [collarLinMap_norm_fst (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
            (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith only [hle, hδB'_32, hΛB0, hΛB2, mem_closedBall_zero_iff.mp p.1.2]),
            handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hzB_dom : collarLinMap Λ_B (handleToEuc4 p) ∈ extBasisDom := by
          refine extBasisDom_of_band ?_ ?_ (by rw [collarLinMap_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
          · rw [hnu_cl]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]
          · rw [hnu_cl]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]
        exact extLinkingAnnulus4D_disj_extBasisB_outside_merid hε0 hε8 hαabs16 hρ0 hρ32 hu1 hu2 hmer hv
          hzB_dom (by rw [collarLinMap_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2) hEqW
    · exact hnot_in (Or.inr hyT)
  -- Step 5: Instantiate `T_ext` with `V_s := (G_kept.bodyCarrier ∪ S_B.toThickened.thickening ∪ Set.range D_ext.disc.framing)ᶜ`!
  let V_s : Set M := (SmoothModelGrope4D.bodyCarrier G_kept ∪ S_B.toThickened.thickening ∪ Set.range D_ext.disc.framing)ᶜ
  have hVs_open : IsOpen V_s :=
    (((SmoothModelGrope4D.isCompact_bodyCarrier G_kept).union S_B.toThickened.isCompact_thickening).union
      (isCompact_range D_ext.disc.framing.continuous)).isClosed.isOpen_compl
  have hVs_circ : S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
      {z : Euc4 | (‖(euc4ToEuc2Prod z).1‖ = 1 / 2 ∨ ‖(euc4ToEuc2Prod z).1‖ = 3 / 2) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ V_s := by
    rintro _ ⟨_, ⟨z, ⟨hu_eq, hv⟩, rfl⟩, rfl⟩ hbad
    have hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ := by rcases hu_eq with h | h <;> linarith
    have hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 := by rcases hu_eq with h | h <;> linarith
    have hmer_half : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ := by
      rcases hu_eq with h | h
      · have h1 := norm_sub_norm_le torusAntiE0 (euc4ToEuc2Prod z).1
        rw [norm_torusAntiE0, norm_sub_rev] at h1; linarith
      · have h1 := norm_sub_norm_le (euc4ToEuc2Prod z).1 torusAntiE0
        rw [norm_torusAntiE0] at h1; linarith
    have hmer : 1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ := by linarith
    rcases hbad with (hGk | hSB) | ⟨p, hp⟩
    · exact Set.disjoint_left.mp hGk_disj_Ann hGk ⟨_, ⟨z, ⟨hu1, hu2, hv⟩, rfl⟩, rfl⟩
    · exact Set.disjoint_left.mp hAnnOut_disj_SB ⟨_, ⟨z, ⟨hu1, hu2, hmer, hv⟩, rfl⟩, rfl⟩ hSB
    · rw [hD_fr p] at hp
      have hb := step1_extAffMerid_ann_bounds p
      have hEqW := hW_inj (hAnn_W _ hb.1 hb.2.1 hb.2.2) (hAnn_W _ hu1 hu2 hv) hp
      have hEqZ := extLinkingAnnulus4D_injOn hε0 hε8 hα0 hα16 hρ0 hρ4 hb ⟨hu1, hu2, hv⟩ hEqW
      have hdist : ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).1 - torusAntiE0‖ ≤ 1 / 4 := by
        simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), norm_flipV2]
        nlinarith [mem_closedBall_zero_iff.mp p.1.2]
      rw [hEqZ] at hdist; linarith
  obtain ⟨T_ext, hT_body_sub, hT_disj_S, hT_caps, hT_open⟩ := hT_mk V_s hVs_open hVs_circ
  have hVseam_drop : V_amb \ (S.toThickened.thickening ∪ (A_avoid ∪ (S_B_in ∪ G_A_in))) ⊆ V_amb \ (S.toThickened.thickening ∪ A_avoid) :=
    fun x hx => ⟨hx.1, fun h => hx.2 (h.elim Or.inl (fun hA => Or.inr (Or.inl hA)))⟩
  have hT_sub_amb : SmoothModelGrope4D.bodyCarrier T_ext ⊆
      SmoothModelGrope4D.bodyCarrier G_A ∪ (V_amb \ (S.toThickened.thickening ∪ A_avoid)) := by
    refine hT_body_sub.trans (union_subset (union_subset ?_ (hBpm_sub_GA.trans subset_union_left)) ?_)
    · rintro _ ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩
      exact Or.inr (hVseam_drop (hAnn_Vseam ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩))
    · exact inter_subset_right.trans (hVseam_drop.trans subset_union_right)
  have hT_disj_Gk : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (SmoothModelGrope4D.bodyCarrier G_kept) := by
    refine Disjoint.mono_left hT_body_sub (Disjoint.union_left (Disjoint.union_left ?_ hGk_disj_Bpm.symm) ?_)
    · exact hGk_disj_Ann.symm.mono_left (by rintro _ ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩)
    · rw [Set.disjoint_left]; intro x hx hxG; exact hx.1 (Or.inl (Or.inl hxG))
  have hT_disj_SB : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S_B.toThickened.thickening := by
    refine Disjoint.mono_left hT_body_sub (Disjoint.union_left (Disjoint.union_left hAnnOut_disj_SB
      (hGA_disj_SB.mono_left hBpm_sub_GA)) ?_)
    rw [Set.disjoint_left]; intro x hx hxB; exact hx.1 (Or.inl (Or.inr hxB))
  have hBpm_disj_D : Disjoint B_pm (Set.range D_ext.disc.framing) := by
    rw [Set.disjoint_left]; rintro y hyB ⟨q, rfl⟩
    have hy_not_GAin : D_ext.disc.framing q ∉ G_A_in := fun hIn =>
      (hD_sub ⟨q, rfl⟩).2 (Or.inr (Or.inr (Or.inr hIn)))
    have hyGA : D_ext.disc.framing q ∈ SmoothModelGrope4D.bodyCarrier G_A := hBpm_sub_GA hyB
    have hOnCol : ∃ p : StandardHandle, 1 - δ_A' < ‖(p.1 : Euc2)‖ ∧ G_A.stage.baseMap (handleToEuc4 p) = D_ext.disc.framing q := by
      rcases hyGA with (hySt | hyCA) | hyCB
      · rw [G_A.stage.thickening_eq] at hySt
        rcases hySt with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyT
        · by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ_A'
          · exact absurd (Or.inl (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp, hle⟩, rfl⟩, hEq⟩)) hy_not_GAin
          · push Not at hle; exact ⟨p, hle, hEq⟩
        · exact absurd (Or.inl (Or.inr hyT)) hy_not_GAin
      · rcases mem_iUnion.mp hyCA with ⟨l, hl⟩
        exact absurd (Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩)) hy_not_GAin
      · rcases mem_iUnion.mp hyCB with ⟨l, hl⟩
        exact absurd (Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩)) hy_not_GAin
    obtain ⟨p, hp_gt, hp_eq⟩ := hOnCol
    have hp_le_cut : ‖(p.1 : Euc2)‖ ≤ 1 - ε / Λ_A := by
      by_contra hgt; push Not at hgt
      exact Set.disjoint_left.mp hBpm_disj_col hyB ⟨handleToEuc4 p, ⟨p, ⟨hgt.le, fun he => absurd he (ne_of_gt hgt)⟩, rfl⟩, hp_eq⟩
    rw [hD_fr q, hGA_col p (by linarith)] at hp_eq
    have hmem1 : extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p)) ∈ W_B :=
      hrB_sub (extTM_collar_mem_thickening hΛA0 hΛA2 hrB_pos p (by linarith) (by nlinarith [mem_closedBall_zero_iff.mp p.1.2]))
    have hb := step1_extAffMerid_ann_bounds q
    have hmem2 : extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 q)) ∈ W_B :=
      hrB_sub (extLinkAnn_mem_thickening hε0 hε8 hαabs16 hρ0 hρ32 hε_rB hb.1 hb.2.1 hb.2.2)
    have hEqW := hWB_inj hmem1 hmem2 hp_eq
    have hnu_cl : ‖(euc4ToEuc2Prod (collarLinMap Λ_A (handleToEuc4 p))).1‖ = 1 - Λ_A * (1 - ‖(p.1 : Euc2)‖) := by
      rw [collarLinMap_norm_fst (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [hp_gt, hδA'_32, hΛA0, hΛA2, mem_closedBall_zero_iff.mp p.1.2]),
        handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hzA_dom : collarLinMap Λ_A (handleToEuc4 p) ∈ extBasisDom :=
      extBasisDom_of_band (by rw [hnu_cl]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])
        (by rw [hnu_cl]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])
        (by rw [collarLinMap_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    have hnormA : 1 + ε ≤ ‖torusThickInvV (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p)))‖ := by
      rw [(extBasisModel4D_torusInv false hzA_dom).2.2.2.2, hnu_cl]
      have hΛe : ε ≤ Λ_A * (1 - ‖(p.1 : Euc2)‖) := by
        have := (div_le_iff₀ hΛA0).mp (show ε / Λ_A ≤ 1 - ‖(p.1 : Euc2)‖ by linarith); linarith
      linarith
    have hnormD : ‖torusThickInvV (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 q)))‖ < 1 + ε :=
      step1_extLinkAnn_extAffMerid_invV_lt hε0 hε8 hαabs16 hρ0 hρ32 q
    rw [hEqW] at hnormA; linarith only [hnormA, hnormD]
  have hT_inter_D : SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map := by
    apply Subset.antisymm
    · rintro y ⟨hyT, ⟨q, rfl⟩⟩
      rcases hT_body_sub hyT with (⟨_, ⟨z, ⟨hu1, hu2, hmer, hv⟩, rfl⟩, hEq⟩ | hyBpm) | hyVs
      · rw [hD_fr q] at hEq
        have hb := step1_extAffMerid_ann_bounds q
        have hEqW := hW_inj (hAnn_W _ hu1 hu2 hv) (hAnn_W _ hb.1 hb.2.1 hb.2.2) hEq
        have hEqZ := extLinkingAnnulus4D_injOn hε0 hε8 hα0 hα16 hρ0 hρ4 ⟨hu1, hu2, hv⟩ hb hEqW
        have hq_ge : 1 ≤ ‖(q.1 : Euc2)‖ := by
          rw [hEqZ] at hmer
          simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), norm_flipV2] at hmer
          linarith
        have hq_eq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) hq_ge
        exact ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq_eq1⟩, (D_ext.disc.agrees_boundary ⟨q, mem_sphere_zero_iff_norm.mpr hq_eq1⟩).symm⟩
      · exact absurd ⟨q, rfl⟩ (Set.disjoint_left.mp hBpm_disj_D hyBpm)
      · exact absurd ⟨q, rfl⟩ (fun h => hyVs.1 (Or.inr h))
    · rintro _ ⟨p, rfl⟩
      refine ⟨Or.inl (Or.inl ?_), ⟨p.1, D_ext.disc.agrees_boundary p⟩⟩
      rw [T_ext.stage.thickening_eq]
      exact Or.inl ⟨handleToEuc4 p.1, ⟨p.1, fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter T_ext.stage.genus_pos l hlt.le
        rw [mem_sphere_zero_iff_norm.mp p.2] at this; linarith, rfl⟩, T_ext.stage.agrees_b p⟩
  have hD_disj_Gk : Disjoint (Set.range D_ext.disc.framing) (SmoothModelGrope4D.bodyCarrier G_kept) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyG
    rw [hD_fr p] at hyG
    have hb := step1_extAffMerid_ann_bounds p
    exact Set.disjoint_left.mp hGk_disj_Ann hyG ⟨_, ⟨extAffMerid (handleToEuc4 p), ⟨hb.1, hb.2.1, hb.2.2⟩, rfl⟩, rfl⟩
  have hD_disj_SBin : Disjoint (Set.range D_ext.disc.framing) S_B_in := by
    rw [Set.disjoint_left]; intro y hyD hyIn; exact (hD_sub hyD).2 (Or.inr (Or.inr (Or.inl hyIn)))
  refine ⟨ε, δ_B', b_ext, G_kept, T_ext, D_ext, hε0, hε_max, hε8, hδB'_pos, hδB'_4, hεΛB,
    hGk_body, hGk_caps, hGk_open, hT_sub_amb, hT_caps, hT_open, hT_disj_Gk, hT_disj_S, hT_disj_SB, hT_inter_D,
    hD_inj, hD_sub.trans hVseam_drop, hD_disj_Gk, hD_disj_SBin, hD_fr, ?_⟩
  -- Step 6: Exact unique hit & 4D transversality for EVERY shift `s ∈ [-1/8, 1/8]`!
  intro s hs
  let u_h : Euc2 := extMeridHitPt ε Λ_B ρ s
  let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (step1_norm_zero_s_le_one hs)⟩
  have hru_bd := extMeridHitRadius_bounds hε0 hΛB0 hρ0 hρ32 hs
  have hnorm_uh : ‖u_h‖ = extMeridHitRadius ε Λ_B ρ s :=
    norm_extMeridHitPt hε0 hΛB0 hρ0 hρ32 hs (by linarith)
  have huh_lo : 1 - δ_B' < ‖u_h‖ := by rw [hnorm_uh]; linarith
  have huh_hi : ‖u_h‖ < 1 := by rw [hnorm_uh]; exact hru_bd.2
  have hhit := extLinkAnn_subShift_hit_eq (α := α) hε0 hε8 hΛB0 hΛB2 hρ0 hρ32 hs (by linarith)
  have hp_uh : (⟨u_h, mem_closedBall_zero_iff.mpr huh_hi.le⟩, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈
      (Set.univ : Set StandardHandle) := trivial
  have hhit_M : D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) := by
    rw [hD_fr]
    have hSB := hSB_col (⟨u_h, mem_closedBall_zero_iff.mpr huh_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) (by dsimp; linarith)
    change S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s])))) = _
    rw [show euc2ProdToEuc4 (u_h, (0 : Euc2)) = handleToEuc4 (⟨u_h, mem_closedBall_zero_iff.mpr huh_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) from rfl,
      hSB, show handleToEuc4 (⟨u_h, mem_closedBall_zero_iff.mpr huh_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = euc2ProdToEuc4 (u_h, 0) from rfl,
      hhit.1, hhit.2]
  refine ⟨huh_lo, huh_hi, hhit_M, ?_, ?_⟩
  · intro x y hyCore hEq
    have hy_not_in : y ∉ S_B_in := fun hIn => Set.disjoint_left.mp hD_disj_SBin ⟨(x, v_s), hEq⟩ hIn
    rw [S_B.coreSurface_eq] at hyCore
    rcases hyCore with ⟨_, ⟨p, ⟨hp_pb, hp0⟩, rfl⟩, rfl⟩ | hyTor
    · have hp_gt : 1 - δ_B' < ‖(p.1 : Euc2)‖ := by
        by_contra hle; push Not at hle
        exact hy_not_in (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp_pb, hle⟩, rfl⟩, rfl⟩)
      rw [hD_fr, hSB_col p (by linarith)] at hEq
      have hb := step1_extAffMerid_ann_bounds (x, v_s)
      have hmem1 : extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 (x, v_s))) ∈ W_B :=
        hrB_sub (extLinkAnn_mem_thickening hε0 hε8 hαabs16 hρ0 hρ32 hε_rB hb.1 hb.2.1 hb.2.2)
      have hmem2 : extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p)) ∈ W_B :=
        hrB_sub (extBasisB_collar_mem_thickening hΛB0 hΛB2 p (by linarith) (by nlinarith))
      have hEqW := hWB_inj hmem1 hmem2 hEq
      have hp_eq0 : handleToEuc4 p = euc2ProdToEuc4 (p.1.1, 0) := by
        unfold handleToEuc4; congr 1; exact Prod.ext rfl hp0
      rw [hp_eq0] at hEqW
      have huniq := extLinkAnn_subShift_unique_hit hε0 hε8 hαabs16 hρ0 hρ32 hΛB0 hΛB2 hs (by linarith)
        (mem_closedBall_zero_iff.mp x.2) (by linarith) (mem_closedBall_zero_iff.mp p.1.2) hEqW
      exact ⟨Subtype.ext huniq.1, by rw [hp_eq0, huniq.2]⟩
    · rcases mem_iUnion.mp hyTor with ⟨l, hl⟩
      have hsub : modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
        rintro _ ⟨⟨θ, φ⟩, h, rfl⟩; exact ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨h, trivial⟩, rfl⟩
      exact False.elim (hy_not_in (Or.inr (mem_iUnion.mpr ⟨l, image_mono hsub hl⟩)))
  · have hdom : torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2 - (ε / 4) * ρ * s) • torusAntiE0) ∈ S.torusOpenDom j := by
      have hb := step1_extAffMerid_ann_bounds (⟨0, mem_closedBall_self zero_le_one⟩, v_s)
      have hmem := hrB_sub (extLinkAnn_mem_thickening hε0 hε8 hαabs16 hρ0 hρ32 hε_rB hb.1 hb.2.1 hb.2.2)
      have heq_w : extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, v_s))) =
          torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2 - (ε / 4) * ρ * s) • torusAntiE0) := hhit.1
      rw [← heq_w]; exact hWB_dom hmem
    have htr := step1_extLinkAnn_transverse_extBasisB S j hε0 hε8 hαabs16 hρ0 hρ32 hΛB0 hΛB2 hs (by linarith) hdom
    intro hEq_hit
    have htr' := htr (by dsimp only; rw [hhit.1, hhit.2])
    let r_n : ℝ := min (‖u_h‖ - (1 - δ_B')) (1 - ‖u_h‖)
    have hrn_pos : 0 < r_n := lt_min (by linarith) (by linarith)
    have hEv : (chartAt Euc4 (S.torusMap j (extLinkingAnnulus4D ε α ρ
        (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s]))))) ∘
        fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 u_h]
      (chartAt Euc4 (S.torusMap j (extLinkingAnnulus4D ε α ρ
        (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s]))))) ∘
        fun u : Euc2 => S.torusMap j (extBasisModel4D true (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0))))) := by
      filter_upwards [Metric.ball_mem_nhds u_h hrn_pos] with u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have hu_lo : 1 - δ_B' < ‖u‖ := by
        have := norm_sub_norm_le u_h u; rw [norm_sub_rev] at this
        linarith [min_le_left (‖u_h‖ - (1 - δ_B')) (1 - ‖u_h‖)]
      have hu_hi : ‖u‖ ≤ 1 := by
        have := norm_sub_norm_le u u_h
        linarith [min_le_right (‖u_h‖ - (1 - δ_B')) (1 - ‖u_h‖)]
      have hcol := hSB_col (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩, ⟨0, mem_closedBall_self zero_le_one⟩) (by dsimp; linarith)
      exact congrArg _ hcol
    change LinearMap.range (fderiv ℝ _ 0).toLinearMap ⊔ LinearMap.range (fderiv ℝ _ u_h).toLinearMap = ⊤
    rw [hEv.fderiv_eq]
    exact htr'

end ExteriorTMinusWithKeptGA

end Poincare4DModern.Core
