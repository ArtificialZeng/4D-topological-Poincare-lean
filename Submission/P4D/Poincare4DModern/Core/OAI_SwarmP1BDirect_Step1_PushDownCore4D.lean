import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ThinCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PuncturedBaseArc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 4a): Depth-1 Grope Extension & Punctured-Base Strips
(`OAI_SwarmP1BDirect_Step1_PushDownCore4D`)

Provides two core depth-1 geometric primitives used by both Lemma 17.4 and Lemma 17.5:
1. `step1_extendGrope_to_thinNormal`: extends an arbitrary height-`(a + 1)` grope `G` attached to
   `S_B.basis{A,B} l` across `pinchThinCollar4D` onto `(S_B.thinNormal ρ ...).basis{A,B} l`,
   staying completely disjoint from a closed set `A_cl` and meeting `S_B_thin` only at `b_thin`.
2. `step1_exists_disjoint_2d_strips_puncturedBase`: routes `m` pairwise-disjoint smooth 2D strips
   inside `strictRootPuncturedBase g` avoiding a finite forbidden set `Z`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Pinched Extension of an Arbitrary Height-`(a + 1)` Grope onto `S_B.thinNormal` -/

section ExtendGropeThinNormal

lemma step1_isCompact_gropeCaps :
    ∀ {h : ℕ} {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      IsCompact (SmoothModelGrope4D.capsCarrier G)
  | 0, _, _, C => by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have : CompactSpace StandardHandle := inferInstance
      exact isCompact_range C.disc.framing.continuous
  | h + 1, _, _, G => by
      change IsCompact ((⋃ j, SmoothModelGrope4D.capsCarrier (G.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.capsCarrier (G.childB j)))
      exact (isCompact_iUnion fun j => step1_isCompact_gropeCaps (G.childA j)).union
        (isCompact_iUnion fun j => step1_isCompact_gropeCaps (G.childB j))

lemma step1_grope_openCaps_sub_caps :
    ∀ {h : ℕ} {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _, _ => image_subset_range _ _
  | _ + 1, _, _, G =>
      union_subset
        (subset_union_of_subset_left (iUnion_mono fun j => step1_grope_openCaps_sub_caps (G.childA j)) _)
        (subset_union_of_subset_right (iUnion_mono fun j => step1_grope_openCaps_sub_caps (G.childB j)) _)

lemma step1_grope_openCaps_disj_body :
    ∀ {h : ℕ} {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Disjoint (SmoothModelGrope4D.openCapsCarrier G) (SmoothModelGrope4D.bodyCarrier G)
  | 0, _, _, C => C.open_disj_bdy
  | _ + 1, _, _, G =>
      Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
        (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))

private lemma step1_exists_pinch_eta_grope
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_lt1 : ρ < 1)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_core : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_cl) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧
      Disjoint (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η})) A_cl := by
  let U_dom : Set Euc4 := thinCollarDom ρ ∩ thinCollarModel4D ρ side ⁻¹' S_B.torusOpenDom l
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S_B.torusMap l ∘ thinCollarModel4D ρ side) U_dom :=
    (S_B.contMDiffOn_torusMap l).comp ((thinCollarModel4D_contDiffOn ρ side).mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hUdom_open : IsOpen U_dom :=
    (thinCollarModel4D_contDiffOn ρ side).continuousOn.isOpen_inter_preimage (isOpen_thinCollarDom ρ) (S_B.isOpen_torusOpenDom l)
  let U_ok : Set Euc4 := U_dom ∩ (S_B.torusMap l ∘ thinCollarModel4D ρ side) ⁻¹' A_clᶜ
  have hUok_open : IsOpen U_ok := hF_cd.continuousOn.isOpen_inter_preimage hUdom_open hA_closed.isOpen_compl
  let K_core : Set Euc4 :=
    {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}
  have hKcore_cl : IsClosed K_core :=
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_eq euc4SndCLM.continuous continuous_const))
  have hKcore_cpt : IsCompact K_core :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKcore_cl fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
        have h2 : (euc4ToEuc2Prod z).2 0 = 0 ∧ (euc4ToEuc2Prod z).2 1 = 0 := by rw [hz.2.2]; exact ⟨rfl, rfl⟩
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs] at h2 ⊢; rw [h2.1, h2.2]; ring
      nlinarith only [hsq, hz.1, hz.2.1, norm_nonneg z]
  have hKcore_sub : K_core ⊆ U_ok := fun z hz => by
    have hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by rw [hz.2.2, norm_zero]; norm_num
    refine ⟨⟨thinCollarDom_of_band hρ0 hρ_lt1 hz.1 hz.2.1 hw,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hz.1 hz.2.1 hw)⟩, ?_⟩
    exact Set.disjoint_left.mp hA_disj_core ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨r_c, hrc_pos, hrc_sub⟩ := hKcore_cpt.exists_thickening_subset_open hUok_open hKcore_sub
  refine ⟨min (1 / 32) (r_c / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨_, ⟨z, ⟨h1, h2, hw⟩, rfl⟩, rfl⟩ hA
  let z0 : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
  have hz0_mem : z0 ∈ K_core := ⟨by simpa [z0] using h1, by simpa [z0] using h2, by simp [z0]⟩
  have hdist : dist z z0 < r_c := by
    rw [dist_eq_norm]
    have hsq : ‖z - z0‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
      simp [z0, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have hle : ‖(euc4ToEuc2Prod z).2‖ ≤ r_c / 2 := hw.trans (min_le_right _ _)
    nlinarith only [hsq, hle, hrc_pos, norm_nonneg (z - z0), norm_nonneg (euc4ToEuc2Prod z).2]
  exact (hrc_sub (Metric.mem_thickening_iff.mpr ⟨z0, hz0_mem, hdist⟩)).2 hA

/-- Extends an arbitrary height-`(a + 1)` grope `G` attached to `S_B.basis{A,B} l` onto
`(S_B.thinNormal ρ ...).basis{A,B} l` across `pinchThinCollar4D` using `G.subGrope 0 η` and
`attachHeightAGropesToBase`, keeping its body disjoint from `A_cl`, meeting `S_thin` ONLY at
`b_thin`, and preserving `capsCarrier ⊆ G.capsCarrier` and `openCapsCarrier ⊆ G.openCapsCarrier`! -/
theorem step1_extendGrope_to_thinNormal
    {K : Set M} {b_B : FramedDiskBoundary M K} {a : ℕ}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {δ_col ρ : ℝ} (hδ0 : 0 < δ_col) (hδ8 : δ_col ≤ 1 / 8) (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (G : SmoothModelGrope4D (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l) (a + 1))
    (hG_inter_SB : SmoothModelGrope4D.bodyCarrier G ∩ S_B.toThickened.thickening =
      Set.range (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).map)
    (hG_caps_disj_SB : Disjoint (SmoothModelGrope4D.capsCarrier G) S_B.toThickened.thickening)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_Gbody : Disjoint (SmoothModelGrope4D.bodyCarrier G) A_cl)
    (hA_disj_2ρ : Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) A_cl)
    (hA_disj_colCore : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_cl)
    (V_clear : Set M) (hVclear_open : IsOpen V_clear)
    (hVclear_tor : S_B.torusMap l '' modelPuncturedTorus4D ⊆ V_clear)
    (hVclear_K : Disjoint V_clear K) :
    let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
      (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
      (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
      (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
    let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
    ∃ G_ext : SmoothModelGrope4D b_thin (a + 1),
      SmoothModelGrope4D.bodyCarrier G_ext ⊆
        SmoothModelGrope4D.bodyCarrier G ∪
          (S_B.torusMap l '' (thinCollarModel4D ρ side ''
            {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
          V_clear ∧
      SmoothModelGrope4D.capsCarrier G_ext ⊆ SmoothModelGrope4D.capsCarrier G ∧
      SmoothModelGrope4D.openCapsCarrier G_ext ⊆ SmoothModelGrope4D.openCapsCarrier G ∧
      SmoothModelGrope4D.bodyCarrier G_ext ∩ S_thin.toThickened.thickening = Set.range b_thin.map ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_ext) A_cl := by
  classical
  have hρ_lt1 : ρ < 1 := by linarith
  let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
    (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
    (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
    (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
  let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
  let b_orig := if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l
  obtain ⟨η, hη0, hη32, hη_disj⟩ := step1_exists_pinch_eta_grope S_B l side hρ0 hρ_lt1 A_cl hA_closed hA_disj_colCore
  have hη1 : η ≤ 1 := by linarith
  let δ_p : ℝ := min (1 / 16) (ρ / 4)
  have hδp0 : 0 < δ_p := lt_min (by norm_num) (by positivity)
  have hδp4 : δ_p ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  let F_col : Euc4 → M := S_B.torusMap l ∘ pinchThinCollar4D ρ η δ_p side
  let U_pre : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ pinchPre4D η δ_p ⁻¹' thinCollarDom ρ
  have hUpre_open : IsOpen U_pre :=
    (contDiffOn_pinchPre4D η δ_p).continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous) (isOpen_thinCollarDom ρ)
  let U_col : Set Euc4 := U_pre ∩ pinchThinCollar4D ρ η δ_p side ⁻¹' S_B.torusOpenDom l
  have hPtc_cd : ContDiffOn ℝ ∞ (pinchThinCollar4D ρ η δ_p side) U_pre :=
    (thinCollarModel4D_contDiffOn ρ side).comp ((contDiffOn_pinchPre4D η δ_p).mono inter_subset_left) fun _ hz => hz.2
  have hUcol_open : IsOpen U_col :=
    hPtc_cd.continuousOn.isOpen_inter_preimage hUpre_open (S_B.isOpen_torusOpenDom l)
  have hFcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_col U_col :=
    (S_B.contMDiffOn_torusMap l).comp (hPtc_cd.mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hFcol_bij : ∀ z ∈ U_col, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_col z) ∘ F_col) z) := fun z hz => by
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l) (pinchThinCollar4D ρ η δ_p side z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_col z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (pinchThinCollar4D ρ η δ_p side z)
        ((S_B.contMDiffOn_torusMap l).contMDiffAt ((S_B.isOpen_torusOpenDom l).mem_nhds hz.2))
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l) (thinCollarModel4D ρ side (pinchPre4D η δ_p z)) :=
      (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
    have hM_diff := ((thinCollarModel4D_contDiffOn ρ side).contDiffAt ((isOpen_thinCollarDom ρ).mem_nhds hz.1.2)).differentiableAt (by simp)
    have hP_diff := ((contDiffOn_pinchPre4D η δ_p).contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_col z) ∘ S_B.torusMap l) ∘ (thinCollarModel4D ρ side ∘ pinchPre4D η δ_p)) z)
    rw [fderiv_comp z hT_diff (hM_diff.comp z hP_diff), fderiv_comp z hM_diff hP_diff]
    exact (S_B.bij_fderiv_torusMap l _ hz.2).comp ((thinCollarModel4D_bijective_fderiv hρ_lt1 side hz.1.2).comp
      (pinchPre4D_bijective_fderiv hη0 hη1 hz.1.1))
  let c : Fin 1 → Euc2 := fun _ => 0
  let r : Fin 1 → ℝ := fun _ => 1 / 2
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 1, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hP_pre_bd : ∀ p ∈ P_base,
      1 ≤ ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ≤ 5 / 4 ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ 1 := fun p hp => by
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hnz : (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith
    rw [pinchPre4D_norm_fst hnz]
    refine ⟨by simp [handleToEuc4]; linarith, by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2], ?_⟩
    unfold pinchPre4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs]
    have hbd := step1_collarFixedThinScalar_bounds (δ := δ_p) hη1 (euc4ToEuc2Prod (handleToEuc4 p)).1
    rw [abs_of_pos (by linarith [hbd.1, hη0])]
    have hp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    nlinarith [hbd.2, hp2, norm_nonneg (euc4ToEuc2Prod (handleToEuc4 p)).2]
  have hFcol_dom : handleToEuc4 '' P_base ⊆ U_col := by
    rintro _ ⟨p, hp, rfl⟩
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hb := hP_pre_bd p hp
    refine ⟨⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith,
      thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2⟩,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2)⟩
  have hFcol_inj : Set.InjOn F_col (handleToEuc4 '' P_base) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hb₁ := hP_pre_bd p₁ hp₁; have hb₂ := hP_pre_bd p₂ hp₂
    have h1 := S_B.injOn_torus l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₂.1 hb₂.2.1 hb₂.2.2) hEq
    have h2 := thinCollarModel4D_injOn hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarDom_of_band hρ0 hρ_lt1 hb₂.1 hb₂.2.1 hb₂.2.2) h1
    have hnz₁ : (euc4ToEuc2Prod (handleToEuc4 p₁)).1 ≠ 0 := (hFcol_dom ⟨p₁, hp₁, rfl⟩).1.1
    have hnz₂ : (euc4ToEuc2Prod (handleToEuc4 p₂)).1 ≠ 0 := (hFcol_dom ⟨p₂, hp₂, rfl⟩).1.1
    have h3 := congrArg (pinchPreInv4D η δ_p) h2
    rwa [pinchPre4D_leftInv hη0 hη1 hnz₁, pinchPre4D_leftInv hη0 hη1 hnz₂] at h3
  have hFcol_disj_A : Disjoint (F_col '' (handleToEuc4 '' P_base)) A_cl := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hA
    have hb := hP_pre_bd p hp
    by_cases hhi : 1 - 2 * δ_p ≤ ‖(p.1 : Euc2)‖
    · have hmem_tor := thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2
      have hinv := thinCollarModel4D_invCoords hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2)
      have hnv : ‖torusThickInvV (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p))‖ ≤ 2 * ρ := by
        unfold pinchThinCollar4D; rw [hinv.2.2.2.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hinv.1]
        have hrot1 : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2 1)
            (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
          cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
        rw [hrot1, mul_one, pinchPre4D_norm_fst (hFcol_dom ⟨p, hp, rfl⟩).1.1]
        have hδp_ρ : δ_p ≤ ρ / 4 := min_le_right _ _
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith
      exact Set.disjoint_left.mp hA_disj_2ρ ⟨_, ⟨hmem_tor, hnv⟩, rfl⟩ hA
    · push Not at hhi
      have hsc : step1_collarFixedThinScalar δ_p η (p.1 : Euc2) = η :=
        step1_collarFixedThinScalar_eq_rho hδp0 hδp4 hhi.le
      have hwη : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ η := by
        unfold pinchPre4D; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hsc]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact Set.disjoint_left.mp hη_disj ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), ⟨hb.1, hb.2.1, hwη⟩, rfl⟩, rfl⟩ hA
  have hFcol_sub_SB : F_col '' (handleToEuc4 '' P_base) ⊆ S_B.toThickened.thickening := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    rw [S_B.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, rfl⟩)
  have hFcol_K : Disjoint (F_col '' (handleToEuc4 '' P_base)) K :=
    S_B.toThickened.disjoint_K.mono_left hFcol_sub_SB
  have hFcol_b : ∀ p : attachingRegion, F_col (handleToEuc4 p.1) = b_thin.map p := fun p => by
    change S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p.1)) = _
    rw [pinchThinCollar4D_at_one hδp0 hδp4 side p]
    cases side <;> rfl
  have h0_le : |(0 : ℝ)| ≤ gropeShiftBound (a + 1) := by rw [abs_zero]; unfold gropeShiftBound; positivity
  let G_sub := SmoothModelGrope4D.subGrope G h0_le hη0 hη32
  let b_sub := b_orig.subDisc ((h0_le.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) hη0 hη32
  have hb_sub_match : ∀ (k : Fin 1) (p : attachingRegion),
      b_sub.map p = F_col (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun _ p => by
    change b_orig.map _ = S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (affDisc4D 0 (1 / 2) (handleToEuc4 p.1)))
    rw [pinchThinCollar4D_at_half hδp0 hδp4 hη0 hη32 side p]
    cases side <;> simp [b_orig, S_B.basisA_eq, S_B.basisB_eq]
  have hGsub_inter_Fcol : SmoothModelGrope4D.bodyCarrier G_sub.1 ∩ (F_col '' (handleToEuc4 '' P_base)) =
      Set.range b_sub.map := by
    apply Subset.antisymm
    · intro y ⟨hyG, hyF⟩
      have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier G ∩ S_B.toThickened.thickening := ⟨G_sub.2.1 hyG, hFcol_sub_SB hyF⟩
      rw [hG_inter_SB] at hy0
      have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier G_sub.1 ∩ Set.range b_orig.map := ⟨hyG, hy0⟩
      rwa [G_sub.2.2.2.2] at hy1
    · rintro y ⟨p, rfl⟩
      refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier G_sub.1 ⟨p, rfl⟩, ?_⟩
      let q : StandardHandle := (⟨(1 / 2 : ℝ) • p.1.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num)⟩, p.1.2)
      have hq_mem : q ∈ P_base := fun _ => by
        change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2) - 0‖
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
      have hq_eq : affDisc4D (c 0) (r 0) (handleToEuc4 p.1) = handleToEuc4 q := by simp [affDisc4D, handleToEuc4, c, r, q]
      exact ⟨handleToEuc4 q, ⟨q, hq_mem, rfl⟩, by rw [← hq_eq, ← hb_sub_match 0 p]⟩
  let V_seam : Set M := V_clear \ (A_cl ∪ S_thin.toThickened.thickening ∪ SmoothModelGrope4D.capsCarrier G)
  have hVseam_open : IsOpen V_seam :=
    hVclear_open.sdiff (((hA_closed.union S_thin.toThickened.isCompact_thickening.isClosed).union
      (step1_isCompact_gropeCaps G).isClosed))
  have hOrig_disj_thin : Disjoint (Set.range b_orig.map) S_thin.toThickened.thickening := by
    cases side
    · exact S_B.thinNormal_origBasisA_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
    · exact S_B.thinNormal_origBasisB_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
  have hbsub_sub_orig : Set.range b_sub.map ⊆ Set.range b_orig.map := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hVseam_seam : ∀ _k : Fin 1, Set.range b_sub.map ⊆ V_seam := fun _ y hy => by
    rcases hy with ⟨p, rfl⟩
    let q : StandardHandle := (⟨(1 / 2 : ℝ) • p.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num)⟩, p.1.2)
    have hq_mem : q ∈ P_base := fun _ => by
      change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2) - 0‖
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    have hq_eq : affDisc4D (c 0) (r 0) (handleToEuc4 p.1) = handleToEuc4 q := by simp [affDisc4D, handleToEuc4, c, r, q]
    have hEq := hb_sub_match 0 p
    rw [hq_eq] at hEq
    have hb := hP_pre_bd q hq_mem
    have hmem_Fcol : F_col (handleToEuc4 q) ∈ F_col '' (handleToEuc4 '' P_base) := ⟨_, ⟨q, hq_mem, rfl⟩, rfl⟩
    refine ⟨hVclear_tor ⟨_, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, hEq.symm⟩, ?_⟩
    rintro ((hA | hTh) | hCaps)
    · exact Set.disjoint_left.mp hFcol_disj_A (hEq ▸ hmem_Fcol) hA
    · exact Set.disjoint_left.mp hOrig_disj_thin (hbsub_sub_orig ⟨p, rfl⟩) hTh
    · exact Set.disjoint_left.mp hG_caps_disj_SB hCaps (hFcol_sub_SB (hEq ▸ hmem_Fcol))
  have hOpen_sub_caps : SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G :=
    step1_grope_openCaps_sub_caps G
  obtain ⟨G_ext, hGext_body, hGext_caps, hGext_open⟩ := attachHeightAGropesToBase (a := a) (m := 1) le_rfl
    c r (fun _ => by norm_num) (fun _ => by simp [c, r]; norm_num)
    (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
    F_col U_col hUcol_open hFcol_cd hFcol_bij hFcol_dom hFcol_inj hFcol_K hFcol_b
    (fun _ => b_sub) hb_sub_match (fun _ => G_sub.1)
    (fun _ => hGsub_inter_Fcol)
    (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
    (fun _ => (hG_caps_disj_SB.mono_left (G_sub.2.2.2.1.trans hOpen_sub_caps)).mono_right hFcol_sub_SB)
    (fun _ _ => step1_grope_openCaps_disj_body G_sub.1)
    V_seam hVseam_open hVseam_seam (hVclear_K.mono_left sdiff_subset)
    (fun _ => by
      rw [Set.disjoint_left]; intro y hyV hyO
      exact hyV.2 (Or.inr (hOpen_sub_caps (G_sub.2.2.2.1 hyO))))
  refine ⟨G_ext, ?_, ?_, ?_, ?_, ?_⟩
  · refine hGext_body.trans (union_subset (union_subset ?_ (iUnion_subset fun _ => G_sub.2.1.trans (subset_union_of_subset_left subset_union_left _))) (sdiff_subset.trans subset_union_right))
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    exact Or.inl (Or.inr ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), hb, rfl⟩, rfl⟩)
  · rw [hGext_caps]; exact iUnion_subset fun _ => G_sub.2.2.1
  · rw [hGext_open]; exact iUnion_subset fun _ => G_sub.2.2.2.1
  · apply Subset.antisymm
    · rintro y ⟨hyG, hyTh⟩
      rcases hGext_body hyG with (hF | hGs) | hV
      · rcases hF with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have hb := hP_pre_bd p hp
        by_cases hp1 : ‖(p.1 : Euc2)‖ = 1
        · let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
          exact ⟨pa, (hFcol_b pa).symm⟩
        · have hlt1 : ‖(p.1 : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp1
          have hnorm_lt : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ < 5 / 4 := by
            rw [pinchPre4D_norm_fst (hFcol_dom ⟨p, hp, rfl⟩).1.1]
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          have hgt := thinCollarModel4D_normV_gt_of_lt hρ0 hρ_lt1 side hb.1 hnorm_lt hb.2.2
          have hmem_tor := thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2
          rcases hmem_tor with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, htw⟩
          dsimp only at htw
          have hinv_v := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
          have hvgt : ρ < ‖(v : Euc2)‖ := by rw [← hinv_v.2.2, htw]; exact hgt
          have hnot := S_B.thinNormal_exposedShell_notMem ρ hρ0 hρ_lt1.le
            (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
            (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
            (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
            l hpunc hvgt (mem_closedBall_zero_iff.mp v.2)
          rw [htw] at hnot
          exact absurd hyTh hnot
      · rcases mem_iUnion.mp hGs with ⟨_, hyGs⟩
        have hySB : y ∈ S_B.toThickened.thickening := S_B.thinNormal_thickening_subset ρ hρ0 hρ_lt1.le _ _ _ _ _ _ hyTh
        have hyOrig : y ∈ Set.range b_orig.map := by rw [← hG_inter_SB]; exact ⟨G_sub.2.1 hyGs, hySB⟩
        exact absurd hyTh (Set.disjoint_left.mp hOrig_disj_thin hyOrig)
      · exact absurd hyTh (fun h => hV.2 (Or.inl (Or.inr h)))
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_ext)
        (by cases side; exact S_thin.toThickened.basisA_subset l; exact S_thin.toThickened.basisB_subset l)
  · refine Disjoint.mono_left hGext_body (Disjoint.union_left (Disjoint.union_left hFcol_disj_A ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun _ => hA_disj_Gbody.mono_left G_sub.2.1
    · rw [Set.disjoint_left]; intro y hyV hA; exact hyV.2 (Or.inl (Or.inl hA))

end ExtendGropeThinNormal

/-! ## Section 2 — Multi-Arc Smooth 2D Strip Routing inside `strictRootPuncturedBase g` -/

section PuncturedBaseStrips

private lemma step1_punctureArc_roundBuffer (c : Euc2) {ρ R : ℝ} (hρ : 0 < ρ) :
    (EmbeddedDisc2D.ofRoundBall c hρ).bufferR R = closedBall c (ρ * R) := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    change c + ρ • u ∈ closedBall c (ρ * R)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hρ.le
  · intro hx
    have hx' : ‖x - c‖ ≤ ρ * R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    refine ⟨ρ⁻¹ • (x - c), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
      exact (div_le_iff₀ hρ).mpr (by simpa [mul_comm] using hx')
    · change c + ρ • (ρ⁻¹ • (x - c)) = x
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

/-- Routes `m` pairwise-disjoint smooth 2D tubular strips connecting prescribed distinct start/end
pairs `(a i, b i)` strictly inside `strictRootPuncturedBase g`, avoiding a finite forbidden set `Z`! -/
theorem step1_exists_disjoint_2d_strips_puncturedBase
    {g : ℕ} (hg : 1 ≤ g) (m : ℕ) (a b : Fin m → Euc 2) {Z : Set (Euc 2)}
    (hZ : Z.Finite)
    (hab_base : ∀ i, a i ∈ strictRootPuncturedBase g ∧ b i ∈ strictRootPuncturedBase g)
    (hab_Z : ∀ i, a i ∉ Z ∧ b i ∉ Z)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_inj : ∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j) :
    ∃ (Φ : Fin m → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ) (K : Fin m → Set (Euc 2)),
      0 < ε ∧ ε ≤ 1 / 8 ∧
      (∀ i, ContDiff ℝ ∞ (Φ i)) ∧
      (∀ i, ContDiff ℝ ∞ (Φ i).symm) ∧
      (∀ i, Φ i (WithLp.toLp 2 ![0, 0]) = a i) ∧
      (∀ i, Φ i (WithLp.toLp 2 ![1, 0]) = b i) ∧
      (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ strictRootPuncturedBase g) ∧
      (∀ i, Disjoint (K i) Z) ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε → Φ i s ∈ K i) := by
  classical
  let D : Fin g → EmbeddedDisc2D := fun j =>
    EmbeddedDisc2D.ofRoundBall (punctureCenter g j) (punctureRadius_pos hg)
  let ρ := punctureRadius g
  have hρ : 0 < ρ := punctureRadius_pos hg
  have hBuffer (j : Fin g) (R : ℝ) : (D j).bufferR R = closedBall (punctureCenter g j) (ρ * R) :=
    step1_punctureArc_roundBuffer _ hρ
  have hDisc (j : Fin g) : (D j).disc = closedBall (punctureCenter g j) ρ := by
    change (D j).bufferR 1 = _; rw [hBuffer, mul_one]
  let Hole : Set (Euc 2) := ⋃ j : Fin g, (D j).disc
  let Z' : Set (Euc 2) := (Z \ Hole) ∪ Set.range (fun j : Fin g => punctureCenter g j)
  have hZ' : Z'.Finite := (hZ.subset sdiff_subset).union (finite_range _)
  have hab_Z' : ∀ i, a i ∉ Z' ∧ b i ∉ Z' := fun i => by
    constructor
    · rintro (hz | ⟨j, hj⟩)
      · exact (hab_Z i).1 hz.1
      · have hgt := (hab_base i).1.2 j; rw [← hj, sub_self, norm_zero] at hgt; linarith
    · rintro (hz | ⟨j, hj⟩)
      · exact (hab_Z i).2 hz.1
      · have hgt := (hab_base i).2.2 j; rw [← hj, sub_self, norm_zero] at hgt; linarith
  obtain ⟨Φ₀, ε, K₀, hε0, hε8, hΦ₀_cd, hΦ₀_inv, hΦ₀_a, hΦ₀_b, hK₀_cpt, hK₀_ball, hK₀_Z', hK₀_pw, hStrip₀⟩ :=
    exists_disjoint_2d_strips_in_ball (R := 1) zero_lt_one m a b hZ'
      (fun i => ⟨mem_ball_zero_iff.mpr (hab_base i).1.1, mem_ball_zero_iff.mpr (hab_base i).2.1⟩)
      hab_Z' hab_ne hab_inj
  let L_all : Set (Euc 2) := ⋃ i : Fin m, K₀ i
  have hLall_cpt : IsCompact L_all := isCompact_iUnion hK₀_cpt
  let Ends : Set (Euc 2) := Set.range a ∪ Set.range b
  have hEnds_fin : Ends.Finite := (finite_range a).union (finite_range b)
  let Safe : Set (Euc 2) := OpenD2 \ ((Z \ Hole) ∪ Ends)
  have hSafe_open : IsOpen Safe :=
    Metric.isOpen_ball.sdiff ((hZ.subset sdiff_subset).union hEnds_fin).isClosed
  have hDSafe (j : Fin g) : (D j).disc ⊆ Safe := fun x hx => by
    refine ⟨?_, ?_⟩
    · rw [hDisc, Metric.mem_closedBall, dist_eq_norm] at hx
      exact mem_ball_zero_iff.mpr ((punctureBall_norm_lt_quarter hg j hx).trans (by norm_num))
    · rintro (hz | (⟨i, rfl⟩ | ⟨i, rfl⟩))
      · exact hz.2 (mem_iUnion.mpr ⟨j, hx⟩)
      · rw [hDisc, Metric.mem_closedBall, dist_eq_norm] at hx; linarith [(hab_base i).1.2 j]
      · rw [hDisc, Metric.mem_closedBall, dist_eq_norm] at hx; linarith [(hab_base i).2.2 j]
  have hR (j : Fin g) : ∃ R : ℝ, 1 < R ∧ R < 2 ∧ (D j).bufferR R ⊆ Safe := by
    have hpre : IsOpen ((D j).φ ⁻¹' Safe ∩ ball (0 : Euc 2) 2) := by
      have h := (D j).cd_φ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hSafe_open
      simpa only [inter_comm] using h
    have hsub : closedBall (0 : Euc 2) 1 ⊆ (D j).φ ⁻¹' Safe ∩ ball (0 : Euc 2) 2 :=
      fun u hu => ⟨hDSafe j ⟨u, hu, rfl⟩, Metric.closedBall_subset_ball (by norm_num) hu⟩
    obtain ⟨η, hη, hηsub⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_thickening_subset_open hpre hsub
    let δ := min (η / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    refine ⟨1 + δ, by linarith, by linarith [min_le_right (η / 2) (1 / 2 : ℝ)], ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    apply (hηsub ?_).1
    by_cases hle : ‖u‖ ≤ 1
    · exact Metric.self_subset_thickening hη _ (mem_closedBall_zero_iff.mpr hle)
    · push Not at hle
      let v := ‖u‖⁻¹ • u
      have hv : v ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]; dsimp [v]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
      refine Metric.mem_thickening_iff.mpr ⟨v, hv, ?_⟩
      rw [dist_eq_norm]
      have he : u - v = (1 - ‖u‖⁻¹) • u := by dsimp [v]; rw [sub_smul, one_smul]
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hle.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      have hu' := mem_closedBall_zero_iff.mp hu
      have hδ' : δ ≤ η / 2 := min_le_left _ _
      linarith
  choose R hR1 hR2 hRsub using hR
  let Buf (j : Fin g) := (D j).bufferR (R j)
  have hBufPW : Pairwise (fun i j : Fin g => Disjoint (Buf i) (Buf j)) := fun i j hij => by
    dsimp only
    rw [show Buf i = (D i).bufferR (R i) from rfl, show Buf j = (D j).bufferR (R j) from rfl,
      hBuffer, hBuffer, Set.disjoint_left]
    intro u hi hj
    rw [Metric.mem_closedBall, dist_eq_norm] at hi hj
    have htri := norm_add_le (punctureCenter g i - u) (u - punctureCenter g j)
    rw [show punctureCenter g i - u + (u - punctureCenter g j) = punctureCenter g i - punctureCenter g j by abel,
      norm_sub_rev (punctureCenter g i) u] at htri
    have hs : 4 * ρ ≤ ‖punctureCenter g i - punctureCenter g j‖ := punctureCenter_sep hg hij
    nlinarith only [hi, hj, htri, hs, mul_lt_mul_of_pos_left (hR2 i) hρ, mul_lt_mul_of_pos_left (hR2 j) hρ]
  have hεd (j : Fin g) : ∃ r_j : ℝ, 0 < r_j ∧ r_j < 1 ∧ Disjoint ((D j).φ '' closedBall (0 : Euc 2) r_j) L_all := by
    have hjnot : punctureCenter g j ∉ L_all := by
      rintro h; rcases mem_iUnion.mp h with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hK₀_Z' i) hi (Or.inr ⟨j, rfl⟩)
    let O := (D j).φ ⁻¹' L_allᶜ ∩ ball (0 : Euc 2) 2
    have hOo : IsOpen O := by
      have h := (D j).cd_φ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hLall_cpt.isClosed.isOpen_compl
      simpa only [O, inter_comm] using h
    have h0 : (0 : Euc 2) ∈ O := ⟨by change punctureCenter g j + ρ • (0 : Euc 2) ∉ L_all; simpa using hjnot,
      mem_ball_self (by norm_num)⟩
    obtain ⟨d, hd, hdO⟩ := Metric.isOpen_iff.mp hOo 0 h0
    let r_j := min (d / 2) (1 / 2)
    refine ⟨r_j, lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    exact (hdO (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt ((min_le_left _ _).trans_lt (by linarith))))).1
  choose r_j hrj0 hrj1 hrj_disj using hεd
  choose Ψ hΨcd hΨinv hΨout hΨin using fun j : Fin g =>
    (D j).exists_shrink_diffeo_in (hR1 j) (hR2 j) (hrj0 j) (hrj1 j)
  have hComp : ∀ n : ℕ, n ≤ g → ∃ Θ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Θ ∧ ContDiff ℝ ∞ Θ.symm ∧
      (∀ y, (∀ j : Fin g, j.1 < n → y ∉ Buf j) → Θ y = y ∧ Θ.symm y = y) ∧
      (∀ j : Fin g, j.1 < n → ∀ y ∈ Buf j, Θ y = Ψ j y ∧ Θ.symm y = (Ψ j).symm y) := by
    intro n; induction n with
    | zero =>
      intro _; exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ _ => ⟨rfl, rfl⟩,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨Θ, hΘcd, hΘinv, hΘout, hΘin⟩ := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin g := ⟨k, hk⟩
      let Θ' := Θ.trans (Ψ j₀)
      refine ⟨Θ', (hΨcd j₀).comp hΘcd, hΘinv.comp (hΨinv j₀), ?_, ?_⟩
      · intro y hy
        have h1 := hΘout y (fun j hj => hy j (Nat.lt_succ_of_lt hj))
        have h2 := hΨout j₀ y (hy j₀ (Nat.lt_succ_self k))
        exact ⟨by dsimp [Θ']; rw [h1.1, h2.1], by dsimp [Θ']; rw [h2.2, h1.2]⟩
      · intro j hj y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have hne : j ≠ j₀ := fun h => by subst j; exact Nat.lt_irrefl _ hlt
          have hn : y ∉ Buf j₀ := Set.disjoint_left.mp (hBufPW hne) hy
          have hIn : Ψ j y ∈ Buf j := by
            by_contra hnot
            have hfix := (hΨout j _ hnot).2
            rw [(Ψ j).symm_apply_apply] at hfix
            exact hnot (hfix ▸ hy)
          have hn' : Ψ j y ∉ Buf j₀ := Set.disjoint_left.mp (hBufPW hne) hIn
          have h := hΘin j hlt y hy
          exact ⟨by dsimp [Θ']; rw [h.1, (hΨout j₀ _ hn').1], by dsimp [Θ']; rw [(hΨout j₀ y hn).2, h.2]⟩
        · have hj' : j = j₀ := Fin.ext heq; subst j
          have hn : ∀ i : Fin g, i.1 < k → y ∉ Buf i := fun i hi =>
            Set.disjoint_left.mp (hBufPW (fun h => by subst i; exact Nat.lt_irrefl _ hi)) hy
          have hin : (Ψ j₀).symm y ∈ Buf j₀ := by
            by_contra hnot
            have hfix := (hΨout j₀ _ hnot).1
            rw [(Ψ j₀).apply_symm_apply] at hfix
            exact hnot (hfix ▸ hy)
          have hn' : ∀ i : Fin g, i.1 < k → (Ψ j₀).symm y ∉ Buf i := fun i hi =>
            Set.disjoint_left.mp (hBufPW (fun h => by subst i; exact Nat.lt_irrefl _ hi)) hin
          exact ⟨by dsimp [Θ']; rw [(hΘout y hn).1], by dsimp [Θ']; exact (hΘout _ hn').2⟩
  obtain ⟨Θ, hΘcd, hΘinv, hΘout, hΘin⟩ := hComp g le_rfl
  have hFixOut (u : Euc 2) (hu : 1 ≤ ‖u‖) : Θ u = u ∧ Θ.symm u = u :=
    hΘout u fun j _ hj => (not_lt_of_ge hu) (mem_ball_zero_iff.mp (hRsub j hj).1)
  have hFix_a (i : Fin m) : Θ.symm (a i) = a i :=
    (hΘout (a i) fun j _ hj => (hRsub j hj).2 (Or.inr (Or.inl ⟨i, rfl⟩))).2
  have hFix_b (i : Fin m) : Θ.symm (b i) = b i :=
    (hΘout (b i) fun j _ hj => (hRsub j hj).2 (Or.inr (Or.inr ⟨i, rfl⟩))).2
  have hNoDisc (i : Fin m) (y : Euc 2) (hy : y ∈ Θ.symm '' K₀ i) (j : Fin g) : y ∉ (D j).disc := by
    rcases hy with ⟨x, hx, rfl⟩; intro hD
    have hBuf : Θ.symm x ∈ Buf j := by
      rcases hD with ⟨u, hu, heq⟩
      exact ⟨u, closedBall_subset_closedBall (hR1 j).le hu, heq⟩
    have hφ := (hΘin j j.2 _ hBuf).1
    rw [Θ.apply_symm_apply] at hφ
    have hmem := hΨin j (Θ.symm x) hD
    rw [← hφ] at hmem
    exact Set.disjoint_left.mp (hrj_disj j) hmem (mem_iUnion.mpr ⟨i, hx⟩)
  refine ⟨fun i => (Φ₀ i).trans Θ.symm, ε, fun i => Θ.symm '' K₀ i, hε0, hε8,
    fun i => hΘinv.comp (hΦ₀_cd i), fun i => (hΦ₀_inv i).comp hΘcd,
    fun i => by change Θ.symm (Φ₀ i _) = a i; rw [hΦ₀_a i, hFix_a i],
    fun i => by change Θ.symm (Φ₀ i _) = b i; rw [hΦ₀_b i, hFix_b i],
    fun i => (hK₀_cpt i).image Θ.symm.continuous, ?_, ?_, ?_,
    fun i s hs0 hs1 => ⟨Φ₀ i s, hStrip₀ i s hs0 hs1, rfl⟩⟩
  · intro i y hy
    refine ⟨?_, fun j => ?_⟩
    · by_contra! hout
      rcases hy with ⟨x, hx, rfl⟩
      have hfix := (hFixOut (Θ.symm x) hout).1
      rw [Θ.apply_symm_apply] at hfix
      exact not_lt_of_ge hout (hfix ▸ mem_ball_zero_iff.mp (hK₀_ball i hx))
    · have hnd := hNoDisc i y hy j
      rw [hDisc, Metric.mem_closedBall, dist_eq_norm] at hnd
      exact lt_of_not_ge hnd
  · intro i; rw [Set.disjoint_left]; rintro y ⟨x, hx, rfl⟩ hz
    by_cases hHole : Θ.symm x ∈ Hole
    · rcases mem_iUnion.mp hHole with ⟨j, hj⟩
      exact hNoDisc i (Θ.symm x) ⟨x, hx, rfl⟩ j hj
    · have hfix : Θ (Θ.symm x) = Θ.symm x :=
        (hΘout (Θ.symm x) fun j _ hj => (hRsub j hj).2 (Or.inl ⟨hz, hHole⟩)).1
      rw [Θ.apply_symm_apply] at hfix
      exact Set.disjoint_left.mp (hK₀_Z' i) hx (Or.inl ⟨hfix ▸ hz, hfix ▸ hHole⟩)
  · intro i₁ i₂ hne
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    exact Set.disjoint_left.mp (hK₀_pw hne) hx₁ (Θ.symm.injective hEq ▸ hx₂)

end PuncturedBaseStrips

end Poincare4DModern.Core
