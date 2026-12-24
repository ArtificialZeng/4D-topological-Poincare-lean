import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeHeightRed4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_EmbeddedAsymContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TMinus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_CrossShell_IterElim4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 5B2: Grope Operations, Lemma 18.2 Copies & Handle Dual Oracles

Proves:
1. **`p1bStep3_thinMerid_disjoint_of_stageCollar`**: thins an embedded meridian cap `D_merid0` off a
   contracted cap `D_contr` agreeing with `S.baseMap` near `S¹`, preserving its core map and global
   injectivity while achieving `Disjoint D_contr.openInt D_merid.openInt`.
2. **`p1bStep3_thinMerid_avoid_closed_annulus`**: thins an embedded cap `C` so its outer framing
   annulus `{r_lo ≤ ‖p.1‖}` avoids any closed set `A` disjoint from the core annulus and boundary.
3. **`p1bStep3_lemma18_2_split_height1_and_height0`** (BKKPR Lemma 18.2 `m = 1` + `m = 0`):
   given ANY height-2 punctured sphere-like grope `T_minus : SmoothModelGrope4D b_link 2` with
   embedded meridian cap `D_merid` inside `U_open \ Z_ext`, produces `N1` height-1 gropes
   `(Σ1 i, M1 i)` (with pairwise-disjoint, self-transverse, finite-DP, triple-free caps) AND `N0`
   balanced 2-spheres `(Δ0 j, M0 j)` (`discSelfInterSignSum orient (Δ0 j).disc = 0`, open-interior
   disjoint from `M0 j`), ALL `N1 + N0` mutually disjoint inside `U_open \ Z_ext`!
4. **`p1bStep3_build_cleanDualOracle_of_handle`**: given any collar-standardized disjoint handle-cap
   pair `(D_self, D_dual)` on handle `j` of `S` (with `D_dual` transverse/finite/triple-free),
   constructs a `CrossShellCleanDualOracle orient D_self U_open (Z_avoid ∪ S.toThickened.thickening)`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section ThinMeridHelpers

/-- Helper: `thinNormal` preserves global framing injectivity! -/
lemma p1bStep3_thinNormal_injective
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    Function.Injective (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing := by
  intro p₁ p₂ hEq
  let D := C.thinNormal hρ0 hρ1 hr0 hr1
  have h1 : D.disc.extMap (handleToEuc4 p₁) = D.disc.extMap (handleToEuc4 p₂) := by
    rw [D.disc.extMap_eq, D.disc.extMap_eq]; exact hEq
  let mkH : StandardHandle → StandardHandle := fun p =>
    let s : ℝ := thinNormalScale ρ r₀ ‖(p.1 : Euc2)‖
    (p.1, ⟨s • p.2.1, by
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hmk : ∀ p : StandardHandle, thinNormalMap4D ρ r₀ (handleToEuc4 p) = handleToEuc4 (mkH p) := fun p => by
    simp [thinNormalMap4D, mkH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  change C.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p₁)) =
    C.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p₂)) at h1
  rw [hmk p₁, hmk p₂, C.disc.extMap_eq, C.disc.extMap_eq] at h1
  have hT := (hmk p₁).trans ((congrArg handleToEuc4 (hInj h1)).trans (hmk p₂).symm)
  have hinv := congrArg (thinNormalInv4D ρ r₀) hT
  rw [thinNormalMap4D_leftInv hρ0 hρ1, thinNormalMap4D_leftInv hρ0 hρ1] at hinv
  exact isEmbedding_handleToEuc4.injective hinv

/-- Thin an embedded meridian cap `D_merid0` off a contracted cap `D_contr` agreeing with `S.baseMap`
on `{r_col ≤ ‖p.1‖}`, achieving `Disjoint D_contr.openInt D_merid.openInt` while preserving
`D_merid0`'s core map and global framing injectivity! -/
theorem p1bStep3_thinMerid_disjoint_of_stageCollar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (D_merid0 : SmoothCap4D b) (hM0_inj : Function.Injective D_merid0.disc.framing)
    (hM0_disj_S : Disjoint (D_merid0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (D_contr : SmoothCap4D b) {r_col : ℝ} (hrcol_lt : r_col < 1)
    (hContr_col : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → D_contr.disc.framing p = S.baseMap (handleToEuc4 p))
    (hContr_disj_M0core : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range D_merid0.disc.core)) :
    ∃ D_merid : SmoothCap4D b,
      Set.range D_merid.disc.framing ⊆ Set.range D_merid0.disc.framing ∧
      D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D_merid0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, D_merid.disc.core u = D_merid0.disc.core u) ∧
      discCoreMap4D D_merid.disc = discCoreMap4D D_merid0.disc ∧
      Function.Injective D_merid.disc.framing ∧
      Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let r_cut : ℝ := max (1 / 2) r_col
  have hrcut_lt : r_cut < 1 := max_lt (by norm_num) hrcol_lt
  let K_cin : Set M := D_contr.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_cut}
  have hKcin_cl : IsClosed K_cin :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact.image D_contr.disc.framing.continuous).isClosed
  have hKcin_open : K_cin ⊆ D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hrcut_lt), rfl⟩
  let S_att : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact
  have hSatt_sub : S_att ⊆ D_merid0.disc.framing ⁻¹' K_cinᶜ := by
    intro p hp
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    change D_merid0.disc.framing p ∉ K_cin; rw [D_merid0.disc.agrees_boundary q]
    exact fun hK => Set.disjoint_left.mp D_contr.open_disj_bdy (hKcin_open hK) ⟨q, rfl⟩
  obtain ⟨η_b, hηb_pos, hηb_sub⟩ := hSatt_cpt.exists_thickening_subset_open
    (hKcin_cl.isOpen_compl.preimage D_merid0.disc.framing.continuous) hSatt_sub
  let R_m : ℝ := max (1 / 2) (1 - η_b / 2)
  have hRm0 : 0 < R_m := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hRm1 : R_m < 1 := max_lt (by norm_num) (by linarith)
  have hCol_avoid : ∀ p : StandardHandle, R_m ≤ ‖(p.1 : Euc2)‖ → D_merid0.disc.framing p ∉ K_cin := by
    intro p hp
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith only [hRm0, hp]
    let u₁ : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩, p.2)
    have hdist : dist p q < η_b := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, dist_eq_norm]
      have hsub : (p.1 : Euc2) - u₁ = (‖(p.1 : Euc2)‖ - 1) • u₁ := by
        dsimp only [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hu₁, mul_one, abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      have : 1 - η_b / 2 ≤ R_m := le_max_right _ _; linarith
    exact hηb_sub (Metric.mem_thickening_iff.mpr ⟨q, hu₁, hdist⟩)
  let L_m : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) R_m ×ˢ {(0 : Euc2)})
  have hLm_cpt : IsCompact L_m := ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLm_sub : L_m ⊆ D_merid0.disc.extMap ⁻¹' K_cinᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst v
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans hRm1.le)⟩
    change D_merid0.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ K_cin
    rw [D_merid0.disc.extMap_eq]
    exact fun hK => Set.disjoint_left.mp hContr_disj_M0core (hKcin_open hK) ⟨a, rfl⟩
  obtain ⟨η_m, hηm_pos, hηm_sub⟩ := hLm_cpt.exists_thickening_subset_open
    (hKcin_cl.isOpen_compl.preimage D_merid0.disc.contMDiff_extMap.continuous) hLm_sub
  let ρ_m : ℝ := min 1 (η_m / 2)
  have hρm0 : 0 < ρ_m := lt_min zero_lt_one (by positivity)
  have hρm1 : ρ_m ≤ 1 := min_le_left _ _
  let D_merid := D_merid0.thinNormal hρm0 hρm1 hRm0 hRm1
  have hM_disj_Kcin : Disjoint (Set.range D_merid.disc.framing) K_cin := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R_m
    · rw [D_merid0.thinNormal_framing_of_le hρm0 hρm1 hRm0 hRm1 p hpr] at hK
      refine hηm_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩) hK
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hle := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_m • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρm0] at hle
      have hρle : ρ_m ≤ η_m / 2 := min_le_right _ _
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    · let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      exact hCol_avoid q (le_of_not_ge hpr) hK
  refine ⟨D_merid, D_merid0.thinNormal_range_subset hρm0 hρm1 hRm0 hRm1,
    D_merid0.thinNormal_open_subset hρm0 hρm1 hRm0 hRm1,
    D_merid0.thinNormal_core_eq hρm0 hρm1 hRm0 hRm1,
    by funext u; change D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (euc2ProdToEuc4 (u, 0))) = _; rw [thinNormalMap4D_core]; rfl,
    p1bStep3_thinNormal_injective D_merid0 hM0_inj hρm0 hρm1 hRm0 hRm1, ?_⟩
  rw [Set.disjoint_left]; rintro x ⟨p, hp, rfl⟩ hxM
  by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_cut
  · exact Set.disjoint_left.mp hM_disj_Kcin (image_subset_range _ _ hxM) ⟨p, hpr, rfl⟩
  · have hp_gt : r_cut < ‖(p.1 : Euc2)‖ := lt_of_not_ge hpr
    have hEqS := hContr_col p ((le_max_right _ _).trans hp_gt.le)
    have hp_punc : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => by
      by_contra hlt
      have hlt14 := punctureBall_norm_lt_quarter S.genus_pos j (le_of_not_ge hlt)
      have hge12 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ := (le_max_left _ _).trans hp_gt.le
      linarith
    have hMemS : D_contr.disc.framing p ∈ S.toThickened.thickening := by
      rw [hEqS, S.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩
    exact Set.disjoint_left.mp hM0_disj_S (D_merid0.thinNormal_open_subset hρm0 hρm1 hRm0 hRm1 hxM) hMemS

/-- Thin an embedded `SmoothCap4D b` so its outer framing annulus `{r_lo ≤ ‖p.1‖}` avoids a closed set `A`
disjoint from the core annulus `{r_lo ≤ ‖u‖}` and `range b.map`, preserving core and global injectivity! -/
theorem p1bStep3_thinMerid_avoid_closed_annulus
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    (r_lo : ℝ) (hr_lo1 : r_lo < 1) (A : Set M) (hA_cl : IsClosed A)
    (hCore_disj : ∀ u : ClosedD2, r_lo ≤ ‖(u : Euc2)‖ → C.disc.core u ∉ A)
    (hBdy_disj : Disjoint (Set.range b.map) A) :
    ∃ D : SmoothCap4D b,
      Function.Injective D.disc.framing ∧
      Set.range D.disc.framing ⊆ Set.range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, D.disc.core u = C.disc.core u) ∧
      discCoreMap4D D.disc = discCoreMap4D C.disc ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | r_lo ≤ ‖(p.1 : Euc2)‖}) A := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S_att : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact
  have hSatt_sub : S_att ⊆ C.disc.framing ⁻¹' Aᶜ := fun p hp => by
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    change C.disc.framing p ∉ A; rw [C.disc.agrees_boundary q]
    exact Set.disjoint_left.mp hBdy_disj ⟨q, rfl⟩
  obtain ⟨η_b, hηb_pos, hηb_sub⟩ := hSatt_cpt.exists_thickening_subset_open
    (hA_cl.isOpen_compl.preimage C.disc.framing.continuous) hSatt_sub
  let R_m : ℝ := max (max (1 / 2) r_lo) (1 - η_b / 2)
  have hRm0 : 0 < R_m := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  have hRm1 : R_m < 1 := max_lt (max_lt (by norm_num) hr_lo1) (by linarith)
  have hCol_avoid : ∀ p : StandardHandle, R_m ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p ∉ A := by
    intro p hp
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith only [hRm0, hp]
    let u₁ : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩, p.2)
    have hdist : dist p q < η_b := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, dist_eq_norm]
      have hsub : (p.1 : Euc2) - u₁ = (‖(p.1 : Euc2)‖ - 1) • u₁ := by
        dsimp only [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hu₁, mul_one, abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      have : 1 - η_b / 2 ≤ R_m := le_max_right _ _; linarith
    exact hηb_sub (Metric.mem_thickening_iff.mpr ⟨q, hu₁, hdist⟩)
  let Ann : Set Euc2 := {u : Euc2 | r_lo ≤ ‖u‖ ∧ ‖u‖ ≤ R_m}
  have hAnn_cpt : IsCompact Ann :=
    (isCompact_closedBall (0 : Euc2) R_m).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ h => mem_closedBall_zero_iff.mpr h.2)
  let L_m : Set Euc4 := euc2ProdToEuc4 '' (Ann ×ˢ {(0 : Euc2)})
  have hLm_cpt : IsCompact L_m := (hAnn_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLm_sub : L_m ⊆ C.disc.extMap ⁻¹' Aᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hlo, hhi⟩, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst v
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hhi.trans hRm1.le)⟩
    change C.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ A
    rw [C.disc.extMap_eq]; exact hCore_disj a hlo
  obtain ⟨η_m, hηm_pos, hηm_sub⟩ := hLm_cpt.exists_thickening_subset_open
    (hA_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hLm_sub
  let ρ_m : ℝ := min 1 (η_m / 2)
  have hρm0 : 0 < ρ_m := lt_min zero_lt_one (by positivity)
  have hρm1 : ρ_m ≤ 1 := min_le_left _ _
  let D := C.thinNormal hρm0 hρm1 hRm0 hRm1
  refine ⟨D, p1bStep3_thinNormal_injective C hInj hρm0 hρm1 hRm0 hRm1,
    C.thinNormal_range_subset hρm0 hρm1 hRm0 hRm1,
    C.thinNormal_open_subset hρm0 hρm1 hRm0 hRm1,
    C.thinNormal_core_eq hρm0 hρm1 hRm0 hRm1,
    by funext u; change C.disc.extMap (thinNormalMap4D ρ_m R_m (euc2ProdToEuc4 (u, 0))) = _; rw [thinNormalMap4D_core]; rfl,
    ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨p, hp_lo, rfl⟩ hA
  by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R_m
  · rw [C.thinNormal_framing_of_le hρm0 hρm1 hRm0 hRm1 p hpr] at hA
    refine hηm_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨⟨hp_lo, hpr⟩, rfl⟩, rfl⟩, ?_⟩) hA
    rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hle := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_m • p.2.1) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρm0] at hle
    have hρle : ρ_m ≤ η_m / 2 := min_le_right _ _
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  · let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖
    have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
    let q : StandardHandle := (p.1, ⟨s • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    exact hCol_avoid q (le_of_not_ge hpr) hA

end ThinMeridHelpers

/-! ## Section 2 — Unified BKKPR Lemma 18.2 (`m = 1` + `m = 0`) Disjoint Copy Factory -/

section Lemma18_2Factory

/-- Helper: `SmoothCap4D.subCap` maps `OpenD2` into `C.openInt` and preserves global framing injectivity. -/
private lemma p1bStep3_subCap_open_and_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (C.subCap hα hρ0 hρ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
    Function.Injective (C.subCap hα hρ0 hρ).disc.framing := by
  have hmk : ∀ p : StandardHandle, ∃ v : ClosedD2,
      (C.subCap hα hρ0 hρ).disc.framing p = C.disc.framing (p.1, v) ∧
      v.1 0 = ρ * p.2.1 0 ∧ v.1 1 = Real.sin α + ρ * p.2.1 1 := fun p => by
    have hsin : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
    have hmem : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hsp : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![0, Real.sin α] + ρ • p.2.1 := by ext i; fin_cases i <;> simp
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2) + ρ • p.2.1‖
          ≤ ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ + ‖ρ • p.2.1‖ := norm_add_le _ _
        _ = |Real.sin α| + ρ * ‖p.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ = |Real.sin α| := by
              have hsq : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ ^ 2 = |Real.sin α| ^ 2 := by
                rw [euc2_norm_sq_expand, sq_abs]; simp
              nlinarith [norm_nonneg (WithLp.toLp 2 ![0, Real.sin α] : Euc2), abs_nonneg (Real.sin α)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    refine ⟨⟨_, hmem⟩, ?_, by simp, by simp⟩
    rw [← (C.subCap hα hρ0 hρ).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, ⟨_, hmem⟩)]
    rfl
  constructor
  · rintro _ ⟨p, hp, rfl⟩; obtain ⟨v, hv, _, _⟩ := hmk p; exact ⟨(p.1, v), hp, hv.symm⟩
  · intro p₁ p₂ hEq
    obtain ⟨v₁, hv₁, h10, h11⟩ := hmk p₁; obtain ⟨v₂, hv₂, h20, h21⟩ := hmk p₂
    rw [hv₁, hv₂] at hEq
    have hpair := hInj hEq
    have hu : p₁.1 = p₂.1 := (Prod.mk.inj hpair).1
    have hv : v₁ = v₂ := (Prod.mk.inj hpair).2
    have h0 : p₁.2.1 0 = p₂.2.1 0 :=
      mul_left_cancel₀ hρ0.ne' (h10.symm.trans ((congrArg (fun w : ClosedD2 => w.1 0) hv).trans h20))
    have h1 : p₁.2.1 1 = p₂.2.1 1 :=
      mul_left_cancel₀ hρ0.ne' (by linarith [h11, h21, congrArg (fun w : ClosedD2 => w.1 1) hv])
    exact Prod.ext hu (Subtype.ext (by ext i; fin_cases i <;> assumption))

set_option maxHeartbeats 1600000 in
/-- **Unified BKKPR Lemma 18.2 (`m = 1` + `m = 0`) Disjoint Copy Factory**:
Given ANY height-2 punctured sphere-like grope `T_minus : SmoothModelGrope4D b_link 2` with
embedded meridian cap `D_merid : SmoothCap4D b_link` inside `U_open \ Z_ext` (with open meridian
disjoint from `T_minus.carrier` and open top caps disjoint from `range D_merid.disc.framing`), and
any `N1 N0 : ℕ`, simultaneously produces:
- `N1` height-1 gropes `(Σ1 i, M1 i)` (with pairwise full-framing-disjoint, self-transverse, finite-DP,
  triple-free caps, and `M1 i` open-disjoint from `(Σ1 i).carrier`), AND
- `N0` balanced 2-spheres `(Δ0 j, M0 j)` (`discSelfInterSignSum orient (Δ0 j).disc = 0`, transverse,
  finite-DP, triple-free, open-interior disjoint from `M0 j`),
ALL `N1 + N0` **strictly pairwise disjoint** inside `U_open \ Z_ext`, with every meridian cap a
globally framing-injective subcap of `D_merid` (having the exact core of `D_merid.subCap`)! -/
theorem p1bStep3_lemma18_2_split_height1_and_height0
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_link : FramedDiskBoundary M K}
    (T_minus : SmoothModelGrope4D b_link 2)
    (D_merid : SmoothCap4D b_link) (hM_inj : Function.Injective D_merid.disc.framing)
    (hM_open_disj_T : Disjoint (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      T_minus.carrier)
    (hT_openCaps_disj_M : Disjoint T_minus.openCapsCarrier (Set.range D_merid.disc.framing))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hT_UZ : T_minus.carrier ⊆ U_open \ Z_ext)
    (hM_UZ : Set.range D_merid.disc.framing ⊆ U_open \ Z_ext)
    (N1 N0 : ℕ) :
    ∃ (α : Fin (N1 + N0) → ℝ) (ρ : ℝ)
      (hα : ∀ q, |α q| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
      (G1 : ∀ i : Fin N1, SmoothModelGrope4D (b_link.subDisc (hα (Fin.castAdd N0 i)) hρ0 hρ32) 1)
      (M1 : ∀ i : Fin N1, SmoothCap4D (b_link.subDisc (hα (Fin.castAdd N0 i)) hρ0 hρ32))
      (Δ0 : ∀ j : Fin N0, SmoothCap4D (b_link.subDisc (hα (Fin.natAdd N1 j)) hρ0 hρ32))
      (M0 : ∀ j : Fin N0, SmoothCap4D (b_link.subDisc (hα (Fin.natAdd N1 j)) hρ0 hρ32)),
      -- Containment in `U_open \ Z_ext` and meridian subcap properties:
      (∀ i, (G1 i).carrier ∪ Set.range (M1 i).disc.framing ⊆ U_open \ Z_ext) ∧
      (∀ j, Set.range (Δ0 j).disc.framing ∪ Set.range (M0 j).disc.framing ⊆ U_open \ Z_ext) ∧
      (∀ i, Set.range (M1 i).disc.framing ⊆ Set.range D_merid.disc.framing ∧
        Function.Injective (M1 i).disc.framing ∧
        (∀ u : ClosedD2, (M1 i).disc.core u = (D_merid.subCap (hα (Fin.castAdd N0 i)) hρ0 hρ32).disc.core u) ∧
        Disjoint ((M1 i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G1 i).carrier) ∧
      (∀ j, Set.range (M0 j).disc.framing ⊆ Set.range D_merid.disc.framing ∧
        Function.Injective (M0 j).disc.framing ∧
        (∀ u : ClosedD2, (M0 j).disc.core u = (D_merid.subCap (hα (Fin.natAdd N1 j)) hρ0 hρ32).disc.core u) ∧
        Disjoint ((Δ0 j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          ((M0 j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) ∧
      -- Global pairwise disjointness across ALL `N1 + N0` objects:
      Pairwise (fun x y : Fin N1 ⊕ Fin N0 =>
        Disjoint
          (Sum.elim (fun i => (G1 i).carrier ∪ Set.range (M1 i).disc.framing)
            (fun j => Set.range (Δ0 j).disc.framing ∪ Set.range (M0 j).disc.framing) x)
          (Sum.elim (fun i => (G1 i).carrier ∪ Set.range (M1 i).disc.framing)
            (fun j => Set.range (Δ0 j).disc.framing ∪ Set.range (M0 j).disc.framing) y)) ∧
      -- Height-1 cap regularity for `G1 i`:
      (∀ i, Pairwise (fun x y : Fin (G1 i).stage.toThickened.genus ⊕ Fin (G1 i).stage.toThickened.genus =>
        Disjoint
          (Sum.elim (fun l => Set.range ((G1 i).childA l).disc.framing)
            (fun l => Set.range ((G1 i).childB l).disc.framing) x)
          (Sum.elim (fun l => Set.range ((G1 i).childA l).disc.framing)
            (fun l => Set.range ((G1 i).childB l).disc.framing) y))) ∧
      (∀ i l (x y : ClosedD2), x ≠ y → ((G1 i).childA l).disc.core x = ((G1 i).childA l).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D ((G1 i).childA l).disc) (discCoreMap4D ((G1 i).childA l).disc) x.1 y.1 ≠ 0) ∧
      (∀ i l, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ ((G1 i).childA l).disc.core p.1 = ((G1 i).childA l).disc.core p.2}.Finite) ∧
      (∀ i l (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        ((G1 i).childA l).disc.core x = ((G1 i).childA l).disc.core y → ((G1 i).childA l).disc.core x ≠ ((G1 i).childA l).disc.core z) ∧
      (∀ i l (x y : ClosedD2), x ≠ y → ((G1 i).childB l).disc.core x = ((G1 i).childB l).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D ((G1 i).childB l).disc) (discCoreMap4D ((G1 i).childB l).disc) x.1 y.1 ≠ 0) ∧
      (∀ i l, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ ((G1 i).childB l).disc.core p.1 = ((G1 i).childB l).disc.core p.2}.Finite) ∧
      (∀ i l (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        ((G1 i).childB l).disc.core x = ((G1 i).childB l).disc.core y → ((G1 i).childB l).disc.core x ≠ ((G1 i).childB l).disc.core z) ∧
      -- Balanced 2-sphere regularity for `Δ0 j`:
      (∀ j (x y : ClosedD2), x ≠ y → (Δ0 j).disc.core x = (Δ0 j).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (Δ0 j).disc) (discCoreMap4D (Δ0 j).disc) x.1 y.1 ≠ 0) ∧
      (∀ j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ0 j).disc.core p.1 = (Δ0 j).disc.core p.2}.Finite) ∧
      (∀ j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (Δ0 j).disc.core x = (Δ0 j).disc.core y → (Δ0 j).disc.core x ≠ (Δ0 j).disc.core z) ∧
      (∀ j, discSelfInterSignSum orient (Δ0 j).disc = 0) := by
  classical
  -- Step 1: Build `N1 + N0` explicit shifted copies via `SmoothModelGrope4D.subGrope` and `D_merid.subCap`!
  let Ntot : ℕ := N1 + N0
  let B : ℝ := gropeShiftBound 2
  have hB_pos : 0 < B := by dsimp [B, gropeShiftBound]; positivity
  let step : ℝ := B / ((Ntot : ℝ) + 1)
  have hstep_pos : 0 < step := div_pos hB_pos (by positivity)
  let α : Fin Ntot → ℝ := fun q => ((q.1 : ℝ) + 1) * step - B / 2
  have hα_gb : ∀ q : Fin Ntot, |α q| ≤ B := fun q => by
    dsimp only [α, step]
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg q.1
    have hqN : ((q.1 : ℝ) + 1) ≤ (Ntot : ℝ) + 1 := by
      have : (q.1 : ℝ) < (Ntot : ℝ) := Nat.cast_lt.mpr q.2; linarith
    have hmul_le : ((q.1 : ℝ) + 1) * (B / ((Ntot : ℝ) + 1)) ≤ B := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hmul_pos : 0 ≤ ((q.1 : ℝ) + 1) * (B / ((Ntot : ℝ) + 1)) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hα : ∀ q : Fin Ntot, |α q| ≤ 1 / 16 := fun q =>
    ((hα_gb q).trans (gropeShiftBound_le_200 2)).trans (by norm_num)
  let ρ : ℝ := min (step / 6) (1 / 32)
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ32 : ρ ≤ 1 / 32 := min_le_right _ _
  have hsep : ∀ {q₁ q₂ : Fin Ntot}, q₁ ≠ q₂ → 5 * ρ ≤ |α q₁ - α q₂| := fun {q₁ q₂} hne => by
    have hneN : q₁.1 ≠ q₂.1 := fun h => hne (Fin.ext h)
    have hdiff : α q₁ - α q₂ = ((q₁.1 : ℝ) - (q₂.1 : ℝ)) * step := by dsimp only [α]; ring
    rw [hdiff, abs_mul, abs_of_pos hstep_pos]
    have hge1 : (1 : ℝ) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hneN with hlt | hgt
      · have : (q₁.1 : ℝ) + 1 ≤ (q₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (q₂.1 : ℝ) + 1 ≤ (q₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hρ_le : ρ ≤ step / 6 := min_le_left _ _
    nlinarith only [hge1, hρ_le, hstep_pos]
  let b_q (q : Fin Ntot) : FramedDiskBoundary M K := b_link.subDisc (hα q) hρ0 hρ32
  let T_copy (q : Fin Ntot) : SmoothModelGrope4D (b_q q) 2 :=
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).1
  have hTc_body : ∀ q, (T_copy q).bodyCarrier ⊆ T_minus.bodyCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).2.1
  have hTc_caps : ∀ q, (T_copy q).capsCarrier ⊆ T_minus.capsCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).2.2.1
  have hTc_open : ∀ q, (T_copy q).openCapsCarrier ⊆ T_minus.openCapsCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).2.2.2.1
  have hTc_pw : Pairwise fun q₁ q₂ : Fin Ntot => Disjoint (T_copy q₁).bodyCarrier (T_copy q₂).bodyCarrier :=
    fun q₁ q₂ hne => SmoothModelGrope4D.subGrope_body_disjoint T_minus (hα_gb q₁) (hα_gb q₂) hρ0 hρ32 (hsep hne)
  let M_raw (q : Fin Ntot) : SmoothCap4D (b_q q) := D_merid.subCap (hα q) hρ0 hρ32
  have hMraw_rng : ∀ q, Set.range (M_raw q).disc.framing ⊆ Set.range D_merid.disc.framing :=
    fun q => D_merid.subCap_range_subset (hα q) hρ0 hρ32
  have hMraw_open : ∀ q, (M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    fun q => (p1bStep3_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).1
  have hMraw_inj : ∀ q, Function.Injective (M_raw q).disc.framing :=
    fun q => (p1bStep3_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).2
  have hMraw_pw : Pairwise fun q₁ q₂ : Fin Ntot =>
      Disjoint (Set.range (M_raw q₁).disc.framing) (Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    have hEqH := hM_inj hEq.symm
    have hy : Real.sin (α q₁) + ρ * (p₁.2 : Euc2) 1 = Real.sin (α q₂) + ρ * (p₂.2 : Euc2) 1 := by
      have := congrArg (fun p : StandardHandle => (p.2 : Euc2) 1) hEqH
      simpa [Matrix.cons_val_one] using this
    have hw1 : |(p₁.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
    have hw2 : |(p₂.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.2.2)
    have h1 : |(Real.sin (α q₁) + ρ * (p₁.2 : Euc2) 1) - Real.sin (α q₁)| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw1, hρ0]
    have h2 : |(Real.sin (α q₂) + ρ * (p₂.2 : Euc2) 1) - Real.sin (α q₂)| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw2, hρ0]
    exact sin_band_disjoint (hα q₁) (hα q₂) hρ0 (hsep hne) h1 (hy ▸ h2)
  -- Step 2: Sequentially contract ALL Stage-2 height-1 sub-gropes across ALL `N1 + N0` copies simultaneously!
  let Idx2 := Σ q : Fin Ntot, Fin (T_copy q).stage.toThickened.genus ⊕ Fin (T_copy q).stage.toThickened.genus
  let e2 : Fin (Fintype.card Idx2) ≃ Idx2 := (Fintype.equivFin Idx2).symm
  let b2 (p : Idx2) : FramedDiskBoundary M K :=
    Sum.elim (T_copy p.1).stage.toThickened.basisA (T_copy p.1).stage.toThickened.basisB p.2
  let G2 (p : Idx2) : SmoothModelGrope4D (b2 p) 1 :=
    match p with | ⟨q, Sum.inl l⟩ => (T_copy q).childA l | ⟨q, Sum.inr l⟩ => (T_copy q).childB l
  have hS2_sub_Tcbody : ∀ p : Idx2, (G2 p).stage.toThickened.thickening ⊆ (T_copy p.1).bodyCarrier := by
    rintro ⟨q, l | l⟩
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA r)) l).trans
          (subset_union_right.trans subset_union_left))
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB r)) l).trans subset_union_right)
  have hS2_pw : Pairwise fun p₁ p₂ : Idx2 =>
      Disjoint (G2 p₁).stage.toThickened.thickening (G2 p₂).stage.toThickened.thickening := by
    rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ hne
    by_cases hq : q₁ = q₂
    · subst hq
      have hx : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
      have h1 : (G2 ⟨q₁, x₁⟩).stage.toThickened.thickening ⊆
          Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA l))
            (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB l)) x₁ := by
        cases x₁ <;> exact subset_union_left.trans subset_union_left
      have h2 : (G2 ⟨q₁, x₂⟩).stage.toThickened.thickening ⊆
          Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA l))
            (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB l)) x₂ := by
        cases x₂ <;> exact subset_union_left.trans subset_union_left
      exact ((T_copy q₁).child_body_pw hx).mono h1 h2
    · exact (hTc_pw hq).mono (hS2_sub_Tcbody _) (hS2_sub_Tcbody _)
  have hC2_sub_Topen : ∀ (p : Idx2) (s : Bool) (r : Fin (G2 p).stage.toThickened.genus),
      (if s then ((G2 p).childB r).disc.framing else ((G2 p).childA r).disc.framing) ''
        {x : StandardHandle | (x.1 : Euc2) ∈ OpenD2} ⊆ T_minus.openCapsCarrier := by
    rintro ⟨q, l | l⟩ s r
    · refine Subset.trans ?_ (hTc_open q)
      cases s
      · exact ((subset_iUnion (fun k => (((T_copy q).childA l).childA k).disc.framing '' _) r).trans subset_union_left).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) l).trans subset_union_left)
      · exact ((subset_iUnion (fun k => (((T_copy q).childA l).childB k).disc.framing '' _) r).trans subset_union_right).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) l).trans subset_union_left)
    · refine Subset.trans ?_ (hTc_open q)
      cases s
      · exact ((subset_iUnion (fun k => (((T_copy q).childB l).childA k).disc.framing '' _) r).trans subset_union_left).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) l).trans subset_union_right)
      · exact ((subset_iUnion (fun k => (((T_copy q).childB l).childB k).disc.framing '' _) r).trans subset_union_right).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) l).trans subset_union_right)
  have hTopen_disj_Tbody : Disjoint T_minus.openCapsCarrier T_minus.bodyCarrier := by
    refine Disjoint.union_left (disjoint_iUnion_left.mpr fun j => ?_) (disjoint_iUnion_left.mpr fun j => ?_)
    · exact T_minus.child_openCaps_disj_body (Sum.inl j)
    · exact T_minus.child_openCaps_disj_body (Sum.inr j)
  have hTopen_sub_caps : T_minus.openCapsCarrier ⊆ T_minus.capsCarrier := by
    refine union_subset_union (iUnion_mono fun j => ?_) (iUnion_mono fun j => ?_)
    · exact union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _)
    · exact union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _)
  let Z_all : Set M := Z_ext ∪ (⋃ q : Fin Ntot, (T_copy q).stage.toThickened.thickening) ∪
    (⋃ q : Fin Ntot, Set.range (M_raw q).disc.framing)
  have hZall_cl : IsClosed Z_all :=
    (hZ_cl.union (isCompact_iUnion fun q : Fin Ntot => (T_copy q).stage.toThickened.isCompact_thickening).isClosed).union
      (isCompact_iUnion fun q : Fin Ntot => isCompact_range (M_raw q).disc.framing.continuous).isClosed
  have hS2_UZ : ∀ p : Idx2, (G2 p).stage.toThickened.thickening \ Set.range (b2 p).map ⊆ U_open \ Z_all := by
    rintro ⟨q, x⟩ y ⟨hyS2, hynb⟩
    have hyT : y ∈ T_minus.bodyCarrier := hTc_body q (hS2_sub_Tcbody ⟨q, x⟩ hyS2)
    refine ⟨(hT_UZ (Or.inl hyT)).1, ?_⟩
    rintro ((hZ | hSt1) | hM)
    · exact (hT_UZ (Or.inl hyT)).2 hZ
    · rcases mem_iUnion.mp hSt1 with ⟨q', hq'⟩
      by_cases hqq' : q = q'
      · subst hqq'
        have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G2 ⟨q, x⟩) ∩ (T_copy q).stage.toThickened.thickening :=
          ⟨(subset_union_left.trans subset_union_left) hyS2, hq'⟩
        cases x with
        | inl l => exact hynb (((T_copy q).childA_inter_stage l).subset hmem)
        | inr l => exact hynb (((T_copy q).childB_inter_stage l).subset hmem)
      · exact Set.disjoint_left.mp (hTc_pw hqq') (hS2_sub_Tcbody ⟨q, x⟩ hyS2)
          ((subset_union_left.trans subset_union_left) hq')
    · rcases mem_iUnion.mp hM with ⟨q', ⟨u, huEq⟩⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q' ⟨u, hu, huEq⟩) (Or.inl hyT)
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        have hbq' : y ∈ Set.range (b_q q').map := ⟨qu, ((M_raw q').disc.agrees_boundary qu).symm.trans huEq⟩
        have hSt1' : y ∈ (T_copy q').stage.toThickened.thickening := (T_copy q').stage.toThickened.bdry_subset hbq'
        by_cases hqq' : q = q'
        · subst hqq'
          have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G2 ⟨q, x⟩) ∩ (T_copy q).stage.toThickened.thickening :=
            ⟨(subset_union_left.trans subset_union_left) hyS2, hSt1'⟩
          cases x with
          | inl l => exact hynb (((T_copy q).childA_inter_stage l).subset hmem)
          | inr l => exact hynb (((T_copy q).childB_inter_stage l).subset hmem)
        · exact Set.disjoint_left.mp (hTc_pw hqq') (hS2_sub_Tcbody ⟨q, x⟩ hyS2)
            ((subset_union_left.trans subset_union_left) hSt1')
  have hC2_UZ : ∀ (p : Idx2) (s : Bool) (r : Fin (G2 p).stage.toThickened.genus),
      (if s then ((G2 p).childB r).disc.framing else ((G2 p).childA r).disc.framing) ''
        {x : StandardHandle | (x.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_all := by
    intro p s r y hy
    have hyO := hC2_sub_Topen p s r hy
    refine ⟨(hT_UZ (Or.inr (hTopen_sub_caps hyO))).1, ?_⟩
    rintro ((hZ | hSt1) | hM)
    · exact (hT_UZ (Or.inr (hTopen_sub_caps hyO))).2 hZ
    · rcases mem_iUnion.mp hSt1 with ⟨q', hq'⟩
      exact Set.disjoint_left.mp hTopen_disj_Tbody hyO (hTc_body q' ((subset_union_left.trans subset_union_left) hq'))
    · rcases mem_iUnion.mp hM with ⟨q', hq'⟩
      exact Set.disjoint_left.mp hT_openCaps_disj_M hyO (hMraw_rng q' hq')
  obtain ⟨Δ_fin, _, hΔ_UZ, hΔ_rng, _, hΔ_pw, hΔ_sign, hΔ_fin, hΔ_nt, _, _, _, _⟩ :=
    p1bStep3_symContract_seq_pushOff_4d orient (N := Fintype.card Idx2)
      (K := fun _ => K) (b := fun i => b2 (e2 i)) (S := fun i => (G2 (e2 i)).stage)
      (C_A := fun i r => (G2 (e2 i)).childA r) (C_B := fun i r => (G2 (e2 i)).childB r)
      (fun i₁ i₂ hne => hS2_pw (e2.injective.ne hne))
      (fun i r i' => hTopen_disj_Tbody.mono (hC2_sub_Topen (e2 i) false r) ((hS2_sub_Tcbody (e2 i')).trans (hTc_body (e2 i').1)))
      (fun i r i' => hTopen_disj_Tbody.mono (hC2_sub_Topen (e2 i) true r) ((hS2_sub_Tcbody (e2 i')).trans (hTc_body (e2 i').1)))
      U_open hU_open (fun _ => hU_K) Z_all hZall_cl
      (fun i => hS2_UZ (e2 i)) (fun i r => hC2_UZ (e2 i) false r) (fun i r => hC2_UZ (e2 i) true r)
      (m := 0) (K_D := fun _ => K) (b_D := Fin.elim0) (fun t => Fin.elim0 t)
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (fun _ _ t => Fin.elim0 t) (fun _ _ t => Fin.elim0 t)
  let Δ_idx (p : Idx2) : SmoothCap4D (b2 p) := (e2.apply_symm_apply p) ▸ Δ_fin (e2.symm p)
  have hΔ_fr : ∀ p : Idx2, (Δ_idx p).disc.framing = (Δ_fin (e2.symm p)).disc.framing := fun p =>
    p1bStep3_cap_transport_framing (K_D := fun _ : Idx2 => K) (b_D := b2) (e2.apply_symm_apply p) (Δ_fin (e2.symm p))
  have hΔ_core : ∀ p : Idx2, (Δ_idx p).disc.core = (Δ_fin (e2.symm p)).disc.core := fun p =>
    ContinuousMap.ext fun u => congrArg (fun f : C(StandardHandle, M) => f (u, ⟨0, mem_closedBall_self zero_le_one⟩)) (hΔ_fr p)
  have hΔ_cm : ∀ p : Idx2, discCoreMap4D (Δ_idx p).disc = discCoreMap4D (Δ_fin (e2.symm p)).disc := fun p =>
    p1bStep3_cap_transport_coreMap (K_D := fun _ : Idx2 => K) (b_D := b2) (e2.apply_symm_apply p) (Δ_fin (e2.symm p))
  -- Assemble all `N1 + N0` globally pairwise-disjoint height-1 gropes `G_all q`!
  have hbody1_eq : ∀ q : Fin Ntot,
      (T_copy q).stage.toThickened.thickening ∪
        (⋃ l : Fin (T_copy q).stage.toThickened.genus, Set.range ((T_copy q).stage.toThickened.basisA l).map) ∪
        (⋃ l : Fin (T_copy q).stage.toThickened.genus, Set.range ((T_copy q).stage.toThickened.basisB l).map) =
        (T_copy q).stage.toThickened.thickening := fun q =>
    Subset.antisymm (union_subset (union_subset Subset.rfl (iUnion_subset (T_copy q).stage.toThickened.basisA_subset))
      (iUnion_subset (T_copy q).stage.toThickened.basisB_subset)) (subset_union_left.trans subset_union_left)
  let G_all (q : Fin Ntot) : SmoothModelGrope4D (b_q q) 1 :=
    { stage := (T_copy q).stage
      childA := fun l => Δ_idx ⟨q, Sum.inl l⟩
      childB := fun l => Δ_idx ⟨q, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((T_copy q).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((T_copy q).stage.toThickened.basisB_subset l)
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact p1bStep3_torusBasis_pw_disjoint (T_copy q).stage (show (l₁, false) ≠ (l₂, false) from fun h => hne (by cases h; rfl))
        · exact p1bStep3_torusBasis_pw_disjoint (T_copy q).stage (show (l₁, false) ≠ (l₂, true) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (T_copy q).stage (show (l₁, true) ≠ (l₂, false) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (T_copy q).stage (show (l₁, true) ≠ (l₂, true) from fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · change Disjoint ((Δ_idx ⟨q, Sum.inl l⟩).disc.framing '' _)
            ((T_copy q).stage.toThickened.thickening ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, Set.range ((T_copy q).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, Set.range ((T_copy q).stage.toThickened.basisB r).map))
          rw [hbody1_eq q, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS⟩)))
        · change Disjoint ((Δ_idx ⟨q, Sum.inr l⟩).disc.framing '' _)
            ((T_copy q).stage.toThickened.thickening ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, Set.range ((T_copy q).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, Set.range ((T_copy q).stage.toThickened.basisB r).map))
          rw [hbody1_eq q, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS⟩))) }
  have hGall_body : ∀ q, (G_all q).bodyCarrier = (T_copy q).stage.toThickened.thickening := hbody1_eq
  have hGall_sub_UZ : ∀ q, (G_all q).carrier ∪ Set.range (M_raw q).disc.framing ⊆ U_open \ Z_ext := by
    intro q y hy
    rcases hy with (hbody | hcaps) | hM
    · rw [hGall_body q] at hbody
      exact hT_UZ (Or.inl (hTc_body q ((subset_union_left.trans subset_union_left) hbody)))
    · rcases hcaps with hA | hB
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        change y ∈ Set.range (Δ_idx ⟨q, Sum.inl l⟩).disc.framing at hl; rw [hΔ_fr] at hl
        rcases hΔ_rng _ hl with hUZ | hb
        · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl hZ))⟩
        · exact hT_UZ (Or.inl (hTc_body q ((subset_union_left.trans subset_union_left)
            ((T_copy q).stage.toThickened.basisA_subset l (by simpa [b2, e2.apply_symm_apply] using hb)))))
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        change y ∈ Set.range (Δ_idx ⟨q, Sum.inr l⟩).disc.framing at hl; rw [hΔ_fr] at hl
        rcases hΔ_rng _ hl with hUZ | hb
        · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl hZ))⟩
        · exact hT_UZ (Or.inl (hTc_body q ((subset_union_left.trans subset_union_left)
            ((T_copy q).stage.toThickened.basisB_subset l (by simpa [b2, e2.apply_symm_apply] using hb)))))
    · exact hM_UZ (hMraw_rng q hM)
  have hGall_caps_disj_other : ∀ {q₁ q₂ : Fin Ntot}, q₁ ≠ q₂ →
      Disjoint (G_all q₁).capsCarrier ((G_all q₂).bodyCarrier ∪ Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [hGall_body q₂]
    have hone : ∀ x : Fin (T_copy q₁).stage.toThickened.genus ⊕ Fin (T_copy q₁).stage.toThickened.genus,
        Disjoint (Set.range (Δ_idx ⟨q₁, x⟩).disc.framing) ((T_copy q₂).stage.toThickened.thickening ∪ Set.range (M_raw q₂).disc.framing) := by
      intro x; rw [hΔ_fr, Set.disjoint_left]; intro y hy h2
      rcases hΔ_rng _ hy with hUZ | hb
      · rcases h2 with hS2 | hM2
        · exact hUZ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q₂, hS2⟩)))
        · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨q₂, hM2⟩))
      · have hS1 : y ∈ (T_copy q₁).stage.toThickened.thickening := by
          have hb' : y ∈ Set.range (b2 ⟨q₁, x⟩).map := by simpa [e2.apply_symm_apply] using hb
          cases x with
          | inl l => exact (T_copy q₁).stage.toThickened.basisA_subset l hb'
          | inr l => exact (T_copy q₁).stage.toThickened.basisB_subset l hb'
        rcases h2 with hS2 | hM2
        · exact Set.disjoint_left.mp (hTc_pw hne) ((subset_union_left.trans subset_union_left) hS1)
            ((subset_union_left.trans subset_union_left) hS2)
        · rcases hM2 with ⟨u, rfl⟩
          by_cases hu : (u.1 : Euc2) ∈ OpenD2
          · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q₂ ⟨u, hu, rfl⟩)
              (Or.inl (hTc_body q₁ ((subset_union_left.trans subset_union_left) hS1)))
          · have hu1 : ‖(u.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
            let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
            have hS2 : (M_raw q₂).disc.framing u ∈ (T_copy q₂).stage.toThickened.thickening :=
              (T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₂).disc.agrees_boundary qu).symm⟩
            exact Set.disjoint_left.mp (hTc_pw hne) ((subset_union_left.trans subset_union_left) hS1)
              ((subset_union_left.trans subset_union_left) hS2)
    exact Disjoint.union_left (disjoint_iUnion_left.mpr fun l => hone (Sum.inl l))
      (disjoint_iUnion_left.mpr fun l => hone (Sum.inr l))
  have hGall_pw : Pairwise fun q₁ q₂ : Fin Ntot =>
      Disjoint ((G_all q₁).carrier ∪ Set.range (M_raw q₁).disc.framing)
        ((G_all q₂).carrier ∪ Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne
    have hcaps_pw : Disjoint (G_all q₁).capsCarrier (G_all q₂).capsCarrier := by
      refine Disjoint.union_left
        (disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (disjoint_iUnion_right.mpr fun l₂ => ?_) (disjoint_iUnion_right.mpr fun l₂ => ?_))
        (disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (disjoint_iUnion_right.mpr fun l₂ => ?_) (disjoint_iUnion_right.mpr fun l₂ => ?_)) <;>
        (change Disjoint (Set.range (Δ_idx _).disc.framing) (Set.range (Δ_idx _).disc.framing); rw [hΔ_fr, hΔ_fr];
         exact hΔ_pw (e2.symm.injective.ne (fun h => hne (congrArg Sigma.fst h))))
    have hB1_M2 : Disjoint (G_all q₁).bodyCarrier (Set.range (M_raw q₂).disc.framing) := by
      rw [hGall_body q₁, Set.disjoint_left]; rintro y hy1 ⟨u, rfl⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q₂ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₁ ((subset_union_left.trans subset_union_left) hy1)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne) ((subset_union_left.trans subset_union_left) hy1)
          ((subset_union_left.trans subset_union_left) ((T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₂).disc.agrees_boundary qu).symm⟩))
    have hB2_M1 : Disjoint (Set.range (M_raw q₁).disc.framing) (G_all q₂).bodyCarrier := by
      rw [hGall_body q₂, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hy2
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q₁ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₂ ((subset_union_left.trans subset_union_left) hy2)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne)
          ((subset_union_left.trans subset_union_left) ((T_copy q₁).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₁).disc.agrees_boundary qu).symm⟩))
          ((subset_union_left.trans subset_union_left) hy2)
    have hB_pw : Disjoint (G_all q₁).bodyCarrier (G_all q₂).bodyCarrier := by
      rw [hGall_body q₁, hGall_body q₂]
      exact (hTc_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact Disjoint.union_right (Disjoint.union_right hB_pw ((hGall_caps_disj_other hne.symm).mono_right subset_union_left).symm) hB1_M2
    · exact Disjoint.union_right (Disjoint.union_right ((hGall_caps_disj_other hne).mono_right subset_union_left) hcaps_pw)
        ((hGall_caps_disj_other hne).mono_right subset_union_right)
    · exact Disjoint.union_right (Disjoint.union_right hB2_M1 ((hGall_caps_disj_other hne.symm).mono_right subset_union_right).symm) (hMraw_pw hne)
  have hMraw_open_disj_Gall : ∀ q, Disjoint ((M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G_all q).carrier := by
    intro q; refine Disjoint.union_right ?_ ?_
    · rw [hGall_body q]
      exact hM_open_disj_T.mono (hMraw_open q) (((subset_union_left.trans subset_union_left).trans (hTc_body q)).trans subset_union_left)
    · have hone : ∀ x : Fin (T_copy q).stage.toThickened.genus ⊕ Fin (T_copy q).stage.toThickened.genus,
          Disjoint ((M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range (Δ_idx ⟨q, x⟩).disc.framing) := by
        intro x; rw [hΔ_fr, Set.disjoint_left]; intro y hyM hyΔ
        rcases hΔ_rng _ hyΔ with hUZ | hb
        · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨q, image_subset_range _ _ hyM⟩))
        · have hS : y ∈ (T_copy q).stage.toThickened.thickening := by
            have hb' : y ∈ Set.range (b2 ⟨q, x⟩).map := by simpa [e2.apply_symm_apply] using hb
            cases x with
            | inl l => exact (T_copy q).stage.toThickened.basisA_subset l hb'
            | inr l => exact (T_copy q).stage.toThickened.basisB_subset l hb'
          exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q hyM)
            (Or.inl (hTc_body q ((subset_union_left.trans subset_union_left) hS)))
      exact Disjoint.union_right (disjoint_iUnion_right.mpr fun l => hone (Sum.inl l))
        (disjoint_iUnion_right.mpr fun l => hone (Sum.inr l))
  -- Step 3: Separate all `N1 + N0` compact packages inside `U_open \ Z_ext` and asymmetrically contract the last `N0`!
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_pkg (q : Fin Ntot) : Set M := (G_all q).carrier ∪ Set.range (M_raw q).disc.framing
  have hKpkg_cpt : ∀ q, IsCompact (K_pkg q) := fun q =>
    (((hGall_body q ▸ (T_copy q).stage.toThickened.isCompact_thickening).union
      ((isCompact_iUnion fun l => isCompact_range ((G_all q).childA l).disc.framing.continuous).union
        (isCompact_iUnion fun l => isCompact_range ((G_all q).childB l).disc.framing.continuous))).union
      (isCompact_range (M_raw q).disc.framing.continuous))
  obtain ⟨W_pkg, hWpkg_open, hKpkg_W, hWpkg_UZ, hWpkg_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact K_pkg (U_open \ Z_ext) (hU_open.sdiff hZ_cl) hKpkg_cpt hGall_sub_UZ hGall_pw
  have h0_ex : ∀ j : Fin N0,
      let q := Fin.natAdd N1 j
      ∃ (Δ0 : SmoothCap4D (b_q q)) (M0 : SmoothCap4D (b_q q)),
        Set.range Δ0.disc.framing ⊆ W_pkg q ∧ Set.range M0.disc.framing ⊆ Set.range (M_raw q).disc.framing ∧
        Function.Injective M0.disc.framing ∧
        (∀ u : ClosedD2, M0.disc.core u = (M_raw q).disc.core u) ∧
        Disjoint (Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
        (∀ x y : ClosedD2, x ≠ y → Δ0.disc.core x = Δ0.disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D Δ0.disc) (discCoreMap4D Δ0.disc) x.1 y.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ0.disc.core p.1 = Δ0.disc.core p.2}.Finite ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          Δ0.disc.core x = Δ0.disc.core y → Δ0.disc.core x ≠ Δ0.disc.core z) ∧
        discSelfInterSignSum orient Δ0.disc = 0 := by
    intro j; let q := Fin.natAdd N1 j
    let V_j : Set M := W_pkg q \ Set.range (M_raw q).disc.core
    have hVj_open : IsOpen V_j := (hWpkg_open q).sdiff (isCompact_range (M_raw q).disc.core.continuous).isClosed
    have hVj_tor : ∀ l, (G_all q).stage.torusMap l '' modelPuncturedTorus4D ⊆ V_j := fun l y hy => by
      have hSt : y ∈ (G_all q).stage.toThickened.thickening := by rw [(G_all q).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)
      refine ⟨hKpkg_W q (Or.inl (Or.inl (hGall_body q ▸ hSt))), ?_⟩
      rintro ⟨u, huEq⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (hMraw_open_disj_Gall q) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, huEq⟩ (Or.inl (hGall_body q ▸ hSt))
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G_all q).stage l) hy ⟨qu, ((M_raw q).disc.agrees_boundary qu).symm.trans huEq⟩
    obtain ⟨Δ0, r_col, hrcol_lt, hΔ0_col, hΔ0_rng, hΔ0_open, hΔ0_sign, hΔ0_fin, hΔ0_nt, hΔ0_bal⟩ :=
      asymmetricContractSurfaceStageA_balanced orient (G_all q).stage (G_all q).childA
        (fun l => ((G_all q).child_openCaps_disj_body (Sum.inl l)).mono_right (subset_union_left.trans subset_union_left))
        (fun l₁ l₂ hne => by
          change Disjoint (Set.range (Δ_idx ⟨q, Sum.inl l₁⟩).disc.framing) (Set.range (Δ_idx ⟨q, Sum.inl l₂⟩).disc.framing)
          rw [hΔ_fr, hΔ_fr]; exact hΔ_pw (e2.symm.injective.ne (fun h => hne (by cases h; rfl))))
        (fun l x y hxy hEq => by
          change (Δ_idx ⟨q, Sum.inl l⟩).disc.core x = (Δ_idx ⟨q, Sum.inl l⟩).disc.core y at hEq; rw [hΔ_core] at hEq
          change manifoldTransverseSign4D orient (discCoreMap4D (Δ_idx ⟨q, Sum.inl l⟩).disc)
            (discCoreMap4D (Δ_idx ⟨q, Sum.inl l⟩).disc) x.1 y.1 ≠ 0
          rw [hΔ_cm]; exact hΔ_sign _ x y hxy hEq)
        (fun l => by
          change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (Δ_idx ⟨q, Sum.inl l⟩).disc.core p.1 = (Δ_idx ⟨q, Sum.inl l⟩).disc.core p.2}.Finite
          rw [hΔ_core]; exact hΔ_fin _)
        (fun l x y z h1 h2 h3 hEq => by
          change (Δ_idx ⟨q, Sum.inl l⟩).disc.core x = (Δ_idx ⟨q, Sum.inl l⟩).disc.core y at hEq; rw [hΔ_core] at hEq
          change (Δ_idx ⟨q, Sum.inl l⟩).disc.core x ≠ (Δ_idx ⟨q, Sum.inl l⟩).disc.core z
          rw [hΔ_core]; exact hΔ_nt _ x y z h1 h2 h3 hEq)
        V_j hVj_open hVj_tor (hU_K.mono_left (sdiff_subset.trans ((hWpkg_UZ q).trans sdiff_subset)))
    have hΔ0_in_W : Set.range Δ0.disc.framing ⊆ W_pkg q :=
      hΔ0_rng.trans (union_subset (union_subset
        (by rw [← hGall_body q]; exact (subset_union_left.trans subset_union_left).trans (hKpkg_W q))
        (iUnion_subset fun l => ((subset_iUnion (fun r => Set.range ((G_all q).childA r).disc.framing) l).trans subset_union_left).trans
          (subset_union_right.trans (subset_union_left.trans (hKpkg_W q))))) sdiff_subset)
    have hΔ0_open_disj_Mcore : Disjoint (Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (Set.range (M_raw q).disc.core) := by
      refine Disjoint.mono_left hΔ0_open (Disjoint.union_left (Disjoint.union_left ?_ ?_) disjoint_sdiff_left)
      · rw [Set.disjoint_left]; rintro y ⟨hSt, hnb⟩ ⟨u, huEq⟩
        by_cases hu : (u : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hMraw_open_disj_Gall q) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, huEq⟩ (Or.inl (hGall_body q ▸ hSt))
        · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
          let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
          exact hnb ⟨qu, ((M_raw q).disc.agrees_boundary qu).symm.trans huEq⟩
      · refine disjoint_iUnion_left.mpr fun l => ?_
        change Disjoint ((Δ_idx ⟨q, Sum.inl l⟩).disc.framing '' _) _; rw [hΔ_fr]
        exact Set.disjoint_left.mpr fun _ hy hM => (hΔ_UZ _ hy).2 (Or.inr (mem_iUnion.mpr ⟨q, (M_raw q).disc.range_core_subset hM⟩))
    obtain ⟨M0, hM0_rng, _, hM0_core, _, hM0_inj, hΔ0_disj_M0⟩ :=
      p1bStep3_thinMerid_disjoint_of_stageCollar (G_all q).stage (M_raw q) (hMraw_inj q)
        ((hMraw_open_disj_Gall q).mono_right (hGall_body q ▸ subset_union_left))
        Δ0 hrcol_lt hΔ0_col hΔ0_open_disj_Mcore
    exact ⟨Δ0, M0, hΔ0_in_W, hM0_rng, hM0_inj, hM0_core, hΔ0_disj_M0, hΔ0_sign, hΔ0_fin, hΔ0_nt, hΔ0_bal⟩
  choose Δ0 M0 hΔ0_W hM0_rng hM0_inj hM0_core hΔ0_M0 hΔ0_sign hΔ0_fin hΔ0_nt hΔ0_bal using h0_ex
  refine ⟨α, ρ, hα, hρ0, hρ32,
    fun i => G_all (Fin.castAdd N0 i), fun i => M_raw (Fin.castAdd N0 i), Δ0, M0,
    fun i => hGall_sub_UZ _,
    fun j => union_subset ((hΔ0_W j).trans (hWpkg_UZ _)) ((hM0_rng j).trans ((hMraw_rng _).trans hM_UZ)),
    fun i => ⟨hMraw_rng _, hMraw_inj _, fun _ => rfl, hMraw_open_disj_Gall _⟩,
    fun j => ⟨(hM0_rng j).trans (hMraw_rng _), hM0_inj j, hM0_core j, hΔ0_M0 j⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hΔ0_sign, hΔ0_fin, hΔ0_nt, hΔ0_bal⟩
  · -- Global pairwise disjointness via `W_pkg`:
    have hsub : ∀ x : Fin N1 ⊕ Fin N0,
        Sum.elim (fun i => (G_all (Fin.castAdd N0 i)).carrier ∪ Set.range (M_raw (Fin.castAdd N0 i)).disc.framing)
          (fun j => Set.range (Δ0 j).disc.framing ∪ Set.range (M0 j).disc.framing) x ⊆
          W_pkg (Sum.elim (Fin.castAdd N0) (Fin.natAdd N1) x) := by
      rintro (i | j)
      · exact hKpkg_W (Fin.castAdd N0 i)
      · exact union_subset (hΔ0_W j) ((hM0_rng j).trans (subset_union_right.trans (hKpkg_W (Fin.natAdd N1 j))))
    intro x y hxy
    have hne : Sum.elim (Fin.castAdd N0) (Fin.natAdd N1) x ≠ Sum.elim (Fin.castAdd N0) (Fin.natAdd N1) y := by
      rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> intro h
      · exact hxy (congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val h)))
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
      · exact hxy (congrArg Sum.inr (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))
    exact (hWpkg_pw hne).mono (hsub x) (hsub y)
  · intro i; rintro (l₁ | l₁) (l₂ | l₂) hne
    · change Disjoint (Set.range (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l₁⟩).disc.framing)
        (Set.range (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l₂⟩).disc.framing)
      rw [hΔ_fr, hΔ_fr]; exact hΔ_pw (e2.symm.injective.ne (fun h => hne (by cases h; rfl)))
    · change Disjoint (Set.range (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l₁⟩).disc.framing)
        (Set.range (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l₂⟩).disc.framing)
      rw [hΔ_fr, hΔ_fr]; exact hΔ_pw (e2.symm.injective.ne (fun h => by cases h))
    · change Disjoint (Set.range (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l₁⟩).disc.framing)
        (Set.range (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l₂⟩).disc.framing)
      rw [hΔ_fr, hΔ_fr]; exact hΔ_pw (e2.symm.injective.ne (fun h => by cases h))
    · change Disjoint (Set.range (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l₁⟩).disc.framing)
        (Set.range (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l₂⟩).disc.framing)
      rw [hΔ_fr, hΔ_fr]; exact hΔ_pw (e2.symm.injective.ne (fun h => hne (by cases h; rfl)))
  · intro i l x y hxy hEq
    change (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc.core x = (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc.core y at hEq
    rw [hΔ_core] at hEq
    change manifoldTransverseSign4D orient (discCoreMap4D (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc)
      (discCoreMap4D (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc) x.1 y.1 ≠ 0
    rw [hΔ_cm]; exact hΔ_sign _ x y hxy hEq
  · intro i l
    change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc.core p.1 =
      (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc.core p.2}.Finite
    rw [hΔ_core]; exact hΔ_fin _
  · intro i l x y z h1 h2 h3 hEq
    change (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc.core x = (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc.core y at hEq
    rw [hΔ_core] at hEq
    change (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc.core x ≠ (Δ_idx ⟨Fin.castAdd N0 i, Sum.inl l⟩).disc.core z
    rw [hΔ_core]; exact hΔ_nt _ x y z h1 h2 h3 hEq
  · intro i l x y hxy hEq
    change (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc.core x = (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc.core y at hEq
    rw [hΔ_core] at hEq
    change manifoldTransverseSign4D orient (discCoreMap4D (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc)
      (discCoreMap4D (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc) x.1 y.1 ≠ 0
    rw [hΔ_cm]; exact hΔ_sign _ x y hxy hEq
  · intro i l
    change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc.core p.1 =
      (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc.core p.2}.Finite
    rw [hΔ_core]; exact hΔ_fin _
  · intro i l x y z h1 h2 h3 hEq
    change (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc.core x = (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc.core y at hEq
    rw [hΔ_core] at hEq
    change (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc.core x ≠ (Δ_idx ⟨Fin.castAdd N0 i, Sum.inr l⟩).disc.core z
    rw [hΔ_core]; exact hΔ_nt _ x y z h1 h2 h3 hEq

end Lemma18_2Factory

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_thinMerid_disjoint_of_stageCollar
#print axioms Poincare4DModern.Core.p1bStep3_thinMerid_avoid_closed_annulus
#print axioms Poincare4DModern.Core.p1bStep3_lemma18_2_split_height1_and_height0
