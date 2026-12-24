import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CountableCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymContractPush4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 2b): Fixed-`r_thin` Tube, Straightening & Stage Standardization
(`OAI_SwarmP1BDirect_Step1_SymPushOff_HitPrep4D`)

Self-contained hot-compiled building blocks for multi-surface symmetric contraction + push-off:
1. `step1_thinNormal_disjoint_closed_fixed` & `step1_thinNormal_disjoint_cap_fixed`: fixed-`r_thin`
   normal thinning avoidance of closed sets and other clean-collar caps (independent `ρ₁, ρ₂`).
2. `step1_compact_arc_tube_emb_fixed`: fixed-`r_thin` open tube diffeomorphism around a compact arc.
3. `step1_singleHit_straighten_fixed`: wraps `exists_local_fiber_straighten_diffeo` for one simple
   transverse hit `D.core x₀ = C.core u₀`.
4. `step1_standardize_stage_caps`: standardizes all `2 * g` handle caps of a surface stage `S`
   simultaneously inside `V_tor ⊇ ⋃ j, S.torusMap j '' modelPuncturedTorus4D`, keeping all outer
   collars pairwise disjoint and preserving interior core double points.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section HitPrepHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma step1_diffeo_mapsTo_of_eq_outside (Φ : SmoothDiffeo4D M) {S : Set M}
    (hfix : ∀ y ∉ S, Φ y = y) {y : M} (hy : y ∈ S) : Φ y ∈ S := by
  by_contra hnot
  have he : Φ y = y := Φ.toHomeomorph.injective (hfix (Φ y) hnot)
  exact hnot (he.symm ▸ hy)

lemma step1_isCompact_capRange {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    IsCompact (Set.range C.disc.framing) := by
  let _ : CompactSpace StandardHandle := inferInstance
  exact isCompact_range C.disc.framing.continuous

lemma step1_isCompact_capCore {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    IsCompact (Set.range C.disc.core) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_range C.disc.core.continuous

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma step1_isCompact_bdy {K : Set M} (b : FramedDiskBoundary M K) :
    IsCompact (Set.range b.map) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  exact isCompact_range b.isEmbedding.continuous

lemma step1_symBand_subset_range {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    C.symBand ⊆ Set.range C.disc.framing := by
  rintro _ ⟨p, -, rfl⟩; exact ⟨p, rfl⟩

lemma step1_norm_fst_le_euc4 (z : Euc4) : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖z‖ := by
  have hsq : ‖(euc4ToEuc2Prod z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  nlinarith [hsq, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg z]

lemma step1_norm_snd_le_euc4 (z : Euc4) : ‖(euc4ToEuc2Prod z).2‖ ≤ ‖z‖ := by
  have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  nlinarith [hsq, norm_nonneg (euc4ToEuc2Prod z).2, norm_nonneg z]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Separate finitely many pairwise disjoint compact sets `K i ⊆ U` (`U` open) in a metric space
by pairwise disjoint open neighborhoods `V i ⊆ U`. -/
lemma step1_disjoint_open_nhds_fintype {ι : Type*} [Fintype ι] (K : ι → Set M) (U : Set M)
    (hU : IsOpen U) (hK_cpt : ∀ j, IsCompact (K j)) (hK_sub : ∀ j, K j ⊆ U)
    (hK_pw : Pairwise fun j l => Disjoint (K j) (K l)) :
    ∃ V : ι → Set M, (∀ j, IsOpen (V j)) ∧ (∀ j, K j ⊆ V j) ∧ (∀ j, V j ⊆ U) ∧
      Pairwise fun j l => Disjoint (V j) (V l) := by
  classical
  let K_rest : ι → Set M := fun j => ⋃ (l : ι) (_ : l ≠ j), K l
  have hKrest_cl : ∀ j, IsClosed (K_rest j) := fun j =>
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => (hK_cpt l).isClosed
  let V : ι → Set M := fun j =>
    if (K j).Nonempty then
      if (K_rest j).Nonempty then
        U ∩ {x : M | Metric.infDist x (K j) < Metric.infDist x (K_rest j)}
      else U
    else ∅
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [V]; split_ifs
    · exact hU.inter (isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))
    · exact hU
    · exact isOpen_empty
  · intro j x hx
    have hne_j : (K j).Nonempty := ⟨x, hx⟩
    dsimp only [V]; rw [ite_eq_left hne_j]; split_ifs with hne
    · refine ⟨hK_sub j hx, ?_⟩
      change Metric.infDist x (K j) < Metric.infDist x (K_rest j)
      rw [Metric.infDist_zero_of_mem hx]
      refine ((hKrest_cl j).notMem_iff_infDist_pos hne).mp ?_
      intro hmem; rcases mem_iUnion₂.mp hmem with ⟨l, hlj, hxl⟩
      exact Set.disjoint_left.mp (hK_pw hlj) hxl hx
    · exact hK_sub j hx
  · intro j; dsimp only [V]; split_ifs
    · exact inter_subset_left
    · exact Subset.rfl
    · exact empty_subset U
  · intro j l hjl
    rw [Set.disjoint_left]; intro x hxj hxl
    by_cases hKj : (K j).Nonempty
    · by_cases hKl : (K l).Nonempty
      · have hne_j : (K_rest j).Nonempty := hKl.mono (subset_iUnion₂_of_subset l hjl.symm Subset.rfl)
        have hne_l : (K_rest l).Nonempty := hKj.mono (subset_iUnion₂_of_subset j hjl Subset.rfl)
        have hj' : Metric.infDist x (K j) < Metric.infDist x (K_rest j) := by
          dsimp only [V] at hxj; rw [ite_eq_left hKj, ite_eq_left hne_j] at hxj; exact hxj.2
        have hl' : Metric.infDist x (K l) < Metric.infDist x (K_rest l) := by
          dsimp only [V] at hxl; rw [ite_eq_left hKl, ite_eq_left hne_l] at hxl; exact hxl.2
        have h1 : Metric.infDist x (K_rest j) ≤ Metric.infDist x (K l) :=
          Metric.infDist_le_infDist_of_subset (subset_iUnion₂_of_subset l hjl.symm Subset.rfl) hKl
        have h2 : Metric.infDist x (K_rest l) ≤ Metric.infDist x (K j) :=
          Metric.infDist_le_infDist_of_subset (subset_iUnion₂_of_subset j hjl Subset.rfl) hKj
        linarith
      · dsimp only [V] at hxl; rw [ite_eq_right hKl] at hxl; exact hxl
    · dsimp only [V] at hxj; rw [ite_eq_right hKj] at hxj; exact hxj

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma step1_sep_compact {K₁ K₂ : Set M} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) :
    ∃ U₁ U₂ : Set M, IsOpen U₁ ∧ IsOpen U₂ ∧ K₁ ⊆ U₁ ∧ K₂ ⊆ U₂ ∧ Disjoint U₁ U₂ := by
  let K : Bool → Set M := fun b => if b then K₂ else K₁
  obtain ⟨V, hVo, hVs, -, hVpw⟩ := step1_disjoint_open_nhds_fintype K Set.univ isOpen_univ
    (fun b => by cases b <;> assumption) (fun _ => subset_univ _)
    (fun b₁ b₂ hne => by cases b₁ <;> cases b₂ <;> first | exact (hne rfl).elim | exact hdisj | exact hdisj.symm)
  exact ⟨V false, V true, hVo false, hVo true, hVs false, hVs true, hVpw (by decide)⟩

/-- Compact-distance lemma for `thinNormalMap4D`. -/
private lemma step1_thinNormalMap_mem_thickening
    {A : Set Euc2} {r_mc r_thin ρ δ_u η : ℝ}
    (hrt1 : r_thin < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδu_rm : δ_u ≤ r_thin - r_mc) (hsum : δ_u + ρ < η)
    {u w : Euc2} (hu : u ∈ Metric.thickening δ_u A) (hw : ‖w‖ ≤ 1) :
    thinNormalMap4D ρ r_thin (euc2ProdToEuc4 (u, w)) ∈
      Metric.thickening η (euc2ProdToEuc4 ''
        ((A ×ˢ {(0 : Euc2)}) ∪ ((A ∩ {x : Euc2 | r_mc ≤ ‖x‖}) ×ˢ ClosedD2))) := by
  rcases Metric.mem_thickening_iff.mp hu with ⟨a, haA, hua⟩
  rw [dist_eq_norm] at hua
  by_cases hle : ‖u‖ ≤ r_thin
  · rw [thinNormalMap4D_eq_scaleV4D_of_le hrt1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (a, 0), ⟨(a, 0), Or.inl ⟨haA, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 := norm_euc2ProdToEuc4_sub_le u (ρ • w) a 0
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
    nlinarith only [h1, hua, hsum, hρ0, hw]
  · push Not at hle
    have ha_mc : r_mc ≤ ‖a‖ := by
      have htri : ‖u‖ ≤ ‖a‖ + ‖u - a‖ := by simpa [add_sub_cancel] using norm_add_le a (u - a)
      linarith only [htri, hle, hua, hδu_rm]
    let s : ℝ := thinNormalScale ρ r_thin ‖u‖
    have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    have hsw : ‖s • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; nlinarith only [hs0, hs1, hw]
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (a, s • w),
      ⟨(a, s • w), Or.inr ⟨⟨haA, ha_mc⟩, mem_closedBall_zero_iff.mpr hsw⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; unfold thinNormalMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 := norm_euc2ProdToEuc4_sub_le u (s • w) a (s • w)
    rw [sub_self, norm_zero, add_zero] at h1
    linarith only [h1, hua, hsum, hρ0]

/-- Fixed-`r_thin` tube avoidance of a closed set `Z`, returning explicit `(ρ_max, δ_u)` so both
open `thickening (δ_u / 2) A` and compact `cthickening (δ_u / 2) A ⊆ thickening δ_u A` avoid `Z`! -/
theorem step1_thinNormal_disjoint_closed_fixed
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {r_clean r_thin : ℝ} (hr0 : 0 < r_clean) (hrc_lt : r_clean < r_thin) (hr1 : r_thin < 1)
    {A : Set Euc2} (hA_cpt : IsCompact A)
    {Z : Set M} (hZ_closed : IsClosed Z)
    (hA_core : ∀ u ∈ A, C.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ Z)
    (hA_col : ∀ u ∈ A, r_clean ≤ ‖u‖ → ∀ w ∈ ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Z) :
    ∃ (ρ_max δ_u : ℝ),
      0 < ρ_max ∧ ρ_max ≤ 1 ∧ 0 < δ_u ∧
      ∀ {ρ : ℝ} (hρ0 : 0 < ρ), ρ ≤ ρ_max → ∀ (hρ1 : ρ ≤ 1),
        ∀ u ∈ Metric.thickening δ_u A, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
          (C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1).disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Z := by
  let r_mc : ℝ := (r_clean + r_thin) / 2
  have hmc_gt : r_clean < r_mc := by dsimp only [r_mc]; linarith
  have hmc_lt : r_mc < r_thin := by dsimp only [r_mc]; linarith
  let K₁ : Set Euc4 :=
    euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪ ((A ∩ {x : Euc2 | r_mc ≤ ‖x‖}) ×ˢ ClosedD2))
  have hK₁_cpt : IsCompact K₁ :=
    ((hA_cpt.prod isCompact_singleton).union
      ((hA_cpt.inter_right (isClosed_le continuous_const continuous_norm)).prod
        (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hK₁_sub : K₁ ⊆ C.disc.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨⟨u, w⟩, hmem, rfl⟩
    rcases hmem with ⟨hu, hw⟩ | ⟨⟨hu, hrm⟩, hw⟩
    · have hw0 : w = 0 := hw; subst hw0; exact hA_core u hu
    · exact hA_col u hu (le_trans hmc_gt.le hrm) w hw
  obtain ⟨η, hη0, hη_sub⟩ := hK₁_cpt.exists_thickening_subset_open
    (hZ_closed.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hK₁_sub
  let δ_u : ℝ := min (η / 3) (r_thin - r_mc)
  let ρ_max : ℝ := min 1 (η / 3)
  refine ⟨ρ_max, δ_u, lt_min one_pos (by positivity), min_le_left _ _,
    lt_min (by positivity) (by linarith), ?_⟩
  intro ρ hρ0 hρ_le hρ1 u hu _ w hw
  exact hη_sub (step1_thinNormalMap_mem_thickening hr1 hρ0 hρ1
    (min_le_right _ _) (by linarith [min_le_left (η / 3) (r_thin - r_mc), hρ_le.trans (min_le_right 1 (η / 3))]) hu hw)

/-- Fixed-`r_thin` mutual tube avoidance between two clean-collar caps `(C₁, C₂)` with INDEPENDENT
thinning scales `ρ₁, ρ₂ ≤ ρ_max`! -/
theorem step1_thinNormal_disjoint_cap_fixed
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    {rc₁ rt₁ rc₂ rt₂ : ℝ} (hrc₁ : 0 < rc₁) (hlt₁ : rc₁ < rt₁) (hrt₁ : rt₁ < 1)
    (hrc₂ : 0 < rc₂) (hlt₂ : rc₂ < rt₂) (hrt₂ : rt₂ < 1)
    {A : Set Euc2} (hA_cpt : IsCompact A)
    (h_cc : ∀ u ∈ A, ∀ y ∈ ClosedD2, C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, 0)))
    (h_c_col : ∀ u ∈ A, ∀ y ∈ ClosedD2, rc₂ ≤ ‖y‖ → ∀ w₂ ∈ ClosedD2,
      C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, w₂)))
    (h_col_c : ∀ u ∈ A, rc₁ ≤ ‖u‖ → ∀ w₁ ∈ ClosedD2, ∀ y ∈ ClosedD2,
      C₁.disc.extMap (euc2ProdToEuc4 (u, w₁)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, 0)))
    (h_col_col : ∀ u ∈ A, rc₁ ≤ ‖u‖ → ∀ w₁ ∈ ClosedD2, ∀ y ∈ ClosedD2, rc₂ ≤ ‖y‖ → ∀ w₂ ∈ ClosedD2,
      C₁.disc.extMap (euc2ProdToEuc4 (u, w₁)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, w₂))) :
    ∃ (ρ_max δ_u : ℝ),
      0 < ρ_max ∧ ρ_max ≤ 1 ∧ 0 < δ_u ∧
      ∀ {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁), ρ₁ ≤ ρ_max → ∀ (hρ₁1 : ρ₁ ≤ 1)
        (hρ₂0 : 0 < ρ₂), ρ₂ ≤ ρ_max → ∀ (hρ₂1 : ρ₂ ≤ 1),
        ∀ u ∈ Metric.thickening δ_u A, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
          (C₁.thinNormal hρ₁0 hρ₁1 (hrc₁.trans hlt₁) hrt₁).disc.extMap (euc2ProdToEuc4 (u, w)) ∉
            Set.range (C₂.thinNormal hρ₂0 hρ₂1 (hrc₂.trans hlt₂) hrt₂).disc.framing := by
  let rm₁ : ℝ := (rc₁ + rt₁) / 2
  let rm₂ : ℝ := (rc₂ + rt₂) / 2
  have hm₁_gt : rc₁ < rm₁ := by dsimp only [rm₁]; linarith
  have hm₁_lt : rm₁ < rt₁ := by dsimp only [rm₁]; linarith
  have hm₂_gt : rc₂ < rm₂ := by dsimp only [rm₂]; linarith
  have hm₂_lt : rm₂ < rt₂ := by dsimp only [rm₂]; linarith
  let K₁ : Set Euc4 := euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪
    ((A ∩ {x : Euc2 | rm₁ ≤ ‖x‖}) ×ˢ ClosedD2))
  let K₂ : Set Euc4 := euc2ProdToEuc4 '' ((ClosedD2 ×ˢ {(0 : Euc2)}) ∪
    ((ClosedD2 ∩ {x : Euc2 | rm₂ ≤ ‖x‖}) ×ˢ ClosedD2))
  have hK₁_cpt : IsCompact K₁ :=
    ((hA_cpt.prod isCompact_singleton).union
      ((hA_cpt.inter_right (isClosed_le continuous_const continuous_norm)).prod
        (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hK₂_cpt : IsCompact K₂ :=
    (((isCompact_closedBall _ _).prod isCompact_singleton).union
      (((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).prod
        (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hK12_disj : Disjoint (C₁.disc.extMap '' K₁) (C₂.disc.extMap '' K₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u₁, w₁⟩, h1, rfl⟩, rfl⟩ ⟨_, ⟨⟨u₂, w₂⟩, h2, rfl⟩, hEq⟩
    rcases h1 with ⟨hu₁, hw₁⟩ | ⟨⟨hu₁, hrm₁⟩, hw₁⟩
    · have hw10 : w₁ = 0 := hw₁; subst hw10
      rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · have hw20 : w₂ = 0 := hw₂; subst hw20; exact h_cc u₁ hu₁ u₂ hu₂ hEq.symm
      · exact h_c_col u₁ hu₁ u₂ hu₂ (le_trans hm₂_gt.le hrm₂) w₂ hw₂ hEq.symm
    · rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · have hw20 : w₂ = 0 := hw₂; subst hw20
        exact h_col_c u₁ hu₁ (le_trans hm₁_gt.le hrm₁) w₁ hw₁ u₂ hu₂ hEq.symm
      · exact h_col_col u₁ hu₁ (le_trans hm₁_gt.le hrm₁) w₁ hw₁ u₂ hu₂ (le_trans hm₂_gt.le hrm₂) w₂ hw₂ hEq.symm
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hK₁_U₁, hK₂_U₂, hU_disj⟩ :=
    step1_sep_compact (hK₁_cpt.image C₁.disc.contMDiff_extMap.continuous)
      (hK₂_cpt.image C₂.disc.contMDiff_extMap.continuous) hK12_disj
  obtain ⟨η₁, hη₁0, hη₁_sub⟩ := hK₁_cpt.exists_thickening_subset_open
    (hU₁_open.preimage C₁.disc.contMDiff_extMap.continuous) (fun _ hz => hK₁_U₁ ⟨_, hz, rfl⟩)
  obtain ⟨η₂, hη₂0, hη₂_sub⟩ := hK₂_cpt.exists_thickening_subset_open
    (hU₂_open.preimage C₂.disc.contMDiff_extMap.continuous) (fun _ hz => hK₂_U₂ ⟨_, hz, rfl⟩)
  let δ_u : ℝ := min (η₁ / 3) (rt₁ - rm₁)
  let ρ_max : ℝ := min 1 (min (η₁ / 3) (η₂ / 2))
  refine ⟨ρ_max, δ_u, lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _,
    lt_min (by positivity) (by linarith), ?_⟩
  intro ρ₁ ρ₂ hρ₁0 hρ₁le hρ₁1 hρ₂0 hρ₂le hρ₂1 u hu _ w hw
  rintro ⟨p, hEq⟩
  have h1 : (C₁.thinNormal hρ₁0 hρ₁1 (hrc₁.trans hlt₁) hrt₁).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ U₁ :=
    hη₁_sub (step1_thinNormalMap_mem_thickening hrt₁ hρ₁0 hρ₁1 (min_le_right _ _)
      (by linarith [min_le_left (η₁ / 3) (rt₁ - rm₁), hρ₁le.trans ((min_le_right _ _).trans (min_le_left _ _))]) hu hw)
  have h2 : (C₂.thinNormal hρ₂0 hρ₂1 (hrc₂.trans hlt₂) hrt₂).disc.framing p ∈ U₂ := by
    rw [← (C₂.thinNormal hρ₂0 hρ₂1 (hrc₂.trans hlt₂) hrt₂).disc.extMap_eq p]
    refine hη₂_sub ?_
    have hδ₂ : 0 < min (η₂ / 4) (rt₂ - rm₂) := lt_min (by positivity) (by linarith)
    exact step1_thinNormalMap_mem_thickening hrt₂ hρ₂0 hρ₂1 (min_le_right _ _)
      (by linarith [min_le_left (η₂ / 4) (rt₂ - rm₂), hρ₂le.trans ((min_le_right _ _).trans (min_le_right _ _))])
      (Metric.self_subset_thickening hδ₂ ClosedD2 p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
  exact Set.disjoint_left.mp hU_disj h1 (hEq ▸ h2)

/-- Fixed-`r_thin` open tube diffeomorphism around a compact arc `A ⊆ ClosedD2` avoiding self-DPs
of `C` (with clean injective collar `r_clean ≤ ‖u‖ ≤ 1`). -/
theorem step1_compact_arc_tube_emb_fixed
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {r_clean r_thin : ℝ} (hr0 : 0 < r_clean) (hrc_lt : r_clean < r_thin) (hr1 : r_thin < 1)
    (hCol_inj : Set.InjOn C.disc.framing {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
    (hCol_disj : Disjoint
      (C.disc.framing '' {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
      (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < r_clean}))
    {A : Set Euc2} (hA_cpt : IsCompact A) (hA_sub : A ⊆ ClosedD2)
    (hA_noself : ∀ u ∈ A, ∀ y ∈ ClosedD2, u ≠ y →
      C.disc.extMap (euc2ProdToEuc4 (u, 0)) ≠ C.disc.extMap (euc2ProdToEuc4 (y, 0))) :
    ∃ (ρ_max δ_u : ℝ),
      0 < ρ_max ∧ ρ_max ≤ 1 ∧ 0 < δ_u ∧
      ∀ {ρ : ℝ} (hρ0 : 0 < ρ), ρ ≤ ρ_max → ∀ (hρ1 : ρ ≤ 1),
        ∃ (W_tube : Set Euc4) (inv_tube : M → Euc4),
          IsOpen W_tube ∧
          IsOpen ((C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1).disc.extMap '' W_tube) ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube
            ((C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1).disc.extMap '' W_tube) ∧
          (∀ z ∈ W_tube, inv_tube ((C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1).disc.extMap z) = z) ∧
          (∀ y ∈ (C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1).disc.extMap '' W_tube,
            (C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1).disc.extMap (inv_tube y) = y) ∧
          (∀ u ∈ Metric.thickening δ_u A, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_tube) ∧
          (∀ z ∈ W_tube, (euc4ToEuc2Prod z).1 ∈ Metric.thickening δ_u A → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
            (C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1).disc.extMap z =
              (C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1).disc.framing p → handleToEuc4 p = z) := by
  classical
  let r_mc : ℝ := (r_clean + r_thin) / 2
  have hmc_gt : r_clean < r_mc := by dsimp only [r_mc]; linarith
  have hmc_lt : r_mc < r_thin := by dsimp only [r_mc]; linarith
  let K₁ : Set Euc4 :=
    euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪ ((A ∩ {x : Euc2 | r_mc ≤ ‖x‖}) ×ˢ ClosedD2))
  have hK₁_cpt : IsCompact K₁ :=
    ((hA_cpt.prod isCompact_singleton).union
      ((hA_cpt.inter_right (isClosed_le continuous_const continuous_norm)).prod
        (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hK₁_sub_H : K₁ ⊆ handleToEuc4 '' Set.univ := by
    rintro _ ⟨⟨u, w⟩, hmem, rfl⟩
    rcases hmem with ⟨hu, rfl⟩ | ⟨⟨hu, _⟩, hw⟩
    · exact ⟨(⟨u, hA_sub hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    · exact ⟨(⟨u, hA_sub hu⟩, ⟨w, hw⟩), trivial, rfl⟩
  have hcol_pt : ∀ {u₁ u₂ w₂ : Euc2}, u₁ ∈ ClosedD2 → u₂ ∈ ClosedD2 → w₂ ∈ ClosedD2 → r_mc ≤ ‖u₂‖ →
      C.disc.extMap (euc2ProdToEuc4 (u₁, 0)) = C.disc.extMap (euc2ProdToEuc4 (u₂, w₂)) →
      u₁ = u₂ ∧ (0 : Euc2) = w₂ := fun {u₁ u₂ w₂} hu₁ hu₂ hw₂ hrm hEq => by
    let p₁ : StandardHandle := (⟨u₁, hu₁⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let p₂ : StandardHandle := (⟨u₂, hu₂⟩, ⟨w₂, hw₂⟩)
    have hEq' : C.disc.framing p₁ = C.disc.framing p₂ :=
      (C.disc.extMap_eq p₁).symm.trans (hEq.trans (C.disc.extMap_eq p₂))
    have hrc₂ : r_clean ≤ ‖(p₂.1 : Euc2)‖ := le_trans hmc_gt.le hrm
    by_cases hlt₁ : ‖u₁‖ < r_clean
    · exact False.elim (Set.disjoint_left.mp hCol_disj ⟨p₂, hrc₂, rfl⟩ ⟨p₁, hlt₁, hEq'⟩)
    · push Not at hlt₁
      have hp := hCol_inj (x₁ := p₁) (x₂ := p₂) hlt₁ hrc₂ hEq'
      exact ⟨congrArg (fun p : StandardHandle => (p.1 : Euc2)) hp,
        congrArg (fun p : StandardHandle => (p.2 : Euc2)) hp⟩
  have hK₁_inj : Set.InjOn C.disc.extMap K₁ := by
    rintro _ ⟨⟨u₁, w₁⟩, h1, rfl⟩ _ ⟨⟨u₂, w₂⟩, h2, rfl⟩ hEq
    rcases h1 with ⟨hu₁, hw₁⟩ | ⟨⟨hu₁, hrm₁⟩, hw₁⟩
    · have hw10 : w₁ = 0 := hw₁; subst hw10
      rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · have hw20 : w₂ = 0 := hw₂; subst hw20
        by_cases he : u₁ = u₂
        · rw [he]
        · exact False.elim (hA_noself u₁ hu₁ u₂ (hA_sub hu₂) he hEq)
      · obtain ⟨hu, hw⟩ := hcol_pt (hA_sub hu₁) (hA_sub hu₂) hw₂ hrm₂ hEq
        dsimp only at hu hw; rw [hu, hw]
    · rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · have hw20 : w₂ = 0 := hw₂; subst hw20
        obtain ⟨hu, hw⟩ := hcol_pt (hA_sub hu₂) (hA_sub hu₁) hw₁ hrm₁ hEq.symm
        dsimp only at hu hw; rw [hu, hw]
      · let p₁ : StandardHandle := (⟨u₁, hA_sub hu₁⟩, ⟨w₁, hw₁⟩)
        let p₂ : StandardHandle := (⟨u₂, hA_sub hu₂⟩, ⟨w₂, hw₂⟩)
        have hEq' : C.disc.framing p₁ = C.disc.framing p₂ :=
          (C.disc.extMap_eq p₁).symm.trans (hEq.trans (C.disc.extMap_eq p₂))
        have hp := hCol_inj (x₁ := p₁) (x₂ := p₂) (le_trans hmc_gt.le hrm₁) (le_trans hmc_gt.le hrm₂) hEq'
        exact congrArg handleToEuc4 hp
  obtain ⟨U_bij, hUbij_open, hHandle_bij, hUbij⟩ := C.exists_open_bij_nhds
  obtain ⟨W_base, inv_base, hWb_open, hK₁_Wb, -, -, hFWb_open, hinvb_cd, hleftb, hrightb⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_open hK₁_cpt (hK₁_sub_H.trans hHandle_bij)
      C.disc.contMDiff_extMap.contMDiffOn hUbij hK₁_inj
  obtain ⟨η_W, hηW0, hηW_sub⟩ := hK₁_cpt.exists_thickening_subset_open hWb_open hK₁_Wb
  let δ_sep : ℝ := min (η_W / 4) (r_thin - r_mc)
  have hδsep0 : 0 < δ_sep := lt_min (by positivity) (by linarith)
  let B_out : Set Euc2 := ClosedD2 \ Metric.thickening (δ_sep / 2) A
  have hBout_cpt : IsCompact B_out := (isCompact_closedBall _ _).diff Metric.isOpen_thickening
  let K₂ : Set Euc4 := euc2ProdToEuc4 '' ((B_out ×ˢ {(0 : Euc2)}) ∪
    ((B_out ∩ {x : Euc2 | r_mc ≤ ‖x‖}) ×ˢ ClosedD2))
  have hK₂_cpt : IsCompact K₂ :=
    ((hBout_cpt.prod isCompact_singleton).union
      ((hBout_cpt.inter_right (isClosed_le continuous_const continuous_norm)).prod
        (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hK12_disj : Disjoint (C.disc.extMap '' K₁) (C.disc.extMap '' K₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u₁, w₁⟩, h1, rfl⟩, rfl⟩ ⟨_, ⟨⟨u₂, w₂⟩, h2, rfl⟩, hEq⟩
    have hne : u₁ ≠ u₂ := fun he => by
      subst he
      have hu₁A : u₁ ∈ A := h1.elim (fun h => h.1) (fun h => h.1.1)
      have hu₁B : u₁ ∈ B_out := h2.elim (fun h => h.1) (fun h => h.1.1)
      exact hu₁B.2 (Metric.self_subset_thickening (half_pos hδsep0) A hu₁A)
    rcases h1 with ⟨hu₁, hw₁⟩ | ⟨⟨hu₁, hrm₁⟩, hw₁⟩
    · have hw10 : w₁ = 0 := hw₁; subst hw10
      rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · have hw20 : w₂ = 0 := hw₂; subst hw20; exact hA_noself u₁ hu₁ u₂ hu₂.1 hne hEq.symm
      · exact hne (hcol_pt (hA_sub hu₁) hu₂.1 hw₂ hrm₂ hEq.symm).1
    · rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · have hw20 : w₂ = 0 := hw₂; subst hw20; exact hne (hcol_pt hu₂.1 (hA_sub hu₁) hw₁ hrm₁ hEq).1.symm
      · let p₁ : StandardHandle := (⟨u₁, hA_sub hu₁⟩, ⟨w₁, hw₁⟩)
        let p₂ : StandardHandle := (⟨u₂, hu₂.1⟩, ⟨w₂, hw₂⟩)
        have hEq' : C.disc.framing p₁ = C.disc.framing p₂ :=
          (C.disc.extMap_eq p₁).symm.trans (hEq.symm.trans (C.disc.extMap_eq p₂))
        have hp := hCol_inj (x₁ := p₁) (x₂ := p₂) (le_trans hmc_gt.le hrm₁) (le_trans hmc_gt.le hrm₂) hEq'
        exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2)) hp)
  obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hK₁_O₁, hK₂_O₂, hO_disj⟩ :=
    step1_sep_compact (hK₁_cpt.image C.disc.contMDiff_extMap.continuous)
      (hK₂_cpt.image C.disc.contMDiff_extMap.continuous) hK12_disj
  obtain ⟨η₁, hη₁0, hη₁_sub⟩ := hK₁_cpt.exists_thickening_subset_open
    (hO₁_open.preimage C.disc.contMDiff_extMap.continuous) (fun _ hz => hK₁_O₁ ⟨_, hz, rfl⟩)
  obtain ⟨η₂, hη₂0, hη₂_sub⟩ := hK₂_cpt.exists_thickening_subset_open
    (hO₂_open.preimage C.disc.contMDiff_extMap.continuous) (fun _ hz => hK₂_O₂ ⟨_, hz, rfl⟩)
  let δ_u : ℝ := min (δ_sep / 4) (min (η₁ / 3) (η_W / 3))
  let ρ_max : ℝ := min 1 (min (η_W / 3) (min (η₁ / 3) (min (η₂ / 2) (δ_sep / 4))))
  have hδu0 : 0 < δ_u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρmax0 : 0 < ρ_max := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨ρ_max, δ_u, hρmax0, min_le_left _ _, hδu0, ?_⟩
  intro ρ hρ0 hρle hρ1
  let C' : SmoothCap4D b := C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1
  let T : Euc4 → Euc4 := thinNormalMap4D ρ r_thin
  let Tinv : Euc4 → Euc4 := thinNormalInv4D ρ r_thin
  have hT_cd : ContDiff ℝ ∞ T := contDiff_thinNormalMap4D (hr0.trans hrc_lt) hr1
  have hTinv_cd : ContDiff ℝ ∞ Tinv := contDiff_thinNormalInv4D hρ0 hρ1 (hr0.trans hrc_lt) hr1
  have hT_left : ∀ z, Tinv (T z) = z := thinNormalMap4D_leftInv hρ0 hρ1
  have hT_right : ∀ z, T (Tinv z) = z := thinNormalMap4D_rightInv hρ0 hρ1
  let W_tube : Set Euc4 := T ⁻¹' W_base
  let inv_tube : M → Euc4 := Tinv ∘ inv_base
  have hWt_open : IsOpen W_tube := hWb_open.preimage hT_cd.continuous
  have hImg_eq : C'.disc.extMap '' W_tube = C.disc.extMap '' W_base := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨T z, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨Tinv w, by change T (Tinv w) ∈ W_base; rw [hT_right]; exact hw,
        by change C.disc.extMap (T (Tinv w)) = _; rw [hT_right]⟩
  have hleft_t : ∀ z ∈ W_tube, inv_tube (C'.disc.extMap z) = z := fun z hz => by
    change Tinv (inv_base (C.disc.extMap (T z))) = z; rw [hleftb _ hz, hT_left]
  have hright_t : ∀ y ∈ C'.disc.extMap '' W_tube, C'.disc.extMap (inv_tube y) = y := fun y hy => by
    rw [hImg_eq] at hy
    change C.disc.extMap (T (Tinv (inv_base y))) = y; rw [hT_right, hrightb _ hy]
  refine ⟨W_tube, inv_tube, hWt_open, hImg_eq ▸ hFWb_open,
    hTinv_cd.contMDiff.comp_contMDiffOn (hImg_eq ▸ hinvb_cd), hleft_t, hright_t, ?_, ?_⟩
  · intro u hu _ w hw
    have hδ_W : δ_u ≤ η_W / 3 := (min_le_right _ _).trans (min_le_right _ _)
    have hρ_W : ρ ≤ η_W / 3 := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact hηW_sub (step1_thinNormalMap_mem_thickening hr1 hρ0 hρ1
      ((min_le_left _ _).trans (by linarith [min_le_right (η_W / 4) (r_thin - r_mc)]))
      (by linarith) hu hw)
  · intro z hz hu1 _ hw p hEq
    have hz_O₁ : C'.disc.extMap z ∈ O₁ := by
      have hz_eq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
        (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      rw [hz_eq]
      have hδ_1 : δ_u ≤ η₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
      have hρ_1 : ρ ≤ η₁ / 3 := hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      exact hη₁_sub (step1_thinNormalMap_mem_thickening hr1 hρ0 hρ1
        ((min_le_left _ _).trans (by linarith [min_le_right (η_W / 4) (r_thin - r_mc)]))
        (by linarith) hu1 hw)
    by_cases hp_in : (p.1 : Euc2) ∈ Metric.thickening (δ_sep / 2) A
    · have hp_Wb : T (handleToEuc4 p) ∈ W_base := by
        refine hηW_sub ?_
        have hp_eq : handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) := rfl
        rw [hp_eq]
        exact step1_thinNormalMap_mem_thickening hr1 hρ0 hρ1
          (by linarith [min_le_right (η_W / 4) (r_thin - r_mc)])
          (by linarith [min_le_left (η_W / 4) (r_thin - r_mc),
            hρle.trans ((min_le_right _ _).trans (min_le_left _ _))]) hp_in (mem_closedBall_zero_iff.mp p.2.2)
      have hTp : handleToEuc4 p ∈ W_tube := hp_Wb
      have h1 := congrArg inv_tube hEq
      rw [hleft_t z hz, ← C'.disc.extMap_eq p, hleft_t (handleToEuc4 p) hTp] at h1
      exact h1.symm
    · have hp_O₂ : C'.disc.framing p ∈ O₂ := by
        rw [← C'.disc.extMap_eq p]
        have hδ₂ : 0 < min (η₂ / 4) (r_thin - r_mc) := lt_min (by positivity) (by linarith)
        have hp_eq : handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) := rfl
        rw [hp_eq]
        exact hη₂_sub (step1_thinNormalMap_mem_thickening hr1 hρ0 hρ1 (min_le_right _ _)
          (by linarith [min_le_left (η₂ / 4) (r_thin - r_mc),
            hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))])
          (Metric.self_subset_thickening hδ₂ B_out ⟨p.1.2, hp_in⟩) (mem_closedBall_zero_iff.mp p.2.2))
      exact False.elim (Set.disjoint_left.mp hO_disj hz_O₁ (hEq ▸ hp_O₂))

/-- Wraps `exists_local_fiber_straighten_diffeo` for a single simple transverse hit
`D.core x₀ = C.core u₀` (`‖u₀‖ < r_clean < r_thin < 1`). -/
theorem step1_singleHit_straighten_fixed
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (C : SmoothCap4D b₁) (D : SmoothCap4D b₂)
    {r_clean r_thin : ℝ} (hrc0 : 0 < r_clean) (hrc_lt : r_clean < r_thin) (hrt1 : r_thin < 1)
    (hCol_disj : Disjoint
      (C.disc.framing '' {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
      (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < r_clean}))
    {u₀ x₀ : Euc2} (hu₀_lt : ‖u₀‖ < r_clean) (hx₀_lt : ‖x₀‖ < 1)
    (hHit : D.disc.extMap (euc2ProdToEuc4 (x₀, 0)) = C.disc.extMap (euc2ProdToEuc4 (u₀, 0)))
    (hTr : IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D C.disc) x₀ u₀)
    (hu₀_noself : ∀ y ∈ ClosedD2, y ≠ u₀ →
      C.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ≠ C.disc.extMap (euc2ProdToEuc4 (y, 0)))
    {r_ball : ℝ}
    (hOnly_hit : ∀ x ∈ Metric.closedBall x₀ (r_ball / 2), x ≠ x₀ → ∀ y ∈ ClosedD2,
      D.disc.extMap (euc2ProdToEuc4 (x, 0)) ≠ C.disc.extMap (euc2ProdToEuc4 (y, 0)))
    (hD_col_disj : ∀ x ∈ Metric.closedBall x₀ (r_ball / 2), ∀ p : StandardHandle,
      r_clean ≤ ‖(p.1 : Euc2)‖ → D.disc.extMap (euc2ProdToEuc4 (x, 0)) ≠ C.disc.framing p)
    {Ω_hit : Set M} (hΩ_open : IsOpen Ω_hit)
    (hHit_Ω : C.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ∈ Ω_hit) :
    ∃ (r_max ρ_lim : ℝ) (Φ_str : SmoothDiffeo4D M),
      0 < r_max ∧ ‖u₀‖ + r_max < r_thin ∧ 0 < ρ_lim ∧ ρ_lim ≤ 1 ∧
      C.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max ⊆ Ω_hit ∧
      (∀ y ∉ C.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max, Φ_str y = y) ∧
      (∀ y ∈ C.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max,
        Φ_str y ∈ C.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max) ∧
      (∀ {ρ : ℝ} (hρ0 : 0 < ρ), ρ ≤ ρ_lim → ∀ (hρ1 : ρ ≤ 1),
        ∀ x : Euc2, ‖x - x₀‖ ≤ r_ball / 2 →
          Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) ∈
            Set.range (C.thinNormal hρ0 hρ1 (hrc0.trans hrc_lt) hrt1).disc.framing →
          ∃ w : Euc2, ‖w‖ ≤ 1 ∧
            Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) =
              (C.thinNormal hρ0 hρ1 (hrc0.trans hrc_lt) hrt1).disc.extMap (euc2ProdToEuc4 (u₀, w))) := by
  classical
  have hu₀_D2 : u₀ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
  obtain ⟨U_bij, hUbij_open, hHandle_bij, hUbij⟩ := C.exists_open_bij_nhds
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  have hz₀_H : z₀ ∈ handleToEuc4 '' Set.univ :=
    ⟨(⟨u₀, hu₀_D2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
  obtain ⟨W₀, inv₀, hW0_open, hz₀_W0, -, -, hFW0_open, hinv0_cd, hleft0, hright0⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_open isCompact_singleton
      (singleton_subset_iff.mpr (hHandle_bij hz₀_H))
      C.disc.contMDiff_extMap.contMDiffOn hUbij (injOn_singleton _ _)
  obtain ⟨r_w0, hrw0_pos, hrw0_sub⟩ := Metric.isOpen_iff.mp (hW0_open.inter (hΩ_open.preimage C.disc.contMDiff_extMap.continuous))
    z₀ ⟨singleton_subset_iff.mp hz₀_W0, hHit_Ω⟩
  let r_loc : ℝ := min (r_w0 / 4) ((r_clean - ‖u₀‖) / 2)
  have hrloc_pos : 0 < r_loc := lt_min (by positivity) (by linarith)
  -- Closed sets away from `C z₀`: far core `C.core '' (ClosedD2 \ ball u₀ r_loc)` and clean collar `C '' {r_clean ≤ ‖u‖}`!
  let K_far : Set Euc2 := ClosedD2 \ Metric.ball u₀ r_loc
  have hKfar_cpt : IsCompact K_far := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  let Z_far : Set M := (discCoreMap4D C.disc '' K_far) ∪
    (C.disc.framing '' {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
  have hZfar_cl : IsClosed Z_far := by
    let _ : CompactSpace StandardHandle := inferInstance
    exact (hKfar_cpt.image (C.disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))).isClosed.union
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
        C.disc.framing.continuous).isClosed
  have hz₀_not_Zfar : C.disc.extMap z₀ ∉ Z_far := by
    rintro (⟨y, hy, hyEq⟩ | ⟨p, hp, hpEq⟩)
    · have hne : y ≠ u₀ := fun h => hy.2 (h ▸ Metric.mem_ball_self hrloc_pos)
      exact hu₀_noself y hy.1 hne hyEq.symm
    · let p₀ : StandardHandle := (⟨u₀, hu₀_D2⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact Set.disjoint_left.mp hCol_disj ⟨p, hp, rfl⟩ ⟨p₀, hu₀_lt, (hpEq.trans (C.disc.extMap_eq p₀)).symm⟩
  let W_ok : Set Euc4 := W₀ ∩ C.disc.extMap ⁻¹' (Ω_hit ∩ Z_farᶜ)
  have hWok_open : IsOpen W_ok := hW0_open.inter
    ((hΩ_open.inter hZfar_cl.isOpen_compl).preimage C.disc.contMDiff_extMap.continuous)
  obtain ⟨r_w1, hrw1_pos, hrw1_sub⟩ := Metric.isOpen_iff.mp hWok_open z₀ ⟨singleton_subset_iff.mp hz₀_W0, hHit_Ω, hz₀_not_Zfar⟩
  let r_max : ℝ := min (r_w1 / 2) (r_loc / 2)
  have hrmax_pos : 0 < r_max := lt_min (by positivity) (by positivity)
  have hcb_Wok : Metric.closedBall z₀ r_max ⊆ W_ok :=
    (Metric.closedBall_subset_ball (by linarith [min_le_left (r_w1 / 2) (r_loc / 2)])).trans hrw1_sub
  have hu₀_rmax : ‖u₀‖ + r_max < r_clean := by
    have : r_max ≤ r_loc / 2 := min_le_right _ _
    have : r_loc ≤ (r_clean - ‖u₀‖) / 2 := min_le_right _ _
    linarith
  have hα_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D.disc) OpenD2 :=
    (D.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp
      (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  obtain ⟨δ_x, r_w, Φ_str, hδx0, hrw0, -, hStr_fix_ball, hStr_wpres, -, hStr_eq⟩ :=
    exists_local_fiber_straighten_diffeo hW0_open hFW0_open C.disc.contMDiff_extMap.contMDiffOn
      hinv0_cd hleft0 hright0 hrmax_pos (hcb_Wok.trans inter_subset_left) isOpen_ball hα_cd
      (mem_ball_zero_iff.mpr hx₀_lt) hHit hTr
  have hStr_fix : ∀ y ∉ C.disc.extMap '' Metric.closedBall z₀ r_max, Φ_str y = y := fun y hy =>
    hStr_fix_ball y fun h => hy (image_mono Metric.ball_subset_closedBall h)
  have hStr_pres : ∀ y ∈ C.disc.extMap '' Metric.closedBall z₀ r_max,
      Φ_str y ∈ C.disc.extMap '' Metric.closedBall z₀ r_max :=
    fun y hy => step1_diffeo_mapsTo_of_eq_outside Φ_str hStr_fix hy
  -- Closed sets that `C' '' (K_far × ClosedD2)` must avoid: `B_str` and `D.core '' closedBall x₀ (r_ball/2)`.
  let B_str : Set M := C.disc.extMap '' Metric.closedBall z₀ r_max
  have hBstr_cl : IsClosed B_str := ((isCompact_closedBall z₀ r_max).image C.disc.contMDiff_extMap.continuous).isClosed
  let Z_Dball : Set M := discCoreMap4D D.disc '' Metric.closedBall x₀ (r_ball / 2)
  have hZDball_cl : IsClosed Z_Dball :=
    ((isCompact_closedBall x₀ (r_ball / 2)).image (D.disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))).isClosed
  obtain ⟨ρ₁, δ₁, hρ₁0, hρ₁1, hδ₁0, hAvoid₁⟩ := step1_thinNormal_disjoint_closed_fixed C hrc0 hrc_lt hrt1
    hKfar_cpt (hBstr_cl.union hZDball_cl)
    (fun u hu hmem => by
      rcases hmem with ⟨z, hz, hzEq⟩ | ⟨x, hx, hxEq⟩
      · exact (hcb_Wok hz).2.2 (Or.inl ⟨u, hu, hzEq.symm⟩)
      · by_cases hxx : x = x₀
        · subst hxx
          have hne : u ≠ u₀ := fun h => hu.2 (h ▸ Metric.mem_ball_self hrloc_pos)
          exact hu₀_noself u hu.1 hne (hHit.symm.trans hxEq)
        · exact hOnly_hit x hx hxx u hu.1 hxEq)
    (fun u hu hrc w hw hmem => by
      let p : StandardHandle := (⟨u, hu.1⟩, ⟨w, hw⟩)
      rcases hmem with ⟨z, hz, hzEq⟩ | ⟨x, hx, hxEq⟩
      · exact (hcb_Wok hz).2.2 (Or.inr ⟨p, hrc, (C.disc.extMap_eq p).symm.trans hzEq.symm⟩)
      · exact hD_col_disj x hx p hrc (hxEq.trans (C.disc.extMap_eq p)))
  -- Closed set `Z_remD := (Φ_str ∘ D.core) '' (closedBall x₀ (r_ball/2) \ ball x₀ δ_x)` avoided by ALL of `C'`!
  let K_remD : Set Euc2 := Metric.closedBall x₀ (r_ball / 2) \ Metric.ball x₀ δ_x
  have hKremD_cpt : IsCompact K_remD := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  let Z_remD : Set M := (Φ_str ∘ discCoreMap4D D.disc) '' K_remD
  have hZremD_cl : IsClosed Z_remD :=
    (hKremD_cpt.image (Φ_str.continuous.comp (D.disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))))).isClosed
  obtain ⟨ρ₂, δ₂, hρ₂0, hρ₂1, hδ₂0, hAvoid₂⟩ := step1_thinNormal_disjoint_closed_fixed C hrc0 hrc_lt hrt1
    (isCompact_closedBall (0 : Euc2) 1) hZremD_cl
    (fun u hu hmem => by
      rcases hmem with ⟨x, hx, hxEq⟩
      have hx_ne : x ≠ x₀ := fun h => hx.2 (h ▸ Metric.mem_ball_self hδx0)
      by_cases hxB : discCoreMap4D D.disc x ∈ B_str
      · rcases hxB with ⟨z, hz, hzEq⟩
        obtain ⟨z', hz'W, hΦz, hwz⟩ := hStr_wpres z (hcb_Wok hz).1
        have hCz'_B : C.disc.extMap z' ∈ B_str := by rw [← hΦz]; exact hStr_pres _ ⟨z, hz, rfl⟩
        have hEq_z : C.disc.extMap z' = C.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
          rw [← hΦz, hzEq]; exact hxEq
        have hu_ball : u ∈ Metric.ball u₀ r_loc := by
          by_contra hnot; rcases hCz'_B with ⟨z'', hz'', hz''Eq⟩
          exact (hcb_Wok hz'').2.2 (Or.inl ⟨u, ⟨hu, hnot⟩, (hz''Eq.trans hEq_z).symm⟩)
        have hu_W0 : euc2ProdToEuc4 (u, 0) ∈ W₀ := by
          refine (hrw0_sub ?_).1
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 := norm_euc2ProdToEuc4_sub_le u 0 u₀ 0
          rw [sub_self, norm_zero, add_zero] at h1
          have h2 : ‖u - u₀‖ < r_loc := mem_ball_iff_norm.mp hu_ball
          have h3 : r_loc ≤ r_w0 / 4 := min_le_left _ _
          linarith
        have hzz' : z' = euc2ProdToEuc4 (u, 0) := by
          have := congrArg inv₀ hEq_z; rwa [hleft0 _ hz'W, hleft0 _ hu_W0] at this
        have hz_snd0 : (euc4ToEuc2Prod z).2 = 0 := by
          rw [← hwz, hzz', euc4ToEuc2Prod_euc2ProdToEuc4]
        have hz_eq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by
          rw [← hz_snd0, euc2ProdToEuc4_euc4ToEuc2Prod]
        have hz_u_D2 : (euc4ToEuc2Prod z).1 ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff]
          have h1 : ‖z - z₀‖ ≤ r_max := mem_closedBall_iff_norm.mp hz
          have h2 : ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ ‖z - z₀‖ := by
            have h3 : (euc4ToEuc2Prod (z - z₀)).1 = (euc4ToEuc2Prod z).1 - u₀ := by
              ext i; fin_cases i <;> simp [euc4ToEuc2Prod, z₀, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1,
                mkEuc2_apply_0, mkEuc2_apply_1]
            rw [← h3]; exact step1_norm_fst_le_euc4 (z - z₀)
          have htri : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖u₀‖ + ‖(euc4ToEuc2Prod z).1 - u₀‖ := by
            simpa [add_sub_cancel] using norm_add_le u₀ ((euc4ToEuc2Prod z).1 - u₀)
          linarith
        exact hOnly_hit x hx.1 hx_ne (euc4ToEuc2Prod z).1 hz_u_D2 (hzEq.symm.trans (congrArg C.disc.extMap hz_eq))
      · rw [Function.comp_apply, hStr_fix _ hxB] at hxEq
        exact hOnly_hit x hx.1 hx_ne u hu hxEq)
    (fun u hu hrc w hw hmem => by
      rcases hmem with ⟨x, hx, hxEq⟩
      let p : StandardHandle := (⟨u, hu⟩, ⟨w, hw⟩)
      by_cases hxB : discCoreMap4D D.disc x ∈ B_str
      · have hΦ_B : Φ_str (discCoreMap4D D.disc x) ∈ B_str := hStr_pres _ hxB
        rcases hΦ_B with ⟨z, hz, hzEq⟩
        exact (hcb_Wok hz).2.2 (Or.inr ⟨p, hrc, (C.disc.extMap_eq p).symm.trans (hxEq.symm.trans hzEq.symm)⟩)
      · rw [Function.comp_apply, hStr_fix _ hxB] at hxEq
        exact hD_col_disj x hx.1 p hrc (hxEq.trans (C.disc.extMap_eq p)))
  let ρ_lim : ℝ := min 1 (min ρ₁ (min ρ₂ (min r_w (r_w0 / 4))))
  have hρlim0 : 0 < ρ_lim := lt_min one_pos (lt_min hρ₁0 (lt_min hρ₂0 (lt_min hrw0 (by positivity))))
  refine ⟨r_max, ρ_lim, Φ_str, hrmax_pos, lt_trans hu₀_rmax hrc_lt, hρlim0, min_le_left _ _,
    by rintro _ ⟨z, hz, rfl⟩; exact (hcb_Wok hz).2.1, hStr_fix, hStr_pres, ?_⟩
  intro ρ hρ0 hρle hρ1
  let C' : SmoothCap4D b₁ := C.thinNormal hρ0 hρ1 (hrc0.trans hrc_lt) hrt1
  intro x hx hmem
  rcases hmem with ⟨p, hpEq⟩
  have hx_δ : x ∈ Metric.ball x₀ δ_x := by
    by_contra hnot
    have h1 := hAvoid₂ hρ0 (hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hρ1
      p.1.1 (Metric.self_subset_thickening hδ₂0 ClosedD2 p.1.2) (mem_closedBall_zero_iff.mp p.1.2)
      p.2.1 (mem_closedBall_zero_iff.mp p.2.2)
    exact h1 ⟨x, ⟨mem_closedBall_iff_norm.mpr hx, hnot⟩,
      hpEq.symm.trans (C'.disc.extMap_eq p).symm⟩
  have hp_ball : (p.1 : Euc2) ∈ Metric.ball u₀ r_loc := by
    by_contra hnot
    have h1 := hAvoid₁ hρ0 (hρle.trans ((min_le_right _ _).trans (min_le_left _ _))) hρ1
      p.1.1 (Metric.self_subset_thickening hδ₁0 K_far ⟨p.1.2, hnot⟩) (mem_closedBall_zero_iff.mp p.1.2)
      p.2.1 (mem_closedBall_zero_iff.mp p.2.2)
    by_cases hxB : discCoreMap4D D.disc x ∈ B_str
    · refine h1 (Or.inl ?_)
      change C'.disc.extMap (handleToEuc4 p) ∈ B_str
      rw [C'.disc.extMap_eq p, hpEq]; exact hStr_pres _ hxB
    · refine h1 (Or.inr ⟨x, mem_closedBall_iff_norm.mpr hx, ?_⟩)
      change discCoreMap4D D.disc x = C'.disc.extMap (handleToEuc4 p)
      rw [C'.disc.extMap_eq p, hpEq]; exact (hStr_fix _ hxB).symm
  have hp_lt_rt : ‖(p.1 : Euc2)‖ ≤ r_thin := by
    have h1 : ‖(p.1 : Euc2) - u₀‖ < r_loc := mem_ball_iff_norm.mp hp_ball
    have h2 : r_loc ≤ (r_clean - ‖u₀‖) / 2 := min_le_right _ _
    have htri : ‖(p.1 : Euc2)‖ ≤ ‖u₀‖ + ‖(p.1 : Euc2) - u₀‖ := by
      simpa [add_sub_cancel] using norm_add_le u₀ ((p.1 : Euc2) - u₀)
    linarith
  have hp_thin : C'.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) := by
    rw [← C'.disc.extMap_eq p]
    change C.disc.extMap (thinNormalMap4D ρ r_thin (handleToEuc4 p)) = _
    rw [thinNormalMap4D_eq_scaleV4D_of_le hrt1 (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp_lt_rt)]
    simp [scaleV4D, handleToEuc4]
  have hz_W0 : euc2ProdToEuc4 (p.1.1, ρ • p.2.1) ∈ W₀ := by
    refine (hrw0_sub ?_).1
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) u₀ 0
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
    have h2 : ‖(p.1 : Euc2) - u₀‖ < r_loc := mem_ball_iff_norm.mp hp_ball
    have h3 : r_loc ≤ r_w0 / 4 := min_le_left _ _
    have h4 : ρ ≤ r_w0 / 4 := hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hw1 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    nlinarith only [h1, h2, h3, h4, hρ0, hw1, hrw0_pos]
  have hw_le_rw : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, ρ • p.2.1))).2‖ ≤ r_w := by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
    have h4 : ρ ≤ r_w := hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    nlinarith only [h4, hρ0, mem_closedBall_zero_iff.mp p.2.2]
  have hu_eq : (p.1 : Euc2) = u₀ := by
    have h := hStr_eq x hx_δ (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) hz_W0 (hpEq.symm.trans hp_thin) hw_le_rw
    rwa [euc4ToEuc2Prod_euc2ProdToEuc4] at h
  refine ⟨p.2.1, mem_closedBall_zero_iff.mp p.2.2, ?_⟩
  rw [← hpEq, hp_thin, hu_eq]
  change _ = C.disc.extMap (thinNormalMap4D ρ r_thin (euc2ProdToEuc4 (u₀, p.2.1)))
  rw [thinNormalMap4D_eq_scaleV4D_of_le hrt1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)]
  simp [scaleV4D]

/-- Standardizes all `2 * g` handle caps `(j, s)` of a surface stage `S` simultaneously inside an
open neighborhood `V_tor` of `⋃ j, S.torusMap j '' modelPuncturedTorus4D` (avoiding closed `A_ext`),
keeping all outer collars `1 - δ j s ≤ ‖u‖` pairwise disjoint and disjoint from `A_ext`! -/
theorem step1_standardize_stage_caps
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_cap : ∀ j : Fin S.toThickened.genus, ∀ s : Bool,
      SmoothCap4D (if s = true then S.toThickened.basisB j else S.toThickened.basisA j))
    (hC_disj : ∀ j s,
      Disjoint ((C_cap j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (V_tor : Set M) (hVtor_open : IsOpen V_tor) (hVtor_K : Disjoint V_tor K)
    (hVtor_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_tor)
    (A_ext : Set M) (hA_closed : IsClosed A_ext)
    (hA_disj : ∀ j s, Disjoint A_ext
      (Set.range (if s = true then S.toThickened.basisB j else S.toThickened.basisA j).map)) :
    ∃ (C_std : ∀ j s, SmoothCap4D (if s = true then S.toThickened.basisB j else S.toThickened.basisA j))
      (δ Λ : Fin S.toThickened.genus → Bool → ℝ),
      (∀ j s, 0 < δ j s ∧ δ j s ≤ 1 / 8 ∧ 0 < Λ j s ∧ Λ j s ≤ 1 / 2) ∧
      (∀ j s (p : StandardHandle), ‖(p.1 : Euc2)‖ ≤ 1 - δ j s →
        (C_std j s).disc.framing p = (C_cap j s).disc.framing p) ∧
      (∀ j s (p : StandardHandle), 1 - δ j s / 4 ≤ ‖(p.1 : Euc2)‖ →
        (C_std j s).disc.framing p =
          S.torusMap j (extBasisModel4D s (collarLinMap (Λ j s) (handleToEuc4 p)))) ∧
      (∀ j s, Set.range (C_std j s).disc.framing ⊆ Set.range (C_cap j s).disc.framing ∪ V_tor) ∧
      (∀ j s, (C_std j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((C_cap j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (V_tor \ S.toThickened.thickening)) ∧
      (∀ j s, Disjoint ((C_std j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening) ∧
      (∀ j s, Set.InjOn (C_std j s).disc.framing {p : StandardHandle | 1 - δ j s ≤ ‖(p.1 : Euc2)‖}) ∧
      (∀ j s, Disjoint
        ((C_std j s).disc.framing '' {p : StandardHandle | 1 - δ j s ≤ ‖(p.1 : Euc2)‖})
        ((C_std j s).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ j s})) ∧
      (∀ j s, Disjoint
        ((C_std j s).disc.framing '' {p : StandardHandle | 1 - δ j s ≤ ‖(p.1 : Euc2)‖}) A_ext) ∧
      (∀ j₁ s₁ j₂ s₂, (j₁, s₁) ≠ (j₂, s₂) →
        Disjoint
          ((C_std j₁ s₁).disc.framing '' {p : StandardHandle | 1 - δ j₁ s₁ ≤ ‖(p.1 : Euc2)‖})
          (Set.range (C_std j₂ s₂).disc.framing)) ∧
      (∀ j s (x y : ClosedD2), x ≠ y →
        ((C_std j s).disc.core x = (C_std j s).disc.core y ↔
          (C_cap j s).disc.core x = (C_cap j s).disc.core y)) ∧
      (∀ j s (x y : ClosedD2), x ≠ y →
        (C_cap j s).disc.core x = (C_cap j s).disc.core y →
        ‖(x : Euc2)‖ < 1 - δ j s ∧ ‖(y : Euc2)‖ < 1 - δ j s) := by
  classical
  let g := S.toThickened.genus
  let bdy : Fin g × Bool → Set M := fun ⟨j, s⟩ =>
    Set.range (if s = true then S.toThickened.basisB j else S.toThickened.basisA j).map
  have hbdy_cpt : ∀ idx, IsCompact (bdy idx) := fun ⟨j, s⟩ => by
    cases s <;> exact step1_isCompact_bdy _
  have hbasis_AB_disj : ∀ j : Fin g, Disjoint (Set.range (S.toThickened.basisA j).map)
      (Set.range (S.toThickened.basisB j).map) := fun j => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
    rw [S.basisA_eq j p, S.basisB_eq j q] at hEq
    have hmp : torusBasisAMap p ∈ modelPuncturedTorus4D := by
      have hs : extBasisModel4D false (handleToEuc4 p.1) = torusBasisAMap p := by
        simpa only [Bool.false_eq_true, ↓reduceIte] using extBasisModel4D_seam false p
      rw [← hs]
      exact extBasisModel4D_mem_torus false (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2])
        (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        (by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2.2])
    have hmq : torusBasisBMap q ∈ modelPuncturedTorus4D := by
      have hs : extBasisModel4D true (handleToEuc4 q.1) = torusBasisBMap q := by
        simpa only [↓reduceIte] using extBasisModel4D_seam true q
      rw [← hs]
      exact extBasisModel4D_mem_torus true (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp q.2])
        (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num)
        (by simp [handleToEuc4, mem_closedBall_zero_iff.mp q.1.2.2])
    have hEqT := S.injOn_torus j hmp hmq hEq.symm
    have hinvA := torusThickInv_leftInverse
      (θ := (p.1.1 : Euc2))
      (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0)
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
    have hinvB := torusThickInv_leftInverse
      (θ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0)
      (φ := (q.1.1 : Euc2))
      (v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp q.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
    have hv := congrArg (fun z : Euc4 => (torusThickInvV z) 0) hEqT
    unfold torusBasisAMap torusBasisBMap at hv
    rw [hinvA.2.2, hinvB.2.2, rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0] at hv
    simp only [Matrix.cons_val_zero] at hv
    have hcp : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) := Real.cos_pos_of_mem_Ioo <| by
      have h1 : |(p.1.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans
        (mem_closedBall_zero_iff.mp p.1.2.2)
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
    have hcq : 0 < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) := Real.cos_pos_of_mem_Ioo <| by
      have h1 : |(q.1.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans
        (mem_closedBall_zero_iff.mp q.1.2.2)
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
    linarith
  have hbdy_pw : Pairwise (fun i₁ i₂ => Disjoint (bdy i₁) (bdy i₂)) := fun ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ hne => by
    by_cases hj : j₁ = j₂
    · subst hj; have hs : s₁ ≠ s₂ := fun h => hne (by rw [h])
      cases s₁ <;> cases s₂
      · exact (hs rfl).elim
      · exact hbasis_AB_disj j₁
      · exact (hbasis_AB_disj j₁).symm
      · exact (hs rfl).elim
    · refine (S.torus_pw_disjoint hj).mono ?_ ?_
      · cases s₁
        · exact (S.basisA_subset_bdry j₁).trans sdiff_subset
        · exact (S.basisB_subset_bdry j₁).trans sdiff_subset
      · cases s₂
        · exact (S.basisA_subset_bdry j₂).trans sdiff_subset
        · exact (S.basisB_subset_bdry j₂).trans sdiff_subset
  obtain ⟨W_idx, hW_open, hW_sub, hW_Vtor, hW_pw⟩ :=
    step1_disjoint_open_nhds_fintype bdy V_tor hVtor_open hbdy_cpt
      (fun ⟨j, s⟩ => by
        cases s
        · exact ((S.basisA_subset_bdry j).trans sdiff_subset).trans (hVtor_tor j)
        · exact ((S.basisB_subset_bdry j).trans sdiff_subset).trans (hVtor_tor j))
      hbdy_pw
  have hEach : ∀ j s, ∃ (D_std : SmoothCap4D (if s = true then S.toThickened.basisB j else S.toThickened.basisA j))
      (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ → D_std.disc.framing p = (C_cap j s).disc.framing p) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        D_std.disc.framing p = S.torusMap j (extBasisModel4D s (collarLinMap Λ (handleToEuc4 p)))) ∧
      Set.range D_std.disc.framing ⊆ Set.range (C_cap j s).disc.framing ∪ W_idx (j, s) ∧
      D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((C_cap j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (W_idx (j, s) \ S.toThickened.thickening) ∧
      D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} ⊆ W_idx (j, s) ∧
      Set.InjOn D_std.disc.framing {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})
        ((C_cap j s).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ}) ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})
        (A_ext ∪ ⋃ (idx : Fin g × Bool) (_ : idx ≠ (j, s)), Set.range (C_cap idx.1 idx.2).disc.framing) ∧
      (∀ x y : ClosedD2, x ≠ y →
        (D_std.disc.core x = D_std.disc.core y ↔ (C_cap j s).disc.core x = (C_cap j s).disc.core y)) ∧
      (∀ x y : ClosedD2, x ≠ y → (C_cap j s).disc.core x = (C_cap j s).disc.core y →
        ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ) := fun j s => by
    let A_c : Set M := A_ext ∪ ⋃ (idx : Fin g × Bool) (_ : idx ≠ (j, s)),
      Set.range (C_cap idx.1 idx.2).disc.framing
    have hAc_cl : IsClosed A_c := hA_closed.union
      (isClosed_iUnion_of_finite fun idx => isClosed_iUnion_of_finite fun _ => (step1_isCompact_capRange _).isClosed)
    have hAc_disj : Disjoint A_c (bdy (j, s)) := by
      refine Disjoint.union_left (hA_disj j s) (disjoint_iUnion_left.mpr fun idx => disjoint_iUnion_left.mpr fun hne => ?_)
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hy
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · refine Set.disjoint_left.mp (hC_disj idx.1 idx.2) ⟨p, hp, rfl⟩ ?_
        cases s
        · exact S.toThickened.basisA_subset j hy
        · exact S.toThickened.basisB_subset j hy
      · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
        exact Set.disjoint_left.mp (hbdy_pw hne) ⟨q, ((C_cap idx.1 idx.2).disc.agrees_boundary q).symm⟩ hy
    have hb_eq : ∀ p : attachingRegion,
        (if s = true then S.toThickened.basisB j else S.toThickened.basisA j).map p =
          S.torusMap j (if s then torusBasisBMap p else torusBasisAMap p) := fun p => by
      cases s
      · exact S.basisA_eq j p
      · exact S.basisB_eq j p
    let A_full : Set M := A_c ∪ (W_idx (j, s))ᶜ
    have hAfull_cl : IsClosed A_full := hAc_cl.union (hW_open (j, s)).isClosed_compl
    have hAfull_disj : Disjoint A_full (bdy (j, s)) :=
      Disjoint.union_left hAc_disj (disjoint_compl_left.mono_right (hW_sub (j, s)))
    obtain ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, hEq_in, hEq_col, hRng, hOpen, hDisjA, hDisjIn, hInj, hDP_iff, hDP_in, -, -⟩ :=
      exists_cap_standardized_extCollar_ST S j s (C_cap j s) hb_eq (hC_disj j s)
        (W_idx (j, s)) (hW_open (j, s)) (hW_sub (j, s)) (hVtor_K.mono_left (hW_Vtor (j, s)))
        A_full hAfull_cl hAfull_disj
    refine ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, hEq_in, hEq_col, hRng, hOpen,
      Set.disjoint_compl_right_iff_subset.mp (hDisjA.mono_right subset_union_right),
      hInj, hDisjIn, hDisjA.mono_right subset_union_left, hDP_iff, hDP_in⟩
  choose C_std δ Λ hδ0 hδ8 hΛ0 hΛ2 hEq_in hEq_col hRng hOpen hCol_W hInj hDisjIn hDisjAc hDP_iff hDP_in using hEach
  refine ⟨C_std, δ, Λ, fun j s => ⟨hδ0 j s, hδ8 j s, hΛ0 j s, hΛ2 j s⟩, hEq_in, hEq_col,
    fun j s => (hRng j s).trans (union_subset_union_right _ (hW_Vtor (j, s))),
    fun j s => (hOpen j s).trans (union_subset_union_right _ (sdiff_subset_sdiff_left (hW_Vtor (j, s)))),
    fun j s => ((hC_disj j s).union_left disjoint_sdiff_self_left).mono_left (hOpen j s),
    hInj, ?_, fun j s => (hDisjAc j s).mono_right subset_union_left, ?_, hDP_iff, hDP_in⟩
  · intro j s
    refine (hDisjIn j s).mono_right ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, (hEq_in j s p (le_of_lt hp)).symm⟩
  · intro j₁ s₁ j₂ s₂ hne
    refine Disjoint.mono_right (hRng j₂ s₂) (Disjoint.union_right ?_ ?_)
    · exact (hDisjAc j₁ s₁).mono_right fun y hy => Or.inr (mem_iUnion₂.mpr ⟨(j₂, s₂), hne.symm, hy⟩)
    · exact (hW_pw hne).mono_left (hCol_W j₁ s₁)

end HitPrepHelpers

end Poincare4DModern.Core
