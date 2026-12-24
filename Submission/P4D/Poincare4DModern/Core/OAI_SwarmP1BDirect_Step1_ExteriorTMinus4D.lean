import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExtMeridCap4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 1c-ii): Exterior Punctured Sphere-Like Grope `T_ext` & Parallel Copies
(`OAI_SwarmP1BDirect_Step1_ExteriorTMinus4D`)

Constructs the strictly exterior (`‖torusThickInvV‖ > 1`) BKKPR Fig. 17.2 punctured sphere-like
grope `T_ext` and its embedded meridian cap `D_ext` around handle `j` of a surface stage `S`,
plus `m` strictly pairwise-disjoint parallel copies `(T_copy i, D_copy i)` via
`puncturedSphereLikeGrope_parallelCopies`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section ExtPuncturedSphereLikeGrope

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma extTM_euc4_eq_sum_single (x : Euc4) :
    x = ∑ j : Fin 4, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp [EuclideanSpace.single]

private def extTM_gropeBdry {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (_ : SmoothModelGrope4D b a) : FramedDiskBoundary M K := b

private lemma extTM_bijective_clm_euc4_iff_det_ne_zero (L : Euc4 →L[ℝ] Euc4) :
    Function.Bijective L ↔
      Matrix.det (Matrix.of fun i j : Fin 4 => L (EuclideanSpace.single j (1 : ℝ)) i) ≠ 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 => L (EuclideanSpace.single j (1 : ℝ)) i
  have hAv : ∀ x : Euc4, ∀ i : Fin 4, (A.mulVec fun j => x j) i = L x i := fun x i => by
    conv_rhs => rw [extTM_euc4_eq_sum_single x]
    rw [map_sum]; simp [A, Matrix.mulVec, dotProduct, mul_comm]
  constructor
  · intro hbij hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : Euc4 := WithLp.toLp 2 v
    have hLx : L x = 0 := by ext i; rw [← hAv x i]; exact congrFun hv0 i
    have hx0 : x = 0 := hbij.1 (hLx.trans (map_zero L).symm)
    exact hv_ne (funext fun i => congrArg (fun w : Euc4 => w i) hx0)
  · intro hdet
    suffices hinj : Function.Injective L from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    intro x₁ x₂ hEq
    have hdiff : A.mulVec (fun j => (x₁ - x₂) j) = 0 := by
      ext i; rw [hAv (x₁ - x₂) i, map_sub, hEq, sub_self]; rfl
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    have hzero : (fun j => (x₁ - x₂) j) = 0 := by
      have h1 := congrArg (Matrix.mulVec A⁻¹) hdiff
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    ext i; exact sub_eq_zero.mp (congrFun hzero i)

set_option maxHeartbeats 1600000 in
/-- **Strictly Exterior BKKPR Fig. 17.2 Punctured Sphere-Like Grope (`exists_exterior_puncturedSphereLikeGrope`)**:
Given a surface stage `S`, handle `j`, a collar-standardized height-`(a + 1)` child grope `G_A`
on `S.basisA j`, ANY `ε_max > 0`, ANY open `V_amb ⊇ S.torusMap j '' modelPuncturedTorus4D` disjoint
from `K` and `G_A.openCapsCarrier`, and ANY closed `A_avoid` disjoint from
`S.torusMap j '' modelPuncturedTorus4D`, constructs `ε ∈ (0, ε_max]` and a strictly exterior
height-`(a + 1)` punctured sphere-like grope `(T_ext, D_ext)` completely disjoint from
`S.toThickened.thickening`, `K`, and `A_avoid`, with caps strictly inside `G_A.capsCarrier` and
`D_ext.disc.core 0 = S.torusMap j (torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2) • torusAntiE0))`. -/
theorem exists_exterior_puncturedSphereLikeGrope
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (G_A : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1))
    {δ_A Λ_A : ℝ} (hδA0 : 0 < δ_A) (hδA8 : δ_A ≤ 1 / 8) (hΛA0 : 0 < Λ_A) (hΛA2 : Λ_A ≤ 1 / 2)
    (hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p))))
    (hGA_inter_S : SmoothModelGrope4D.bodyCarrier G_A ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisA j).map)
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
    ∃ (ε : ℝ) (W_tor : Set Euc4) (b_ext b_cut : FramedDiskBoundary M K)
      (D_ext : SmoothCap4D b_ext)
      (hρ32 : ρ ≤ 1 / 32)
      (G_sub0 : SmoothModelGrope4D (b_cut.subDiscRot (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32) (a + 1))
      (B_pm : Set M),
      0 < ε ∧ ε ≤ ε_max ∧ ε ≤ 1 / 8 ∧ ε / Λ_A ≤ δ_A / 4 ∧ ε / Λ_A ≤ 1 / 32 ∧
      IsOpen W_tor ∧ modelPuncturedTorus4D ⊆ W_tor ∧
      W_tor ⊆ S.torusOpenDom j ∧ Set.InjOn (S.torusMap j) W_tor ∧
      Set.InjOn D_ext.disc.framing Set.univ ∧
      Set.range D_ext.disc.framing ⊆ V_amb \ (S.toThickened.thickening ∪ A_avoid) ∧
      D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        S.torusMap j (torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2) • torusAntiE0)) ∧
      (∀ p : StandardHandle,
        D_ext.disc.framing p = S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p)))) ∧
      (∀ (x : ClosedD2) (φ : BoundaryS1) (r' : ℝ), 1 ≤ r' → r' ≤ 1 + ε →
        D_ext.disc.core x = S.torusMap j (torusThickMap torusAntiE0 φ.1 (r' • torusAntiE0)) →
        torusThickMap torusAntiE0 φ.1 (r' • torusAntiE0) ∈ W_tor →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ φ.1 = torusAntiE0 ∧ r' = 1 + ε / 2) ∧
      (∀ p : attachingRegion,
        b_cut.map p = G_A.stage.baseMap (euc2ProdToEuc4 ((1 - ε / Λ_A) • p.1.1.1, p.1.2.1))) ∧
      SmoothModelGrope4D.bodyCarrier G_sub0 ⊆ SmoothModelGrope4D.bodyCarrier G_A \ Set.range (S.toThickened.basisA j).map ∧
      SmoothModelGrope4D.capsCarrier G_sub0 ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier G_sub0 ⊆ SmoothModelGrope4D.openCapsCarrier G_A ∧
      SmoothModelGrope4D.bodyCarrier G_sub0 ∩ Set.range b_cut.map =
        Set.range (b_cut.subDiscRot (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32).map ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_sub0) B_pm ∧
      IsClosed B_pm ∧
      B_pm ⊆ SmoothModelGrope4D.bodyCarrier G_A ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_sub0)
        (G_A.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | 1 - ε / Λ_A < ‖(p.1 : Euc2)‖})) ∧
      Disjoint B_pm
        (G_A.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | 1 - ε / Λ_A ≤ ‖(p.1 : Euc2)‖ ∧
          (‖(p.1 : Euc2)‖ = 1 - ε / Λ_A → ‖(p.2 : Euc2)‖ ≤ ρ)})) ∧
      (∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → extLinkingAnnulus4D ε α ρ z ∈ W_tor) ∧
      (∀ p : StandardHandle, 1 - ε / Λ_A ≤ ‖(p.1 : Euc2)‖ →
        extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p)) ∈ W_tor) ∧
      (S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ V_amb \ (S.toThickened.thickening ∪ A_avoid)) ∧
      (SmoothModelGrope4D.bodyCarrier G_sub0 ∩
        (S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
          {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ⊆
        Set.range (b_cut.subDiscRot (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32).map) ∧
      (∀ V_s : Set M, IsOpen V_s →
        S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
          {z : Euc4 | (‖(euc4ToEuc2Prod z).1‖ = 1 / 2 ∨ ‖(euc4ToEuc2Prod z).1‖ = 3 / 2) ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ V_s →
        ∃ T_ext : SmoothModelGrope4D b_ext (a + 1),
          SmoothModelGrope4D.bodyCarrier T_ext ⊆
            (S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
              {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
                1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
            B_pm ∪ (V_s ∩ (V_amb \ (S.toThickened.thickening ∪ A_avoid))) ∧
          Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S.toThickened.thickening ∧
          SmoothModelGrope4D.capsCarrier T_ext ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
          SmoothModelGrope4D.openCapsCarrier T_ext ⊆ SmoothModelGrope4D.openCapsCarrier G_A) := by
  classical
  have hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  have hαabs : |α| ≤ gropeShiftBound (a + 1) := by rwa [abs_of_pos hα0]
  have hαabs16 : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα16
  have hρ4 : ρ ≤ Real.sin α / 4 := by
    have hsin0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.two_le_pi])
    linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  -- Step 1: Open diffeomorphism `W_tor0 ⊇ modelPuncturedTorus4D` and thickening radius `r_W0 > 0`.
  obtain ⟨W_tor0, _, hW0_open, htor_W0, hW0_dom, hW0_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) step1_isCompact_modelPuncturedTorus4D
      (S.torus_subset_dom j) (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  obtain ⟨r_W0, hrW0_pos, hrW0_sub⟩ :=
    step1_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open hW0_open htor_W0
  -- Choose `δ_small ≤ min (δ_A / 4) (min (1 / 32) (r_W0 / (2 * Λ_A)))` so collar points land inside `W_tor0`!
  let δ_small : ℝ := min (δ_A / 4) (min (1 / 32) (r_W0 / (2 * Λ_A)))
  have hδs_pos : 0 < δ_small := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδs_A : δ_small ≤ δ_A / 4 := min_le_left _ _
  have hδs_32 : δ_small ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_W0 : δ_small ≤ r_W0 / (2 * Λ_A) := (min_le_right _ _).trans (min_le_right _ _)
  -- Step 2: Compact remainder `K_rem` of `G_A.bodyCarrier` away from `{1 - δ_small < ‖u‖ ≤ 1}`.
  let gA := G_A.stage.toThickened.genus
  have hgA : 1 ≤ gA := G_A.stage.genus_pos
  let K_rem : Set M :=
    (G_A.stage.baseMap '' (handleToEuc4 '' (puncturedDiscBase gA hgA ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_small}))) ∪
    (⋃ l : Fin gA, G_A.stage.torusMap l '' modelPuncturedTorus4D) ∪
    (⋃ l : Fin gA, SmoothModelGrope4D.bodyCarrier (G_A.childA l)) ∪
    (⋃ l : Fin gA, SmoothModelGrope4D.bodyCarrier (G_A.childB l))
  have hKrem_cl : IsClosed K_rem := by
    have h1 : IsCompact (handleToEuc4 '' (puncturedDiscBase gA hgA ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_small})) :=
      ((isCompact_puncturedDiscBase gA hgA).inter_right
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    have hc1 : IsCompact (G_A.stage.baseMap '' _) :=
      h1.image_of_continuousOn (G_A.stage.contMDiffOn_baseMap.continuousOn.mono
        ((image_mono inter_subset_left).trans G_A.stage.base_subset_dom))
    have hc2 : IsCompact (⋃ l : Fin gA, G_A.stage.torusMap l '' modelPuncturedTorus4D) :=
      isCompact_iUnion fun l => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((G_A.stage.contMDiffOn_torusMap l).continuousOn.mono (G_A.stage.torus_subset_dom l))
    exact (((hc1.union hc2).union (isCompact_iUnion fun l => SmoothModelGrope4D.isCompact_bodyCarrier (G_A.childA l))).union
      (isCompact_iUnion fun l => SmoothModelGrope4D.isCompact_bodyCarrier (G_A.childB l))).isClosed
  have hKrem_disj_tor : Disjoint K_rem (S.torusMap j '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; intro y hyR hyT
    have hyGA : y ∈ SmoothModelGrope4D.bodyCarrier G_A := by
      rcases hyR with ((hy1 | hy2) | hy3) | hy4
      · rcases hy1 with ⟨_, ⟨p, ⟨hp, -⟩, rfl⟩, rfl⟩
        exact Or.inl (Or.inl (by rw [G_A.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩))
      · exact Or.inl (Or.inl (by rw [G_A.stage.thickening_eq]; exact Or.inr hy2))
      · exact Or.inl (Or.inr hy3)
      · exact Or.inr hy4
    have hyS : y ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hyT⟩)
    have hyB : y ∈ Set.range (S.toThickened.basisA j).map := by rw [← hGA_inter_S]; exact ⟨hyGA, hyS⟩
    rcases hyR with ((⟨_, ⟨p, ⟨hp, hple⟩, rfl⟩, rfl⟩ | hy2) | hy3) | hy4
    · rcases hyB with ⟨r, hr⟩
      rw [← G_A.stage.agrees_b r] at hr
      have hr_pb : r.1 ∈ puncturedDiscBase gA hgA := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter hgA l hlt.le
        rw [mem_sphere_zero_iff_norm.mp r.2] at this; linarith
      have hpq := isEmbedding_handleToEuc4.injective (G_A.stage.injOn_base ⟨r.1, hr_pb, rfl⟩ ⟨p, hp, rfl⟩ hr)
      have hn1 : ‖(r.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp r.2
      have hple' : ‖(p.1 : Euc2)‖ ≤ 1 - δ_small := hple
      rw [hpq] at hn1; linarith
    · rcases mem_iUnion.mp hy2 with ⟨l, hl⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) hl hyB
    · rcases mem_iUnion.mp hy3 with ⟨l, hl⟩
      have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G_A.childA l) ∩ G_A.stage.toThickened.thickening :=
        ⟨hl, G_A.stage.toThickened.bdry_subset hyB⟩
      rw [G_A.childA_inter_stage l] at hmem
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) ((G_A.stage.basisA_subset_bdry l hmem).1) hyB
    · rcases mem_iUnion.mp hy4 with ⟨l, hl⟩
      have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G_A.childB l) ∩ G_A.stage.toThickened.thickening :=
        ⟨hl, G_A.stage.toThickened.bdry_subset hyB⟩
      rw [G_A.childB_inter_stage l] at hmem
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) ((G_A.stage.basisB_subset_bdry l hmem).1) hyB
  -- Step 3: Compact radial projection `K_proj ⊆ modelPuncturedTorus4D` of the linking annulus,
  -- disjoint from `S_other := S.baseMap ∪ ⋃ j' ≠ j, S.torusMap j'`.
  let K_ann_dom : Set Euc4 :=
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann_cpt : IsCompact K_ann_dom := by
    have hEq : K_ann_dom = euc2ProdToEuc4 '' (({u : Euc2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2}) ×ˢ ClosedD2) := by
      ext z; constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2), ⟨⟨h1, h2⟩, mem_closedBall_zero_iff.mpr h3⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using mem_closedBall_zero_iff.mp h3⟩
    rw [hEq]
    have h1 : IsCompact {u : Euc2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} := by
      have hEq1 : {u : Euc2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} = Metric.closedBall (0 : Euc2) (3 / 2) ∩ {u | 1 / 2 ≤ ‖u‖} := by
        ext u; simp [and_comm]
      rw [hEq1]; exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    exact (h1.prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4.continuous
  let K_proj : Set Euc4 := (extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) '' K_ann_dom
  have hKproj_cpt : IsCompact K_proj := by
    have hcont : ContinuousOn (extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) K_ann_dom :=
      continuousOn_extRadUnitProj.comp
        ((modelLinkingAnnulus4D_contDiffOn α ρ).continuousOn.mono fun z hz => by
          change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1])
        fun z hz => (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs16 hρ0 hρ32 hz.1 hz.2.1 hz.2.2).1
    exact hKann_cpt.image_of_continuousOn hcont
  have hKproj_props : ∀ w ∈ K_proj, w ∈ modelPuncturedTorus4D ∧
      (1 : ℝ) ≤ ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hαabs16 hρ0 hρ32 hz.1 hz.2.1 hz.2.2
    have hunit := torusThickInv_unit_norms_ext hm.1.1
    have hr_pos : 0 < ‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖ := by linarith [hm.2.1]
    have hv1 : ‖‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖⁻¹ • torusThickInvV (modelLinkingAnnulus4D α ρ z)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
    have hinv := torusThickMap_wide_inv_ext hunit.1 hunit.2 (by rw [hv1]; norm_num)
    refine ⟨?_, ?_⟩
    · refine ⟨((⟨torusThickInvTheta (modelLinkingAnnulus4D α ρ z), mem_sphere_zero_iff_norm.mpr hunit.1⟩,
        ⟨torusThickInvPhi (modelLinkingAnnulus4D α ρ z), mem_sphere_zero_iff_norm.mpr hunit.2⟩),
        ⟨_, mem_closedBall_zero_iff.mpr hv1.le⟩), ⟨?_, trivial⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ _ + _; nlinarith [hm.2.2.2, sq_nonneg ‖torusThickInvTheta (modelLinkingAnnulus4D α ρ z) - torusBaseE0‖]
    · change (1 : ℝ) ≤ ‖torusThickInvPhi (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) - torusBaseE0‖ ^ 2
      unfold extRadUnitProj; rw [hinv.2.2.1]; exact hm.2.2.2
  let S_other : Set M :=
    (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∪
    (⋃ j' : {j' : Fin S.toThickened.genus // j' ≠ j}, S.torusMap j'.1 '' modelPuncturedTorus4D)
  have hSother_cl : IsClosed S_other := by
    have hb_cpt : IsCompact (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) :=
      ((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).image
        isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)
    have ht_cl : IsClosed (⋃ j' : {j' : Fin S.toThickened.genus // j' ≠ j}, S.torusMap j'.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun j' =>
        (step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((S.contMDiffOn_torusMap j'.1).continuousOn.mono (S.torus_subset_dom j'.1))).isClosed
    exact hb_cpt.isClosed.union ht_cl
  have hSother_disj_proj : Disjoint S_other (S.torusMap j '' K_proj) := by
    refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun j' =>
      (S.torus_pw_disjoint j'.2).mono_right (image_mono fun w hw => (hKproj_props w hw).1))
    rw [Set.disjoint_left]; rintro _ hyB ⟨w, hw, rfl⟩
    have hmem : S.torusMap j w ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap j '' modelPuncturedTorus4D) := ⟨hyB, w, (hKproj_props w hw).1, rfl⟩
    rw [S.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    let θ : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S.toThickened.genus j),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos), hq,
          inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩
    let r_att : attachingRegion := ⟨(⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩, q.2), θ.2⟩
    have hps : punctureSeamMap S.toThickened.genus S.genus_pos j r_att = q := by
      apply Prod.ext
      · apply Subtype.ext; change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • θ.1 = q.1.1
        dsimp only [θ]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    have hsg := S.seam_glue j r_att; rw [hps] at hsg
    rw [hsg] at hEq
    have hse_mem : torusThickMap (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1.1
        (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.1 q.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1, q.2), ⟨(S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).2.ge, trivial⟩, rfl⟩
    have hEq_tor := S.injOn_torus j hse_mem (hKproj_props w hw).1 hEq
    have hinv_s := torusThickInv_leftInverse
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1.2)
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.2) (mem_closedBall_zero_iff.mp q.2.2)
    have hph_eq : torusThickInvPhi w = (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2.1 := by
      rw [← hEq_tor]; exact hinv_s.2.1
    have hbd : ‖((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1 : Euc2) - torusBaseE0‖ ^ 2 +
        ‖((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 :=
      (S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).2
    have hge1 := (hKproj_props w hw).2
    rw [hph_eq] at hge1
    nlinarith only [hbd, hge1, sq_nonneg ‖((S.seamParam j ⟨r_att.1.1.1, r_att.2⟩).1.1 : Euc2) - torusBaseE0‖]
  -- Step 4: Open neighborhood `W_ext ⊆ W_tor0` around `K_proj` avoiding `A_avoid ∪ K_rem ∪ S_other`,
  -- and choice of `ε > 0`.
  let V_ext_M : Set M := V_amb \ (A_avoid ∪ K_rem ∪ S_other)
  have hVextM_open : IsOpen V_ext_M := hVamb_open.sdiff ((hA_closed.union hKrem_cl).union hSother_cl)
  let W_ext : Set Euc4 := W_tor0 ∩ (S.torusMap j) ⁻¹' V_ext_M
  have hWext_open : IsOpen W_ext :=
    ((S.contMDiffOn_torusMap j).continuousOn.mono hW0_dom).isOpen_inter_preimage hW0_open hVextM_open
  have hKproj_Wext : K_proj ⊆ W_ext := fun w hw =>
    ⟨htor_W0 (hKproj_props w hw).1, hVamb_tor ⟨w, (hKproj_props w hw).1, rfl⟩,
      fun h => h.elim (fun h1 => h1.elim
        (fun ha => Set.disjoint_left.mp hA_disj_tor ha ⟨w, (hKproj_props w hw).1, rfl⟩)
        (fun hr => Set.disjoint_left.mp hKrem_disj_tor hr ⟨w, (hKproj_props w hw).1, rfl⟩))
        (fun hs => Set.disjoint_left.mp hSother_disj_proj hs ⟨w, hw, rfl⟩)⟩
  have hWext_dom : W_ext ⊆ S.torusOpenDom j := inter_subset_left.trans hW0_dom
  have hWext_inj : Set.InjOn (S.torusMap j) W_ext := hW0_inj.mono inter_subset_left
  have hWext_Vamb : S.torusMap j '' W_ext ⊆ V_amb := by rintro _ ⟨w, hw, rfl⟩; exact hw.2.1
  have hWext_K : Disjoint (S.torusMap j '' W_ext) K := hVamb_K.mono_left hWext_Vamb
  obtain ⟨r_ext, hrext_pos, hrext_sub⟩ := hKproj_cpt.exists_thickening_subset_open hWext_open hKproj_Wext
  let ε : ℝ := min (min ε_max (min (1 / 8) (r_ext / 2))) (Λ_A * δ_small)
  have hε0 : 0 < ε := lt_min (lt_min hεmax (lt_min (by norm_num) (by positivity))) (by positivity)
  have hε_max : ε ≤ ε_max := (min_le_left _ _).trans (min_le_left _ _)
  have hε8 : ε ≤ 1 / 8 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_rext : ε ≤ r_ext / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_Λδ : ε ≤ Λ_A * δ_small := min_le_right _ _
  have hAnn_W : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → extLinkingAnnulus4D ε α ρ z ∈ W_ext := fun z h1 h2 h3 => by
    have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hαabs16 hρ0 hρ32 h1 h2 h3
    have hd := extRadShift4D_dist_unitProj_le hε0 hε8 hm.1 hm.2.1 hm.2.2.1
    exact hrext_sub (Metric.mem_thickening_iff.mpr ⟨extRadUnitProj (modelLinkingAnnulus4D α ρ z),
      ⟨z, ⟨h1, h2, h3⟩, rfl⟩, by
        change dist (extRadShift4D ε (modelLinkingAnnulus4D α ρ z)) _ < r_ext
        linarith only [hd, hε_rext, hrext_pos]⟩)
  have hAnn_not_S : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → S.torusMap j (extLinkingAnnulus4D ε α ρ z) ∉ S.toThickened.thickening := by
    intro z h1 h2 h3 hS
    have hw := hAnn_W z h1 h2 h3
    rw [S.thickening_eq] at hS
    rcases hS with hSb | hSt
    · exact hw.2.2 (Or.inr (Or.inl hSb))
    · rcases mem_iUnion.mp hSt with ⟨j', hSj'⟩
      by_cases hjj : j' = j
      · subst hjj
        rcases hSj' with ⟨w, hwT, hEq⟩
        have hEqW := hW0_inj hw.1 (htor_W0 hwT) hEq.symm
        exact extLinkingAnnulus4D_not_mem_torus hε0 hε8 hαabs16 hρ0 hρ32 h1 h2 h3 (hEqW ▸ hwT)
      · exact hw.2.2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hSj'⟩)))
  -- Step 5: Shrink `G_A` radially by `c_A := ε / Λ_A ≤ δ_small ≤ min (δ_A / 4) (1 / 32)`!
  let c_A : ℝ := ε / Λ_A
  have hcA0 : 0 < c_A := div_pos hε0 hΛA0
  have hcA_δs : c_A ≤ δ_small := (div_le_iff₀ hΛA0).mpr (by linarith)
  have hcA_δA : c_A ≤ δ_A / 4 := hcA_δs.trans hδs_A
  have hcA_32 : c_A ≤ 1 / 32 := hcA_δs.trans hδs_32
  let cutRes := G_A.shrinkOuterCollar hcA0 hcA_32
  let G_A_cut := cutRes.1
  have hcut_body : SmoothModelGrope4D.bodyCarrier G_A_cut ⊆
      SmoothModelGrope4D.bodyCarrier G_A \ Set.range (S.toThickened.basisA j).map := cutRes.2.1
  have hcut_caps : SmoothModelGrope4D.capsCarrier G_A_cut = SmoothModelGrope4D.capsCarrier G_A := cutRes.2.2.1
  have hcut_open : SmoothModelGrope4D.openCapsCarrier G_A_cut = SmoothModelGrope4D.openCapsCarrier G_A := cutRes.2.2.2.1
  have hcut_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase gA hgA →
      G_A_cut.stage.baseMap (handleToEuc4 p) = G_A.stage.baseMap (collarShrink4D c_A (handleToEuc4 p)) := cutRes.2.2.2.2
  have hbcut_eq : ∀ p : attachingRegion,
      G_A_cut.stage.baseMap (handleToEuc4 p.1) = S.torusMap j (extRadShift4D ε (torusBasisAMap p)) := fun p => by
    rw [G_A_cut.stage.agrees_b p]
    change G_A.stage.baseMap (euc2ProdToEuc4 ((1 - c_A) • p.1.1.1, p.1.2.1)) = _
    have hnu : ‖(1 - c_A) • (p.1.1 : Euc2)‖ = 1 - c_A := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2, mul_one]
    let q : StandardHandle := (⟨(1 - c_A) • p.1.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.1.2)
    have h1 := hGA_col q (by change 1 - δ_A / 4 ≤ ‖(1 - c_A) • (p.1.1 : Euc2)‖; linarith)
    change G_A.stage.baseMap (handleToEuc4 q) = _
    rw [h1]
    change S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (euc2ProdToEuc4 ((1 - ε / Λ_A) • p.1.1.1, p.1.2.1)))) = _
    rw [extRadShift4D_torusBasisA_eq_extBasis hε0 hε8 hΛA0 (by linarith [hcA_32]) p]
  -- Step 6: Build pair-of-pants `F_base := S.torusMap j ∘ extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D`!
  let c : Fin 2 → Euc2 := ![pantsHoleNeg, pantsHolePos32]
  let r : Fin 2 → ℝ := ![1 / 6, 3 / 10]
  have hr0 : ∀ k : Fin 2, 0 < r k := fun k => by fin_cases k <;> norm_num [r]
  have hc_in : ∀ k : Fin 2, ‖c k‖ + r k < 1 := fun k => by
    fin_cases k
    · change ‖pantsHoleNeg‖ + 1 / 6 < 1
      have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
      nlinarith [hsq, norm_nonneg pantsHoleNeg]
    · change ‖pantsHolePos32‖ + 3 / 10 < 1
      have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
      nlinarith [hsq, norm_nonneg pantsHolePos32]
  have hc_disj : Pairwise fun k₁ k₂ : Fin 2 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := fun k₁ k₂ hne => by
    have hdist : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
      have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
      nlinarith [hsq, norm_nonneg (pantsHoleNeg - pantsHolePos32)]
    fin_cases k₁ <;> fin_cases k₂
    · exact False.elim (hne rfl)
    · change 1 / 6 + 3 / 10 < ‖pantsHoleNeg - pantsHolePos32‖; rw [hdist]; norm_num
    · change 3 / 10 + 1 / 6 < ‖pantsHolePos32 - pantsHoleNeg‖; rw [norm_sub_rev, hdist]; norm_num
    · exact False.elim (hne rfl)
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hp_nz : ∀ p ∈ P_base, (p.1 : Euc2) ≠ 0 := fun p hp =>
    mobiusPants2D_ne_zero_of_outside_pos32 (by have h := hp 1; change (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ at h; linarith)
  have hMp_bounds : ∀ p ∈ P_base,
      1 / 2 ≤ ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖ ≤ 3 / 2 ∧
      1 / 4 ≤ ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1 - torusAntiE0‖ ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).2‖ ≤ 1 := fun p hp => by
    have hnz := hp_nz p hp
    simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨(mobiusPants2D_norm_ge_half_iff hnz).mpr (hp 0),
      (mobiusPants2D_norm_le_three_halves_iff hnz).mpr (hp 1), ?_, mem_closedBall_zero_iff.mp p.2.2⟩
    rw [mobiusPants2D_dist_anti hnz]
    have hle1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hpos : 0 < ‖(p.1 : Euc2)‖ := norm_pos_iff.mpr hnz
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  let F_base : Euc4 → M := S.torusMap j ∘ extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D
  let U_1 : Set Euc4 :=
    {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩
      (mobiusPants4D ⁻¹' {w : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod w).1‖})
  have hU1_open : IsOpen U_1 :=
    mobiusPants4D_contDiffOn.continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous)
      ((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous)
  have hAnnIn_cd : ContDiffOn ℝ ∞ (modelLinkingAnnulus4D α ρ ∘ mobiusPants4D) U_1 :=
    (modelLinkingAnnulus4D_contDiffOn α ρ).comp (mobiusPants4D_contDiffOn.mono inter_subset_left) fun _ hz => hz.2
  let U_2 : Set Euc4 := U_1 ∩ (modelLinkingAnnulus4D α ρ ∘ mobiusPants4D) ⁻¹' extRadShiftDom
  have hU2_open : IsOpen U_2 := hAnnIn_cd.continuousOn.isOpen_inter_preimage hU1_open isOpen_extRadShiftDom
  have hExtAnn_cd : ContDiffOn ℝ ∞ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D) U_2 :=
    (contDiffOn_extRadShift4D ε).comp (hAnnIn_cd.mono inter_subset_left) fun _ hz => hz.2
  let U_base : Set Euc4 := U_2 ∩ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D) ⁻¹' W_ext
  have hUbase_open : IsOpen U_base := hExtAnn_cd.continuousOn.isOpen_inter_preimage hU2_open hWext_open
  have hFbase_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base :=
    (S.contMDiffOn_torusMap j).comp (hExtAnn_cd.mono inter_subset_left).contMDiffOn fun _ hz => hWext_dom hz.2
  let detExt : Euc4 → ℝ := fun z =>
    Matrix.det (Matrix.of fun i l : Fin 4 =>
      fderiv ℝ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D) z (EuclideanSpace.single l (1 : ℝ)) i)
  have hdet_cont : ContinuousOn detExt U_base := by
    have hfd : ContinuousOn (fderiv ℝ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D)) U_base :=
      (hExtAnn_cd.continuousOn_fderiv_of_isOpen hU2_open (by simp)).mono inter_subset_left
    exact (Continuous.matrix_det continuous_id).comp_continuousOn
      (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun l =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn (hfd.clm_apply continuousOn_const))
  let U_base' : Set Euc4 := U_base ∩ detExt ⁻¹' {t : ℝ | t ≠ 0}
  have hUbase'_open : IsOpen U_base' := hdet_cont.isOpen_inter_preimage hUbase_open isOpen_ne
  have hFbase_cd' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base' := hFbase_cd.mono inter_subset_left
  have hFbase_bij' : ∀ z ∈ U_base', Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z) := fun z hz => by
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (F_base z) ∘ S.torusMap j) (extLinkingAnnulus4D ε α ρ (mobiusPants4D z)) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_base z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp
        (extLinkingAnnulus4D ε α ρ (mobiusPants4D z))
        ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (hWext_dom hz.1.2)))
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F_base z) ∘ S.torusMap j)
        (extLinkingAnnulus4D ε α ρ (mobiusPants4D z)) :=
      (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
    have hE_diff : DifferentiableAt ℝ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D) z :=
      (hExtAnn_cd.contDiffAt (hU2_open.mem_nhds hz.1.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_base z) ∘ S.torusMap j) ∘ (extLinkingAnnulus4D ε α ρ ∘ mobiusPants4D)) z)
    rw [fderiv_comp z hT_diff hE_diff]
    exact (S.bij_fderiv_torusMap j _ (hWext_dom hz.1.2)).comp
      ((extTM_bijective_clm_euc4_iff_det_ne_zero _).mpr hz.2)
  have hFbase_dom : handleToEuc4 '' P_base ⊆ U_base' := by
    rintro _ ⟨p, hp, rfl⟩
    have hb := hMp_bounds p hp
    have hnz := hp_nz p hp
    have hm := (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs16 hρ0 hρ32 hb.1 hb.2.1 hb.2.2.2).1
    have hU : handleToEuc4 p ∈ U_base :=
      ⟨⟨⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0; simpa [handleToEuc4] using hnz,
         by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖; linarith [hb.1]⟩,
        hm⟩, hAnn_W _ hb.1 hb.2.1 hb.2.2.2⟩
    refine ⟨hU, (extTM_bijective_clm_euc4_iff_det_ne_zero _).mp ?_⟩
    have h1 : DifferentiableAt ℝ (extLinkingAnnulus4D ε α ρ) (mobiusPants4D (handleToEuc4 p)) :=
      (((contDiffOn_extRadShift4D ε).contDiffAt (isOpen_extRadShiftDom.mem_nhds hm)).differentiableAt (by simp)).comp _
        (((modelLinkingAnnulus4D_contDiffOn α ρ).contDiffAt
          (((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous).mem_nhds
            (by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖; linarith [hb.1]))).differentiableAt (by simp))
    have h2 : DifferentiableAt ℝ mobiusPants4D (handleToEuc4 p) :=
      (mobiusPants4D_contDiffOn.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hU.1.1.1)).differentiableAt (by simp)
    rw [fderiv_comp (handleToEuc4 p) h1 h2]
    exact (extLinkingAnnulus4D_bijective_fderiv hε0 hε8 hα0 hα16 hρ0 hρ4 hb.1 hb.2.1 hb.2.2.2).comp
      (mobiusPants4D_bijective_fderiv hU.1.1.1)
  have hFbase_inj : Set.InjOn F_base (handleToEuc4 '' P_base) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hb₁ := hMp_bounds p₁ hp₁; have hb₂ := hMp_bounds p₂ hp₂
    have h1 := hWext_inj (hAnn_W _ hb₁.1 hb₁.2.1 hb₁.2.2.2) (hAnn_W _ hb₂.1 hb₂.2.1 hb₂.2.2.2) hEq
    have h2 := extLinkingAnnulus4D_injOn hε0 hε8 hα0 hα16 hρ0 hρ4
      ⟨hb₁.1, hb₁.2.1, hb₁.2.2.2⟩ ⟨hb₂.1, hb₂.2.1, hb₂.2.2.2⟩ h1
    have hfst := congrArg (fun w => (euc4ToEuc2Prod w).1) h2
    have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) h2
    simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
    have hu : (p₁.1 : Euc2) = p₂.1.1 := by
      have := congrArg mobiusPants2DInv hfst
      rwa [mobiusPants2D_leftInv (hp_nz p₁ hp₁), mobiusPants2D_leftInv (hp_nz p₂ hp₂)] at this
    exact congrArg handleToEuc4 (Prod.ext (Subtype.ext hu) (Subtype.ext hsnd))
  have hFbase_sub_ann : F_base '' (handleToEuc4 '' P_base) ⊆
      S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hMp_bounds p hp
    exact ⟨_, ⟨mobiusPants4D (handleToEuc4 p), ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩, rfl⟩, rfl⟩
  have hFbase_sub_Wext : F_base '' (handleToEuc4 '' P_base) ⊆ S.torusMap j '' W_ext := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hMp_bounds p hp
    exact ⟨_, hAnn_W _ hb.1 hb.2.1 hb.2.2.2, rfl⟩
  have hFbase_disj_S : Disjoint (F_base '' (handleToEuc4 '' P_base)) S.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hyS
    have hb := hMp_bounds p hp
    exact hAnn_not_S _ hb.1 hb.2.1 hb.2.2.2 hyS
  -- Step 7: Build the two rotated/flipped/reparametrized child gropes `G0`, `G1` from `G_A_cut`!
  have hnegα : |-α| ≤ gropeShiftBound (a + 1) := by rwa [abs_neg]
  have hnegα16 : |-α| ≤ 1 / 16 := (hnegα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  have hsep_pm : 5 * ρ ≤ |-α - α| := by
    have hsin_le_a : Real.sin α ≤ α := Real.sin_le hα0.le
    rw [show -α - α = -(2 * α) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have h01 := G_A_cut.subGropeRot_body_disjoint hnegα hαabs hρ0 hρ32 hsep_pm
  rcases hSN : G_A_cut.subGropeRot hnegα hρ0 hρ32 with ⟨G_subNeg, hsubNeg_body, hsubNeg_caps, hsubNeg_open, hsubNeg_inter⟩
  rcases hSP : G_A_cut.subGropeRot hαabs hρ0 hρ32 with ⟨G_subPos, hsubPos_body, hsubPos_caps, hsubPos_open, hsubPos_inter⟩
  rw [hSN, hSP] at h01
  obtain ⟨G_flipNeg, hflipNeg_body, hflipNeg_caps, hflipNeg_open⟩ := SmoothModelGrope4D.flipV G_subNeg
  obtain ⟨G0, hG0_body, hG0_caps, hG0_open⟩ := SmoothModelGrope4D.reparamDiscAuto G_flipNeg DiscAuto2D.mobiusNeg
  obtain ⟨G1, hG1_body, hG1_caps, hG1_open⟩ := SmoothModelGrope4D.reparamDiscAuto G_subPos DiscAuto2D.mobiusPos
  let b_cut : FramedDiskBoundary M K := extTM_gropeBdry G_A_cut
  let b0 := (b_cut.subDiscRot hnegα16 hρ0 hρ32).flipV.reparamDiscAuto DiscAuto2D.mobiusNeg
  let b1 := (b_cut.subDiscRot hαabs16 hρ0 hρ32).reparamDiscAuto DiscAuto2D.mobiusPos
  let b_k : Fin 2 → FramedDiskBoundary M K := fun k => match k with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1
  let G_k : ∀ k : Fin 2, SmoothModelGrope4D (b_k k) (a + 1) := fun k => match k with | ⟨0, _⟩ => G0 | ⟨1, _⟩ => G1
  have hb_k_eq : ∀ (k : Fin 2) (p : attachingRegion),
      (b_k k).map p = F_base (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun k p => by
    fin_cases k
    · dsimp only [Fin.zero_eta, Fin.isValue, b_k, b0, c, r, Matrix.cons_val_zero, F_base, Function.comp_apply,
        FramedDiskBoundary.reparamDiscAuto, FramedDiskBoundary.flipV, FramedDiskBoundary.subDiscRot]
      have hb_match := hbcut_eq (subDiscRotAttachingCoord hnegα16 hρ0 hρ32 (flipVAttachingCoord (DiscAuto2D.mobiusNeg.attachingCoord p)))
      rw [G_A_cut.stage.agrees_b] at hb_match
      rw [show b_cut.map (subDiscRotAttachingCoord hnegα16 hρ0 hρ32 (flipVAttachingCoord (DiscAuto2D.mobiusNeg.attachingCoord p))) = _ from hb_match]
      have hArg : mobiusPants4D (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((1 / 2 : ℝ) • (DiscAuto2D.mobiusNeg.attachingCoord p).1.1.1,
            (DiscAuto2D.mobiusNeg.attachingCoord p).1.2.1) := by
        simp only [mobiusPants4D, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, DiscAuto2D.attachingCoord, DiscAuto2D.mobiusNeg]
        rw [mobiusNeg2D_pants_match (mem_sphere_zero_iff_norm.mp p.2)]
      rw [hArg, extLinkingAnnulus4D, modelLinkingAnnulus4D_neg_end hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusNeg.attachingCoord p)]
      congr 3
    · dsimp only [Fin.mk_one, Fin.isValue, b_k, b1, c, r, Matrix.cons_val_one, Matrix.cons_val_zero, F_base,
        Function.comp_apply, FramedDiskBoundary.reparamDiscAuto, FramedDiskBoundary.subDiscRot]
      have hb_match := hbcut_eq (subDiscRotAttachingCoord hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusPos.attachingCoord p))
      rw [G_A_cut.stage.agrees_b] at hb_match
      rw [show b_cut.map (subDiscRotAttachingCoord hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusPos.attachingCoord p)) = _ from hb_match]
      have hArg : mobiusPants4D (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((3 / 2 : ℝ) • (DiscAuto2D.mobiusPos.attachingCoord p).1.1.1,
            (DiscAuto2D.mobiusPos.attachingCoord p).1.2.1) := by
        simp only [mobiusPants4D, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, DiscAuto2D.attachingCoord, DiscAuto2D.mobiusPos]
        rw [mobiusPos2D_pants_match (mem_sphere_zero_iff_norm.mp p.2)]
      rw [hArg, extLinkingAnnulus4D, modelLinkingAnnulus4D_pos_end hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusPos.attachingCoord p)]
  -- Step 8: Show `G_A_cut.bodyCarrier ∩ AnnImg ⊆ range b_cut.map` via `‖torusThickInvV‖` comparison!
  have hGAcut_inter_ann : SmoothModelGrope4D.bodyCarrier G_A_cut ∩
      (S.torusMap j '' (extLinkingAnnulus4D ε α ρ '' K_ann_dom)) ⊆
      Set.range (G_A_cut.stage.baseMap ∘ fun p : attachingRegion => handleToEuc4 p.1) := by
    rintro y ⟨hyG, ⟨_, ⟨z_b, hz_b, rfl⟩, rfl⟩⟩
    have hwB_Wext : extLinkingAnnulus4D ε α ρ z_b ∈ W_ext := hAnn_W _ hz_b.1 hz_b.2.1 hz_b.2.2
    have hnot_Krem : S.torusMap j (extLinkingAnnulus4D ε α ρ z_b) ∉ K_rem := fun hk => hwB_Wext.2.2 (Or.inl (Or.inr hk))
    rcases hyG with ((hySt | hyCA) | hyCB)
    · rcases hySt with ⟨_, ⟨p_a, hp_a, rfl⟩, hEq_a⟩ | hyT
      · change G_A.stage.baseMap (collarShrink4D c_A (handleToEuc4 p_a)) = S.torusMap j (extLinkingAnnulus4D ε α ρ z_b) at hEq_a
        have hnf : ‖(euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1‖ = collarShrink1D c_A ‖(p_a.1 : Euc2)‖ := by
          rw [collarShrink4D_norm_fst hcA0.le hcA_32, euc4ToEuc2Prod_handleToEuc4]
        have hle_cA : collarShrink1D c_A ‖(p_a.1 : Euc2)‖ ≤ 1 - c_A := by
          rw [← collarShrink1D_one c_A]
          exact (strictMono_collarShrink1D hcA0.le hcA_32).monotone (mem_closedBall_zero_iff.mp p_a.1.2)
        let q_a : StandardHandle :=
          (⟨(euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1, mem_closedBall_zero_iff.mpr (by rw [hnf]; linarith)⟩, p_a.2)
        have hqa_eq : handleToEuc4 q_a = collarShrink4D c_A (handleToEuc4 p_a) := by
          have hsnd : (p_a.2 : Euc2) = (euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).2 := by
            rw [collarShrink4D_snd, euc4ToEuc2Prod_handleToEuc4]
          change euc2ProdToEuc4 ((euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1, (p_a.2 : Euc2)) = _
          rw [hsnd]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
        have hqa_pb : q_a ∈ puncturedDiscBase gA hgA := by
          by_cases hle2 : ‖(p_a.1 : Euc2)‖ ≤ 1 / 2
          · have : handleToEuc4 q_a = handleToEuc4 p_a :=
              hqa_eq.trans (collarShrink4D_eq_self (by simpa [handleToEuc4] using hle2))
            rwa [isEmbedding_handleToEuc4.injective this]
          · intro l; by_contra hlt; push Not at hlt
            have hlt4 := punctureBall_norm_lt_quarter hgA l hlt.le
            have hq_norm : (1 / 2 : ℝ) < ‖(q_a.1 : Euc2)‖ := by
              change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1‖
              rw [hnf]; have hgt := strictMono_collarShrink1D hcA0.le hcA_32 (not_le.mp hle2)
              rwa [collarShrink1D_eq_self le_rfl] at hgt
            linarith
        have hqa_gt : 1 - δ_small < ‖(q_a.1 : Euc2)‖ := by
          by_contra hle; push Not at hle
          exact hnot_Krem (Or.inl (Or.inl (Or.inl ⟨handleToEuc4 q_a, ⟨q_a, ⟨hqa_pb, hle⟩, rfl⟩, hqa_eq.symm ▸ hEq_a⟩)))
        have hqa_le_cA : ‖(q_a.1 : Euc2)‖ ≤ 1 - c_A := by
          change ‖(euc4ToEuc2Prod (collarShrink4D c_A (handleToEuc4 p_a))).1‖ ≤ 1 - c_A; rw [hnf]; exact hle_cA
        have hqa_col : G_A.stage.baseMap (handleToEuc4 q_a) =
            S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a))) :=
          hGA_col q_a (by linarith)
        -- Show `w_A := extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a)) ∈ W_tor0`!
        have hqa_pos : 0 < ‖(q_a.1 : Euc2)‖ := by linarith
        let u_dir : Euc2 := ‖(q_a.1 : Euc2)‖⁻¹ • q_a.1.1
        have hudir1 : ‖u_dir‖ = 1 := by
          dsimp only [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hqa_pos, inv_mul_cancel₀ hqa_pos.ne']
        let r_att : attachingRegion := ⟨(⟨u_dir, mem_closedBall_zero_iff.mpr hudir1.le⟩, q_a.2), mem_sphere_zero_iff_norm.mpr hudir1⟩
        let lam_A : ℝ := 1 + Λ_A * (1 - ‖(q_a.1 : Euc2)‖)
        have hcl_A : collarLinMap Λ_A (handleToEuc4 q_a) =
            euc2ProdToEuc4 ((1 - Λ_A * (1 - ‖(q_a.1 : Euc2)‖)) • u_dir, q_a.2.1) := by
          unfold collarLinMap handleToEuc4; dsimp only [u_dir]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
        have h1m_pos : 0 < 1 - Λ_A * (1 - ‖(q_a.1 : Euc2)‖) := by nlinarith
        have hnu_cl : ‖(1 - Λ_A * (1 - ‖(q_a.1 : Euc2)‖)) • u_dir‖ = 1 - Λ_A * (1 - ‖(q_a.1 : Euc2)‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos, hudir1, mul_one]
        have hwA_eq : extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a)) =
            torusThickMap u_dir (rotAngle2D ((q_a.2 : Euc2) 0 / 8) torusAntiE0)
              (lam_A • rotAngle2D ((q_a.2 : Euc2) 1 / 8) torusBaseE0) := by
          rw [hcl_A]; unfold extBasisModel4D; dsimp only [lam_A]
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnu_cl, Bool.false_eq_true, ↓reduceIte]
          rw [smul_smul, inv_mul_cancel₀ h1m_pos.ne', one_smul]
          congr 1; congr 1; ring
        have hwA_W0 : extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a)) ∈ W_tor0 := by
          have hΛδ : Λ_A * δ_small ≤ r_W0 / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Λ_A)).mp hδs_W0; linarith only [this]
          exact hrW0_sub (extTM_collar_mem_thickening hΛA0 hΛA2 hrW0_pos q_a (by linarith)
            (by nlinarith only [hΛA0, hqa_gt, hΛδ, hrW0_pos]))
        have hEq_tor : extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a)) =
            extLinkingAnnulus4D ε α ρ z_b :=
          hW0_inj hwA_W0 hwB_Wext.1 (by rw [← hqa_col, hqa_eq]; exact hEq_a)
        have hnormA : ‖torusThickInvV (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q_a)))‖ = lam_A := by
          rw [hwA_eq]
          have hφ_norm : ‖rotAngle2D ((q_a.2 : Euc2) 0 / 8) torusAntiE0‖ = 1 := by
            rw [norm_rotAngle2D, norm_torusAntiE0]
          have hvn : ‖lam_A • rotAngle2D ((q_a.2 : Euc2) 1 / 8) torusBaseE0‖ = lam_A := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [lam_A]; nlinarith only [hΛA0, mem_closedBall_zero_iff.mp q_a.1.2]),
              norm_rotAngle2D, norm_torusBaseE0, mul_one]
          have hinv := torusThickMap_wide_inv_ext hudir1 hφ_norm
            (show ‖lam_A • rotAngle2D ((q_a.2 : Euc2) 1 / 8) torusBaseE0‖ < 2 by
              rw [hvn]; dsimp [lam_A]; nlinarith only [hΛA0, hΛA2, mem_closedBall_zero_iff.mp q_a.1.2, norm_nonneg (q_a.1 : Euc2)])
          rw [hinv.2.2.2, hvn]
        have hnormB := (extLinkingAnnulus4D_norm_v_bounds hε0 hε8 hαabs16 hρ0 hρ32 hz_b.1 hz_b.2.1 hz_b.2.2).2
        rw [← hEq_tor, hnormA] at hnormB
        have hqa_eq_cA : ‖(q_a.1 : Euc2)‖ = 1 - c_A := by
          have : Λ_A * (1 - ‖(q_a.1 : Euc2)‖) ≤ Λ_A * c_A := by
            dsimp only [lam_A, c_A] at hnormB ⊢
            rw [mul_div_cancel₀ _ hΛA0.ne']; linarith
          nlinarith [hqa_le_cA]
        refine ⟨r_att, ?_⟩
        change G_A_cut.stage.baseMap (handleToEuc4 r_att.1) = S.torusMap j (extLinkingAnnulus4D ε α ρ z_b)
        rw [G_A_cut.stage.agrees_b r_att]
        change G_A.stage.baseMap (euc2ProdToEuc4 ((1 - c_A) • r_att.1.1.1, r_att.1.2.1)) = _
        have harg : euc2ProdToEuc4 ((1 - c_A) • r_att.1.1.1, r_att.1.2.1) = handleToEuc4 q_a := by
          dsimp only [r_att, u_dir, handleToEuc4]
          rw [← hqa_eq_cA, smul_smul, mul_inv_cancel₀ hqa_pos.ne', one_smul]
        rw [harg, hqa_eq]; exact hEq_a
      · exact (hnot_Krem (Or.inl (Or.inl (Or.inr hyT)))).elim
    · exact (hnot_Krem (Or.inl (Or.inr hyCA))).elim
    · exact (hnot_Krem (Or.inr hyCB)).elim
  have hGAcut_inter_base : SmoothModelGrope4D.bodyCarrier G_A_cut ∩ (F_base '' (handleToEuc4 '' P_base)) ⊆
      Set.range (G_A_cut.stage.baseMap ∘ fun p : attachingRegion => handleToEuc4 p.1) :=
    fun y ⟨hy1, hy2⟩ => hGAcut_inter_ann ⟨hy1, by
      rcases hFbase_sub_ann hy2 with ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩⟩
  have hGk_body_eq : (SmoothModelGrope4D.bodyCarrier (G_k 0) = SmoothModelGrope4D.bodyCarrier G_subNeg) ∧
      (SmoothModelGrope4D.bodyCarrier (G_k 1) = SmoothModelGrope4D.bodyCarrier G_subPos) :=
    ⟨hG0_body.trans hflipNeg_body, hG1_body⟩
  have hGk_sub_GAcut : ∀ k : Fin 2, SmoothModelGrope4D.bodyCarrier (G_k k) ⊆ SmoothModelGrope4D.bodyCarrier G_A_cut ∧
      SmoothModelGrope4D.capsCarrier (G_k k) ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier (G_k k) ⊆ SmoothModelGrope4D.openCapsCarrier G_A := fun k => by
    fin_cases k
    · exact ⟨hGk_body_eq.1 ▸ hsubNeg_body,
        hcut_caps ▸ (hG0_caps.trans hflipNeg_caps) ▸ hsubNeg_caps,
        hcut_open ▸ (hG0_open.trans hflipNeg_open) ▸ hsubNeg_open⟩
    · exact ⟨hGk_body_eq.2 ▸ hsubPos_body,
        hcut_caps ▸ hG1_caps ▸ hsubPos_caps,
        hcut_open ▸ hG1_open ▸ hsubPos_open⟩
  have hG_pw : Pairwise fun k₁ k₂ : Fin 2 =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_k k₁)) (SmoothModelGrope4D.bodyCarrier (G_k k₂)) := by
    intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂
    · exact False.elim (hne rfl)
    · rw [hGk_body_eq.1, hGk_body_eq.2]; exact h01
    · rw [hGk_body_eq.2, hGk_body_eq.1]; exact h01.symm
    · exact False.elim (hne rfl)
  have hG_inter_base : ∀ k : Fin 2,
      SmoothModelGrope4D.bodyCarrier (G_k k) ∩ (F_base '' (handleToEuc4 '' P_base)) = Set.range (b_k k).map := fun k => by
    apply Subset.antisymm
    · rintro y ⟨hyG, hyB⟩
      have hy_bcut : y ∈ Set.range (G_A_cut.stage.baseMap ∘ fun p : attachingRegion => handleToEuc4 p.1) :=
        hGAcut_inter_base ⟨(hGk_sub_GAcut k).1 hyG, hyB⟩
      have hy_bcut' : y ∈ Set.range b_cut.map := by
        rcases hy_bcut with ⟨p, rfl⟩; exact ⟨p, (G_A_cut.stage.agrees_b p).symm⟩
      fin_cases k
      · have hy0 := (Set.ext_iff.mp hsubNeg_inter y).mp ⟨hGk_body_eq.1 ▸ hyG, hy_bcut'⟩
        change y ∈ Set.range b0.map
        rw [FramedDiskBoundary.range_reparamDiscAuto, FramedDiskBoundary.range_flipV]; exact hy0
      · have hy1 := (Set.ext_iff.mp hsubPos_inter y).mp ⟨hGk_body_eq.2 ▸ hyG, hy_bcut'⟩
        change y ∈ Set.range b1.map
        rw [FramedDiskBoundary.range_reparamDiscAuto]; exact hy1
    · refine subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_k k)) ?_
      rintro _ ⟨p, rfl⟩; rw [hb_k_eq k p]
      let u_p : Euc2 := c k + r k • p.1.1.1
      have hup_le : ‖u_p‖ ≤ 1 := by
        dsimp only [u_p]
        calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
          _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hc_in k).le
      let q : StandardHandle := (⟨u_p, mem_closedBall_zero_iff.mpr hup_le⟩, p.1.2)
      refine ⟨handleToEuc4 q, ⟨q, fun l => ?_, rfl⟩, by simp [affDisc4D, handleToEuc4, q, u_p]⟩
      by_cases hlk : l = k
      · subst hlk; change r l ≤ ‖(c l + r l • p.1.1.1) - c l‖
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l), mem_sphere_zero_iff_norm.mp p.2, mul_one]
      · have hsep := hc_disj hlk
        have htri : ‖c l - c k‖ ≤ ‖u_p - c l‖ + ‖u_p - c k‖ := by
          rw [show c l - c k = (u_p - c k) - (u_p - c l) by abel]; exact (norm_sub_le _ _).trans (by rw [add_comm])
        have hdk : ‖u_p - c k‖ = r k := by
          dsimp [u_p]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        change r l ≤ ‖u_p - c l‖; linarith
  -- Step 9: Build `D_ext` and the `V_s`-parameterized `T_ext` builder!
  let V_seam : Set M := V_amb \ (S.toThickened.thickening ∪ A_avoid)
  have hVseam_open : IsOpen V_seam := hVamb_open.sdiff (S.toThickened.isCompact_thickening.isClosed.union hA_closed)
  have hVseam_bk : ∀ k : Fin 2, Set.range (b_k k).map ⊆ V_seam := fun k x hx => by
    have hfb : x ∈ F_base '' (handleToEuc4 '' P_base) := ((hG_inter_base k).symm.subset hx).2
    rcases hFbase_sub_Wext hfb with ⟨w, hwW, rfl⟩
    exact ⟨hwW.2.1, fun h => h.elim
      (fun hS => Set.disjoint_left.mp hFbase_disj_S hfb hS)
      (fun hA => hwW.2.2 (Or.inl (Or.inl hA)))⟩
  have hbk_sub_circles : ∀ k : Fin 2, Set.range (b_k k).map ⊆
      S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
        {z : Euc4 | (‖(euc4ToEuc2Prod z).1‖ = 1 / 2 ∨ ‖(euc4ToEuc2Prod z).1‖ = 3 / 2) ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := fun k => by
    rintro _ ⟨p, rfl⟩; rw [hb_k_eq k p]
    refine ⟨_, ⟨mobiusPants4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)), ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · fin_cases k
      · left; dsimp only [Fin.zero_eta, Fin.isValue, mobiusPants4D, affDisc4D, handleToEuc4, c, r, Matrix.cons_val_zero]
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [mobiusNeg2D_pants_match (mem_sphere_zero_iff_norm.mp p.2),
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have h1 : ‖(DiscAuto2D.mobiusNeg.attachingCoord p).1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp (DiscAuto2D.mobiusNeg.attachingCoord p).2
        simpa [DiscAuto2D.attachingCoord, DiscAuto2D.mobiusNeg] using h1
      · right; dsimp only [Fin.mk_one, Fin.isValue, mobiusPants4D, affDisc4D, handleToEuc4, c, r, Matrix.cons_val_one, Matrix.cons_val_zero]
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [mobiusPos2D_pants_match (mem_sphere_zero_iff_norm.mp p.2),
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have h1 : ‖(DiscAuto2D.mobiusPos.attachingCoord p).1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp (DiscAuto2D.mobiusPos.attachingCoord p).2
        simpa [DiscAuto2D.attachingCoord, DiscAuto2D.mobiusPos] using h1
    · simpa [mobiusPants4D, affDisc4D, handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2
  have hFbase_K : Disjoint (F_base '' (handleToEuc4 '' P_base)) K := hWext_K.mono_left hFbase_sub_Wext
  let b_ext := extLinkAnnMeridBdry S j hWext_dom hWext_inj hWext_K hε0 hε8 hα0 hα16 hρ0 hρ4 hAnn_W
  obtain ⟨D_ext, hD_inj, hD_range, hD_Wext, hD_center, hD_fr, hD_uniq⟩ :=
    exists_extLinkAnnMeridCap S j hWext_open hWext_dom hWext_inj hWext_K hε0 hε8 hα0 hα16 hρ0 hρ4 hAnn_W
  have hD_sub : Set.range D_ext.disc.framing ⊆ V_seam := by
    rw [hD_range]; rintro _ ⟨_, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩
    have hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ := by
      have := norm_sub_norm_le torusAntiE0 (euc4ToEuc2Prod z).1
      rw [norm_torusAntiE0, norm_sub_rev] at this; linarith
    have hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 := by
      have := norm_sub_norm_le (euc4ToEuc2Prod z).1 torusAntiE0
      rw [norm_torusAntiE0] at this; linarith
    have hw := hAnn_W z hu1 hu2 hz2
    exact ⟨hw.2.1, fun h => h.elim (fun hS => hAnn_not_S z hu1 hu2 hz2 hS) (fun hA => hw.2.2 (Or.inl (Or.inl hA)))⟩
  -- Build `G_sub0 := G_A_cut.subGropeRot (0, ρ)` and `B_pm := G_subNeg ∪ G_subPos`!
  have h0_bd : |(0 : ℝ)| ≤ gropeShiftBound (a + 1) := by rw [abs_zero]; unfold gropeShiftBound; positivity
  have hsep0p : 5 * ρ ≤ |(0 : ℝ) - α| := by
    have := Real.sin_le hα0.le; rw [zero_sub, abs_neg, abs_of_pos hα0]; linarith
  have hsep0n : 5 * ρ ≤ |(0 : ℝ) - (-α)| := by
    have := Real.sin_le hα0.le; rw [sub_neg_eq_add, zero_add, abs_of_pos hα0]; linarith
  have h0_neg := G_A_cut.subGropeRot_body_disjoint h0_bd hnegα hρ0 hρ32 hsep0n
  have h0_pos := G_A_cut.subGropeRot_body_disjoint h0_bd hαabs hρ0 hρ32 hsep0p
  rcases hS0 : G_A_cut.subGropeRot h0_bd hρ0 hρ32 with ⟨G_sub0, hsub0_body, hsub0_caps, hsub0_open, hsub0_inter⟩
  rw [hS0, hSN] at h0_neg; rw [hS0, hSP] at h0_pos
  let B_pm : Set M := SmoothModelGrope4D.bodyCarrier G_subNeg ∪ SmoothModelGrope4D.bodyCarrier G_subPos
  have hGcut_disj_gt : Disjoint (SmoothModelGrope4D.bodyCarrier G_A_cut)
      (G_A.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | 1 - c_A < ‖(p.1 : Euc2)‖})) :=
    G_A.shrinkOuterCollar_disj_gt hcA0 hcA_32
  have hBpm_disj_col : Disjoint B_pm
      (G_A.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | 1 - c_A ≤ ‖(p.1 : Euc2)‖ ∧
        (‖(p.1 : Euc2)‖ = 1 - c_A → ‖(p.2 : Euc2)‖ ≤ ρ)})) := by
    rw [Set.disjoint_left]; rintro y hyB ⟨_, ⟨p, ⟨hge, heq_ρ⟩, rfl⟩, rfl⟩
    rcases lt_or_eq_of_le hge with hlt | heq
    · rcases hyB with hyN | hyP
      · exact Set.disjoint_left.mp hGcut_disj_gt (hsubNeg_body hyN) ⟨handleToEuc4 p, ⟨p, hlt, rfl⟩, rfl⟩
      · exact Set.disjoint_left.mp hGcut_disj_gt (hsubPos_body hyP) ⟨handleToEuc4 p, ⟨p, hlt, rfl⟩, rfl⟩
    · have hp_ρ : ‖(p.2 : Euc2)‖ ≤ ρ := heq_ρ heq.symm
      have hp_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith
      let u_dir : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
      have hud1 : ‖u_dir‖ = 1 := by
        dsimp [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
      let r_att : attachingRegion := ⟨(⟨u_dir, mem_closedBall_zero_iff.mpr hud1.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hud1⟩
      have hb_eq : b_cut.map r_att = G_A.stage.baseMap (handleToEuc4 p) := by
        change G_A.stage.baseMap (euc2ProdToEuc4 ((1 - c_A) • u_dir, p.2.1)) = G_A.stage.baseMap (handleToEuc4 p)
        congr 1; dsimp [u_dir, handleToEuc4]; rw [heq, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
      have hp0 : |(p.2 : Euc2) 0| ≤ ρ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans hp_ρ
      rcases hyB with hyN | hyP
      · rcases (Set.ext_iff.mp hsubNeg_inter _).mp ⟨hyN, ⟨r_att, hb_eq⟩⟩ with ⟨q, hqEq⟩
        have hEqA := congrArg (fun a : attachingRegion => (a.1.2 : Euc2) 0) (b_cut.isEmbedding.injective (hqEq.trans hb_eq.symm))
        simp only [subDiscRotAttachingCoord, r_att, Matrix.cons_val_zero, Real.sin_neg] at hEqA
        have hq1 : |(q.1.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        nlinarith [(abs_le.mp hq1).1, (abs_le.mp hq1).2, (abs_le.mp hp0).1, (abs_le.mp hp0).2, hρ, hρ0, hsinα_pos]
      · rcases (Set.ext_iff.mp hsubPos_inter _).mp ⟨hyP, ⟨r_att, hb_eq⟩⟩ with ⟨q, hqEq⟩
        have hEqA := congrArg (fun a : attachingRegion => (a.1.2 : Euc2) 0) (b_cut.isEmbedding.injective (hqEq.trans hb_eq.symm))
        simp only [subDiscRotAttachingCoord, r_att, Matrix.cons_val_zero] at hEqA
        have hq1 : |(q.1.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        nlinarith [(abs_le.mp hq1).1, (abs_le.mp hq1).2, (abs_le.mp hp0).1, (abs_le.mp hp0).2, hρ, hρ0, hsinα_pos]
  have hCol_W : ∀ p : StandardHandle, 1 - c_A ≤ ‖(p.1 : Euc2)‖ →
      extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p)) ∈ W_tor0 := fun p hp => by
    have hΛδ : Λ_A * δ_small ≤ r_W0 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Λ_A)).mp hδs_W0; linarith only [this]
    have hΛc : Λ_A * c_A = ε := by dsimp [c_A]; field_simp [hΛA0.ne']
    exact hrW0_sub (extTM_collar_mem_thickening hΛA0 hΛA2 hrW0_pos p (by linarith)
      (by nlinarith only [hΛA0, hp, hΛδ, hrW0_pos, hε_Λδ, hΛc]))
  refine ⟨ε, W_tor0, b_ext, b_cut, D_ext, hρ32, G_sub0, B_pm,
    hε0, hε_max, hε8, hcA_δA, hcA_32, hW0_open, htor_W0, hW0_dom, hW0_inj,
    hD_inj, hD_sub, hD_center, hD_fr, ?_,
    fun p => rfl, hsub0_body.trans hcut_body, hcut_caps ▸ hsub0_caps, hcut_open ▸ hsub0_open,
    hsub0_inter, h0_neg.union_right h0_pos,
    ((SmoothModelGrope4D.isCompact_bodyCarrier G_subNeg).union (SmoothModelGrope4D.isCompact_bodyCarrier G_subPos)).isClosed,
    union_subset (hsubNeg_body.trans (hcut_body.trans sdiff_subset)) (hsubPos_body.trans (hcut_body.trans sdiff_subset)),
    hGcut_disj_gt.mono_left hsub0_body, hBpm_disj_col,
    fun z h1 h2 h3 => (hAnn_W z h1 h2 h3).1, hCol_W,
    (by rintro _ ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
        have hw := hAnn_W z h1 h2 h3
        exact ⟨hw.2.1, fun h => h.elim (fun hS => hAnn_not_S z h1 h2 h3 hS) (fun hA => hw.2.2 (Or.inl (Or.inl hA)))⟩),
    (by rintro y ⟨hy0, hyA⟩
        have hyb := hGAcut_inter_ann ⟨hsub0_body hy0, hyA⟩
        have hyb' : y ∈ Set.range b_cut.map := by rcases hyb with ⟨p, rfl⟩; exact ⟨p, (G_A_cut.stage.agrees_b p).symm⟩
        exact (Set.ext_iff.mp hsub0_inter y).mp ⟨hy0, hyb'⟩), ?_⟩
  · intro x φ r' hr'1 hr'hi hEq hW0mem
    have hmem_Wext : torusThickMap torusAntiE0 φ.1 (r' • torusAntiE0) ∈ W_ext := by
      rcases hD_Wext ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ with ⟨w, hwW, hwEq⟩
      rw [← hW0_inj hwW.1 hW0mem (hwEq.trans hEq)]; exact hwW
    exact hD_uniq x φ r' hr'1 hr'hi hEq hmem_Wext
  · intro V_s hVs_open hVs_circ
    obtain ⟨T_ext, hT_body, hT_caps, hT_open⟩ := attachHeightAGropesToBase
      (b := b_ext) (a := a) (m := 2) (by omega)
      c r hr0 hc_in hc_disj F_base U_base' hUbase'_open hFbase_cd' hFbase_bij'
      hFbase_dom hFbase_inj hFbase_K (fun _ => rfl)
      b_k hb_k_eq G_k hG_inter_base hG_pw
      (fun k => (hVamb_openCaps.symm).mono (hGk_sub_GAcut k).2.2 (hFbase_sub_Wext.trans hWext_Vamb))
      (fun k₁ k₂ => (hGA_openCaps_disj.mono_right subset_union_right).mono (hGk_sub_GAcut k₁).2.2
        ((hGk_sub_GAcut k₂).1.trans (hcut_body.trans sdiff_subset)))
      (V_s ∩ V_seam) (hVs_open.inter hVseam_open)
      (fun k => subset_inter ((hbk_sub_circles k).trans hVs_circ) (hVseam_bk k))
      (hVamb_K.mono_left (inter_subset_right.trans sdiff_subset))
      (fun k => (hVamb_openCaps.mono_left (inter_subset_right.trans sdiff_subset)).mono_right (hGk_sub_GAcut k).2.2)
    have hT_body_sub : SmoothModelGrope4D.bodyCarrier T_ext ⊆
        (S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
          {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
        B_pm ∪ (V_s ∩ V_seam) := by
      refine hT_body.trans (union_subset (union_subset ?_ ?_) subset_union_right)
      · exact hFbase_sub_ann.trans (subset_union_left.trans subset_union_left)
      · refine iUnion_subset fun k => ?_; fin_cases k
        · exact hGk_body_eq.1.le.trans (subset_union_left.trans (subset_union_right.trans subset_union_left))
        · exact hGk_body_eq.2.le.trans (subset_union_right.trans (subset_union_right.trans subset_union_left))
    have hT_disj_S : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S.toThickened.thickening := by
      refine Disjoint.mono_left hT_body_sub (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
      · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩ hS; exact hAnn_not_S z h1 h2 h3 hS
      · exact Disjoint.union_left
          (by rw [Set.disjoint_left]; intro x hx hxS; exact (hcut_body (hsubNeg_body hx)).2 (hGA_inter_S ▸ ⟨(hcut_body (hsubNeg_body hx)).1, hxS⟩))
          (by rw [Set.disjoint_left]; intro x hx hxS; exact (hcut_body (hsubPos_body hx)).2 (hGA_inter_S ▸ ⟨(hcut_body (hsubPos_body hx)).1, hxS⟩))
      · rw [Set.disjoint_left]; rintro x ⟨_, _, hx⟩ hxS; exact hx (Or.inl hxS)
    exact ⟨T_ext, hT_body_sub, hT_disj_S,
      hT_caps ▸ iUnion_subset fun k => (hGk_sub_GAcut k).2.1,
      hT_open ▸ iUnion_subset fun k => (hGk_sub_GAcut k).2.2⟩

end ExtPuncturedSphereLikeGrope

end Poincare4DModern.Core
