import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_StandardBodyTower4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_ThreeLevelTowerChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 03B:
# Exact Outer-Cap Collar Gluing & Height-4 → `P1BStep3OutletHeight2Grope` Balanced Contraction
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_03B_CollarGlueAndHeight4To24D`)

Proves two general, interface-independent engines closing the `collar` + `leaf_balanced` bridge
for `P1BStep3OutletHeight2Grope` (handling BOTH `m = 0` and `m ≥ 1` uniformly without duplicating
`attachHeightAGropesToBase`!):
1. **`p1bStep3_uniEng_grope_attach_outerCapCollar`**:
   Given ANY embedded `SmoothCap4D b` (`Function.Injective C.disc.framing`), radius `r₀ ∈ [1/2, 1)`,
   shrunk inner boundary `b_in` at `‖u‖ = r₀`, and ANY height-`(a + 1)` grope `G_in` on `b_in`
   whose body meets `C.disc.framing '' {r₀ ≤ ‖u‖ ≤ 1}` only along `range b_in.map` and whose
   `openCapsCarrier` avoids `C.disc.framing '' {r₀ ≤ ‖u‖ ≤ 1}`, glues the outer collar
   `C.disc.extMap` onto `G_in` inside `V_seam` to return `G_out : SmoothModelGrope4D b (a + 1)` with:
   - `∃ R_col < 1, ∀ z : Euc4, R_col < ‖(euc4ToEuc2Prod z).1‖ → G_out.stage.baseMap z = C.disc.extMap z`
     (immediate `P1BStep3OutletHeight2Grope.collar`!),
   - `G_out.bodyCarrier ⊆ G_in.bodyCarrier ∪ C.disc.framing '' {r₀ ≤ ‖u‖ ≤ 1} ∪ V_seam`,
   - `G_out.capsCarrier = G_in.capsCarrier`, `G_out.openCapsCarrier = G_in.openCapsCarrier`!
2. **`p1bStep3_uniEng_height4_family_to_outletHeight2Gropes`**:
   Given ANY finite family of body-disjoint height-4 gropes `G4 : ∀ i : ι, SmoothModelGrope4D (b i) 4`
   inside `U_open \ Z_ext` whose Stage-1 `baseMap`s satisfy the OAI outlet collar germs `hCol i`,
   applies compiled `p1bStep3_height2_family_balanced_contract` (`Close3A_01`) ONCE across all
   Stage-2 height-2 sub-gropes of all `G4 i` simultaneously to emit globally pairwise
   full-carrier-disjoint **`G2 : ∀ i : ι, P1BStep3OutletHeight2Grope orient K_obs (g i) (Φ i)`**
   with ALL 7 fields verified (including `collar`, `leaf_pw`, `leaf_open_body`, `leaf_transverse`,
   `leaf_fin`, `leaf_no_triple`, `leaf_balanced = 0`, and `obs_clear`)!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology unitInterval Manifold ContDiff BigOperators

section CollarGlueAndHeight4To2

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Exact Outer-Cap Collar Gluing (`G_in` on `r₀` → `G_out` on `b` matching `C.disc.extMap`) -/

set_option maxHeartbeats 3600000 in
/-- **Exact Outer-Cap Collar Gluing (`p1bStep3_uniEng_grope_attach_outerCapCollar`)**:
Glues the outer annulus `{r₀ ≤ ‖u‖ ≤ 1}` of an embedded cap `C : SmoothCap4D b` smoothly onto
`G_in : SmoothModelGrope4D b_in (a + 1)` inside open `V_seam`, returning `G_out : SmoothModelGrope4D b (a + 1)`
whose `stage.baseMap` agrees **identically** with `C.disc.extMap` on `{R_col < ‖(euc4ToEuc2Prod z).1‖}`
(for some `R_col < 1`, hence on a full 4D open neighborhood of `attachingCircle`)! -/
theorem p1bStep3_uniEng_grope_attach_outerCapCollar
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (C : SmoothCap4D b) (hC_inj : Function.Injective C.disc.framing)
    {r₀ : ℝ} (hr₀_lo : 1 / 2 ≤ r₀) (hr₀_lt : r₀ < 1)
    {b_in : FramedDiskBoundary M K}
    (hb_in : ∀ p : attachingRegion,
      b_in.map p = C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p.1)))
    (G_in : SmoothModelGrope4D b_in (a + 1))
    (hGin_inter_ann : SmoothModelGrope4D.bodyCarrier G_in ∩
      (C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}) = Set.range b_in.map)
    (hGin_open_disj_ann : Disjoint (SmoothModelGrope4D.openCapsCarrier G_in)
      (C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : Set.range b_in.map ⊆ V_seam)
    (hVseam_K : Disjoint V_seam K)
    (hVseam_openCaps : Disjoint V_seam (SmoothModelGrope4D.openCapsCarrier G_in)) :
    ∃ (G_out : SmoothModelGrope4D b (a + 1)) (R_col : ℝ),
      R_col < 1 ∧
      (∀ z : Euc4, R_col < ‖(euc4ToEuc2Prod z).1‖ → G_out.stage.baseMap z = C.disc.extMap z) ∧
      SmoothModelGrope4D.bodyCarrier G_out ⊆
        SmoothModelGrope4D.bodyCarrier G_in ∪
          (C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}) ∪ V_seam ∧
      SmoothModelGrope4D.capsCarrier G_out = SmoothModelGrope4D.capsCarrier G_in ∧
      SmoothModelGrope4D.openCapsCarrier G_out = SmoothModelGrope4D.openCapsCarrier G_in := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  have hr₀_pos : 0 < r₀ := by linarith
  -- Step 1: Open diffeomorphism neighborhood `U_C ⊇ range handleToEuc4` of `C.disc.extMap`.
  obtain ⟨U_bij, hUbij_o, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hKh_cpt : IsCompact (Set.range handleToEuc4) := isCompact_range isEmbedding_handleToEuc4.continuous
  have hKh_sub : Set.range handleToEuc4 ⊆ U_bij := fun _ ⟨p, hp⟩ => hp ▸ hUbij_sub ⟨p, trivial, rfl⟩
  have hKh_inj : Set.InjOn C.disc.extMap (Set.range handleToEuc4) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hEq
    rw [C.disc.extMap_eq, C.disc.extMap_eq] at hEq
    exact congrArg handleToEuc4 (hC_inj hEq)
  obtain ⟨U_C, _, hUC_open, hKh_UC, hUC_Ubij, hUC_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_o hKh_cpt hKh_sub
      C.disc.contMDiff_extMap.contMDiffOn hUbij hKh_inj
  -- Step 2: Seam gluing parameters `ε₀ > 0` with `(1 + ε₀) * r₀ < 1`.
  let ε₀ : ℝ := min (1 / 4) ((1 - r₀) / (2 * r₀))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε₀_le : ε₀ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hcol_lt1 : (1 + ε₀) * r₀ < 1 := by
    have h1 : ε₀ ≤ (1 - r₀) / (2 * r₀) := min_le_right _ _
    have h2 : ε₀ * (2 * r₀) ≤ 1 - r₀ := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  let g := G_in.stage.toThickened.genus
  have hg : 1 ≤ g := G_in.stage.genus_pos
  let AnnImg : Set M := C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}
  have hAnn_eq_ext : AnnImg = C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}) := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
  -- Shrink `V_seam` to `V_use` avoiding far outer annulus `{ (1 + ε₀) * r₀ ≤ ‖u‖ }`, all tori, and all children of `G_in`.
  let K_far : Set M := C.disc.framing '' {p : StandardHandle | (1 + ε₀) * r₀ ≤ ‖(p.1 : Euc2)‖}
  let K_avoid : Set M :=
    K_far ∪
    (⋃ j : Fin g, G_in.stage.torusMap j '' modelPuncturedTorus4D) ∪
    (⋃ j : Fin g, SmoothModelGrope4D.bodyCarrier (G_in.childA j)) ∪
    (⋃ j : Fin g, SmoothModelGrope4D.bodyCarrier (G_in.childB j))
  have hKfar_cpt : IsCompact K_far :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
      C.disc.framing.continuous
  have hKavoid_cl : IsClosed K_avoid :=
    (((hKfar_cpt.isClosed.union
      (isClosed_iUnion_of_finite fun j =>
        (step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((G_in.stage.contMDiffOn_torusMap j).continuousOn.mono (G_in.stage.torus_subset_dom j))).isClosed)).union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G_in.childA j)).isClosed)).union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G_in.childB j)).isClosed))
  let V_use : Set M := V_seam \ K_avoid
  have hVuse_open : IsOpen V_use := hVseam_open.sdiff hKavoid_cl
  have hVuse_bdy : Set.range b_in.map ⊆ V_use := by
    rintro y ⟨p, rfl⟩
    refine ⟨hVseam_bdy ⟨p, rfl⟩, ?_⟩
    rintro (((hfar | htor) | hchA) | hchB)
    · rcases hfar with ⟨q, hq, hEq⟩
      rw [hb_in p] at hEq
      let p_r0 : StandardHandle := (⟨r₀ • p.1.1.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]; exact hr₀_lt.le⟩, p.1.2)
      have harg : affDisc4D 0 r₀ (handleToEuc4 p.1) = handleToEuc4 p_r0 := by
        simp [affDisc4D, handleToEuc4, p_r0]
      rw [harg, C.disc.extMap_eq p_r0] at hEq
      have hqp := hC_inj hEq
      have hn : ‖(q.1 : Euc2)‖ = r₀ := by
        rw [hqp]; change ‖r₀ • p.1.1.1‖ = r₀
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have hge : (1 + ε₀) * r₀ ≤ ‖(q.1 : Euc2)‖ := hq
      nlinarith
    · rcases mem_iUnion.mp htor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j) hj ⟨p, rfl⟩
    · rcases mem_iUnion.mp hchA with ⟨j, hj⟩
      have hm : b_in.map p ∈ SmoothModelGrope4D.bodyCarrier (G_in.childA j) ∩ G_in.stage.toThickened.thickening :=
        ⟨hj, G_in.stage.toThickened.bdry_subset ⟨p, rfl⟩⟩
      rw [G_in.childA_inter_stage j] at hm
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j) (G_in.stage.basisA_subset_bdry j hm).1 ⟨p, rfl⟩
    · rcases mem_iUnion.mp hchB with ⟨j, hj⟩
      have hm : b_in.map p ∈ SmoothModelGrope4D.bodyCarrier (G_in.childB j) ∩ G_in.stage.toThickened.thickening :=
        ⟨hj, G_in.stage.toThickened.bdry_subset ⟨p, rfl⟩⟩
      rw [G_in.childB_inter_stage j] at hm
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j) (G_in.stage.basisB_subset_bdry j hm).1 ⟨p, rfl⟩
  -- Step 3: Glue `G_in.stage.baseMap` (inner) to `F_out := C.disc.extMap ∘ affDisc4D 0 r₀` (outer) on `‖u‖ = 1`.
  let F_out : Euc4 → M := C.disc.extMap ∘ affDisc4D 0 r₀
  let U_out : Set Euc4 := affDisc4D 0 r₀ ⁻¹' U_C
  have hUout_open : IsOpen U_out := hUC_open.preimage (contDiff_affDisc4D 0 r₀).continuous
  let K_out_std : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hAff_Kout_sub : affDisc4D 0 r₀ '' K_out_std ⊆ handleToEuc4 '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨w, ⟨hw1, hw2, hwv⟩, rfl⟩
    have hn : ‖r₀ • (euc4ToEuc2Prod w).1‖ = r₀ * ‖(euc4ToEuc2Prod w).1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
    let q : StandardHandle :=
      (⟨r₀ • (euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by rw [hn]; nlinarith)⟩,
       ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
    exact ⟨q, by change r₀ ≤ ‖r₀ • (euc4ToEuc2Prod w).1‖; rw [hn]; nlinarith, by simp [affDisc4D, handleToEuc4, q]⟩
  have hKout_Uout : K_out_std ⊆ U_out := fun w hw => by
    rcases hAff_Kout_sub ⟨w, hw, rfl⟩ with ⟨q, -, hq⟩
    exact hKh_UC ⟨q, hq⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    C.disc.contMDiff_extMap.contMDiffOn.comp (contDiff_affDisc4D 0 r₀).contMDiff.contMDiffOn (fun _ hw => hw)
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have h1 := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (affDisc4D 0 r₀ z)
      C.disc.contMDiff_extMap.contMDiffAt
    have hcomp : fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z =
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (affDisc4D 0 r₀ z)) ∘ C.disc.extMap) (affDisc4D 0 r₀ z)).comp
          (fderiv ℝ (affDisc4D 0 r₀) z) := by
      change fderiv ℝ ((chartAt Euc4 (C.disc.extMap (affDisc4D 0 r₀ z)) ∘ C.disc.extMap) ∘ affDisc4D 0 r₀) z = _
      exact fderiv_comp z ((contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp))
        ((contDiff_affDisc4D 0 r₀).differentiable (by simp) z)
    rw [hcomp]
    exact (hUbij _ (hUC_Ubij hz)).comp (affDisc4D_bijective_fderiv 0 hr₀_pos.ne' z)
  have hFout_inj : Set.InjOn F_out K_out_std := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hUC_inj (hKout_Uout hz₁) (hKout_Uout hz₂) hEq
    have h2 := congrArg (affDisc4DInv 0 r₀) h1
    rwa [affDisc4D_leftInv 0 hr₀_pos.ne', affDisc4D_leftInv 0 hr₀_pos.ne'] at h2
  let K_in : Set Euc4 := handleToEuc4 '' puncturedDiscBase g hg
  have hKin_cpt : IsCompact K_in := (isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      G_in.stage.baseMap z = F_out z := fun z h1 h2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hz, G_in.stage.agrees_b p, hb_in p]; rfl
  have hDisj_in_out : Disjoint (G_in.stage.baseMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' K_out_std) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨p, hp, rfl⟩, hlt⟩, rfl⟩ ⟨w, hw, hEq⟩
    have hInAnn : G_in.stage.baseMap (handleToEuc4 p) ∈ AnnImg := by
      rw [← hEq, hAnn_eq_ext]
      exact ⟨affDisc4D 0 r₀ w, hAff_Kout_sub ⟨w, hw, rfl⟩, rfl⟩
    have hInBody : G_in.stage.baseMap (handleToEuc4 p) ∈ SmoothModelGrope4D.bodyCarrier G_in :=
      Or.inl (Or.inl (by rw [G_in.stage.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩))
    have hBdy : G_in.stage.baseMap (handleToEuc4 p) ∈ Set.range b_in.map := hGin_inter_ann ▸ ⟨hInBody, hInAnn⟩
    rcases hBdy with ⟨q, hq⟩
    rw [← G_in.stage.agrees_b q] at hq
    have hq_pb : q.1 ∈ puncturedDiscBase g hg := fun l => by
      by_contra hltl; push Not at hltl
      have := punctureBall_norm_lt_quarter hg l hltl.le
      rw [mem_sphere_zero_iff_norm.mp q.2] at this; linarith
    have hpq := isEmbedding_handleToEuc4.injective (G_in.stage.injOn_base ⟨q.1, hq_pb, rfl⟩ ⟨p, hp, rfl⟩ hq)
    have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpq] at h1
    have hlt' : ‖(p.1 : Euc2)‖ < 1 := by simpa [handleToEuc4] using hlt
    linarith
  have hSeam_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_use := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    change C.disc.extMap (affDisc4D 0 r₀ z) ∈ V_use
    rw [show z = handleToEuc4 p.1 from (euc2ProdToEuc4_euc4ToEuc2Prod z).symm, ← hb_in p]
    exact hVuse_bdy ⟨p, rfl⟩
  obtain ⟨δ, W_g, F_g, hδ0, hδ8, hWg_o, -, hWg_sub, hFg_cd, hFg_bij, hFg_in, hFg_out, hFg_V, hFg_out_img, hFg_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := ε₀) (ρ := 1)
      le_rfl hε₀_pos hε₀_le zero_lt_one le_rfl hUout_open G_in.stage.isOpen_baseOpenDom hVuse_open
      hKin_cpt G_in.stage.base_subset_dom
      (fun _ ⟨p, _, hp⟩ => by rw [← hp, euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
      (fun _ ⟨p, _, hp⟩ => by rw [← hp, euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
      (fun z ⟨hlo, hhi, hv⟩ => ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hhi⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩),
        fun l => by by_contra hltl; push Not at hltl; have := punctureBall_norm_lt_quarter hg l hltl.le; linarith,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩)
      hKout_Uout hFout_cd hFout_bij hFout_inj
      G_in.stage.contMDiffOn_baseMap G_in.stage.bij_fderiv_baseMap G_in.stage.injOn_base
      hAgree hDisj_in_out hSeam_V
  -- Step 4: Patch `F_g ∘ affDisc4DInv 0 r₀` (`‖u‖ < (1 + ε₀) * r₀`) and `C.disc.extMap` (`‖u‖ ≥ (1 + ε₀) * r₀`).
  let F_tot : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < (1 + ε₀) * r₀ then F_g (affDisc4DInv 0 r₀ z) else C.disc.extMap z
  let U_in_tot : Set Euc4 := (affDisc4DInv 0 r₀ ⁻¹' W_g) ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < (1 + ε₀) * r₀}
  let U_out_tot : Set Euc4 := U_C ∩ {z : Euc4 | (1 + ε₀ / 2) * r₀ < ‖(euc4ToEuc2Prod z).1‖} ∩
    ((affDisc4DInv 0 r₀ ⁻¹' W_g) ∪ {z : Euc4 | (1 + ε₀) * r₀ < ‖(euc4ToEuc2Prod z).1‖})
  let U_tot : Set Euc4 := U_in_tot ∪ U_out_tot
  have hUin_o : IsOpen U_in_tot :=
    (hWg_o.preimage (contDiff_affDisc4DInv 0 r₀).continuous).inter
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
  have hUout_tot_o : IsOpen U_out_tot :=
    (hUC_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)).inter
      ((hWg_o.preimage (contDiff_affDisc4DInv 0 r₀).continuous).union
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm))
  have hUtot_o : IsOpen U_tot := hUin_o.union hUout_tot_o
  have hFtot_out_eq : ∀ z ∈ U_out_tot, F_tot z = C.disc.extMap z := fun z hz => by
    dsimp only [F_tot]; split_ifs with hlt
    · have hzW : affDisc4DInv 0 r₀ z ∈ W_g :=
        hz.2.resolve_right (fun h => by linarith [show (1 + ε₀) * r₀ < ‖(euc4ToEuc2Prod z).1‖ from h])
      have hge : 1 + ε₀ / 2 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv 0 r₀ z)).1‖ := by
        simp only [affDisc4DInv, sub_zero, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]
        exact (show (1 + ε₀ / 2) * r₀ < ‖(euc4ToEuc2Prod z).1‖ from hz.1.2).le
      rw [hFg_out _ hzW hge]; change C.disc.extMap (affDisc4D 0 r₀ (affDisc4DInv 0 r₀ z)) = _
      rw [affDisc4D_rightInv 0 hr₀_pos.ne']
    · rfl
  have hFtot_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_tot U_tot := by
    intro z hz
    rcases hz with hzi | hzo
    · have hmd := ((hFg_cd.contMDiffAt (hWg_o.mem_nhds hzi.1)).comp z
        (contDiff_affDisc4DInv 0 r₀).contMDiff.contMDiffAt)
      exact (hmd.congr_of_eventuallyEq (Filter.eventually_of_mem (hUin_o.mem_nhds hzi) fun w hw => by
        dsimp only [F_tot]; split_ifs; rfl; exact absurd hw.2 ‹_›)).contMDiffWithinAt
    · exact (C.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUout_tot_o.mem_nhds hzo) hFtot_out_eq)).contMDiffWithinAt
  have hFtot_bij : ∀ z ∈ U_tot, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_tot z) ∘ F_tot) z) := by
    intro z hz
    rcases hz with hzi | hzo
    · have hzi_eq : F_tot z = F_g (affDisc4DInv 0 r₀ z) := by
        dsimp only [F_tot]; split_ifs; rfl; exact absurd hzi.2 ‹_›
      have hev : (chartAt Euc4 (F_tot z) ∘ F_tot) =ᶠ[𝓝 z]
          ((chartAt Euc4 (F_g (affDisc4DInv 0 r₀ z)) ∘ F_g) ∘ affDisc4DInv 0 r₀) := by
        filter_upwards [hUin_o.mem_nhds hzi] with w hw
        have hw_eq : F_tot w = F_g (affDisc4DInv 0 r₀ w) := by
          dsimp only [F_tot]; split_ifs; rfl; exact absurd hw.2 ‹_›
        simp only [Function.comp_def, hzi_eq, hw_eq]
      have hcd1 := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFg_cd.contMDiffAt (hWg_o.mem_nhds hzi.1))
      rw [hev.fderiv_eq, fderiv_comp z (hcd1.differentiableAt (by simp))
        ((contDiff_affDisc4DInv 0 r₀).differentiable (by simp) z)]
      exact (hFg_bij _ hzi.1).comp (affDisc4DInv_bijective_fderiv 0 hr₀_pos.ne' z)
    · have hev : (chartAt Euc4 (F_tot z) ∘ F_tot) =ᶠ[𝓝 z] (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) := by
        filter_upwards [hUout_tot_o.mem_nhds hzo] with w hw
        simp only [Function.comp_def, hFtot_out_eq w hw, hFtot_out_eq z hzo]
      rw [hev.fderiv_eq]; exact hUbij z (hUC_Ubij hzo.1.1)
  -- Step 5: Assemble `S_out` via `SmoothModelSurfaceStage4D.ofMultiPuncturedBase` at punctures `r₀ • punctureCenter g j`!
  let uP : Fin g → Euc2 := fun j => r₀ • punctureCenter g j
  let δP : Fin g → ℝ := fun _ => r₀ * punctureRadius g
  have hδP0 : ∀ j, 0 < δP j := fun _ => mul_pos hr₀_pos (punctureRadius_pos hg)
  have huP_half : ∀ j, ‖uP j‖ + δP j ≤ 1 / 2 := fun j => by
    dsimp only [uP, δP]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
    have h4 := punctureCenter_norm_add_radius_lt_quarter hg j
    nlinarith
  have huP_in : ∀ j, ‖uP j‖ + δP j < 1 := fun j => lt_of_le_of_lt (huP_half j) (by norm_num)
  have huP_disj : Pairwise fun j₁ j₂ => δP j₁ + δP j₂ < ‖uP j₁ - uP j₂‖ := fun j₁ j₂ hne => by
    dsimp only [uP, δP]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
    have hsep := punctureCenter_sep hg hne
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < punctureRadius g := punctureRadius_pos hg
    nlinarith
  let P_tot : Set StandardHandle := {p : StandardHandle | ∀ j : Fin g, δP j ≤ ‖(p.1 : Euc2) - uP j‖}
  have hPtot_in : ∀ p ∈ P_tot, ‖(p.1 : Euc2)‖ ≤ r₀ → affDisc4DInv 0 r₀ (handleToEuc4 p) ∈ K_in := by
    intro p hp hle
    let q : StandardHandle :=
      (⟨r₀⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_one hr₀_pos]; exact hle)⟩,
       p.2)
    refine ⟨q, fun j => ?_, by simp [affDisc4DInv, handleToEuc4, q]⟩
    have hpj := hp j
    change punctureRadius g ≤ ‖r₀⁻¹ • p.1.1 - punctureCenter g j‖
    have hEq : r₀⁻¹ • p.1.1 - punctureCenter g j = r₀⁻¹ • (p.1.1 - uP j) := by
      dsimp only [uP]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]
    dsimp only [δP] at hpj; linarith
  have hKout_of_band : ∀ p : StandardHandle, r₀ ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ ≤ (1 + ε₀) * r₀ →
      affDisc4DInv 0 r₀ (handleToEuc4 p) ∈ K_out_std := fun p hlo hhi => by
    refine ⟨?_, ?_, by simpa [affDisc4DInv, handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
    · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, one_le_div hr₀_pos]; exact hlo
    · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_iff₀ hr₀_pos]; exact hhi
  have hFtot_dom : handleToEuc4 '' P_tot ⊆ U_tot := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hlt : ‖(p.1 : Euc2)‖ < (1 + ε₀) * r₀
    · left; refine ⟨?_, by simpa [handleToEuc4] using hlt⟩
      by_cases hle : ‖(p.1 : Euc2)‖ ≤ r₀
      · exact hWg_sub (Or.inl (hPtot_in p hp hle))
      · exact hWg_sub (Or.inr (hKout_of_band p (not_le.mp hle).le hlt.le))
    · push Not at hlt; right
      refine ⟨⟨hKh_UC ⟨p, rfl⟩, by simpa [handleToEuc4] using show (1 + ε₀ / 2) * r₀ < ‖(p.1 : Euc2)‖ by nlinarith⟩, ?_⟩
      by_cases hgt : (1 + ε₀) * r₀ < ‖(p.1 : Euc2)‖
      · exact Or.inr (by simpa [handleToEuc4] using hgt)
      · left; exact hWg_sub (Or.inr (hKout_of_band p (by nlinarith) (not_lt.mp hgt)))
  have hFtot_class : ∀ p ∈ P_tot,
      (‖(p.1 : Euc2)‖ ≤ (1 - δ) * r₀ ∧
        F_tot (handleToEuc4 p) = G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p)) ∧
        F_tot (handleToEuc4 p) ∈ G_in.stage.baseMap '' K_in) ∨
      ((1 - δ) * r₀ < ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r₀ ∧ F_tot (handleToEuc4 p) ∈ V_use) ∨
      (r₀ < ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < (1 + ε₀) * r₀ ∧ F_tot (handleToEuc4 p) ∈ F_out '' K_out_std) ∨
      ((1 + ε₀) * r₀ ≤ ‖(p.1 : Euc2)‖ ∧ F_tot (handleToEuc4 p) = C.disc.extMap (handleToEuc4 p)) := by
    intro p hp
    by_cases hlt : ‖(p.1 : Euc2)‖ < (1 + ε₀) * r₀
    · have hF_eq : F_tot (handleToEuc4 p) = F_g (affDisc4DInv 0 r₀ (handleToEuc4 p)) := by
        dsimp only [F_tot]; split_ifs with hc; rfl
        exact absurd (by simpa [handleToEuc4] using hlt) hc
      by_cases h1 : ‖(p.1 : Euc2)‖ ≤ (1 - δ) * r₀
      · left; refine ⟨h1, ?_, ?_⟩
        · rw [hF_eq, hFg_in _ (hWg_sub (Or.inl (hPtot_in p hp (by nlinarith))))]
          simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_iff₀ hr₀_pos]; exact h1
        · rw [hF_eq, hFg_in _ (hWg_sub (Or.inl (hPtot_in p hp (by nlinarith))))]
          · exact ⟨_, hPtot_in p hp (by nlinarith), rfl⟩
          · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_iff₀ hr₀_pos]; exact h1
      · push Not at h1
        by_cases h2 : ‖(p.1 : Euc2)‖ ≤ r₀
        · right; left; refine ⟨h1, h2, ?_⟩
          rw [hF_eq]
          exact hFg_V _
            (by simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]; exact h1.le)
            (by simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_one hr₀_pos]; exact h2)
            (by simpa [affDisc4DInv, handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        · push Not at h2
          right; right; left; refine ⟨h2, hlt, ?_⟩
          rw [hF_eq]
          exact hFg_out_img _
            (by simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, one_le_div hr₀_pos]; exact h2.le)
            (by simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_iff₀ hr₀_pos]; exact hlt.le)
            (by simpa [affDisc4DInv, handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    · push Not at hlt; right; right; right
      exact ⟨hlt, by
        dsimp only [F_tot]; split_ifs with hc
        · exact absurd (by simpa [handleToEuc4] using hc) (not_lt.mpr hlt)
        · rfl⟩
  have hFtot_inj : Set.InjOn F_tot (handleToEuc4 '' P_tot) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    by_cases h1 : ‖(p₁.1 : Euc2)‖ < (1 + ε₀) * r₀
    · by_cases h2 : ‖(p₂.1 : Euc2)‖ < (1 + ε₀) * r₀
      · have hEqg : F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) = F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) := by
          simpa [F_tot, handleToEuc4, h1, h2] using hEq
        have hm : ∀ p, p ∈ P_tot → ‖(p.1 : Euc2)‖ < (1 + ε₀) * r₀ →
            affDisc4DInv 0 r₀ (handleToEuc4 p) ∈ K_in ∪ K_out_std := fun p hp hlt => by
          by_cases hle : ‖(p.1 : Euc2)‖ ≤ r₀
          · exact Or.inl (hPtot_in p hp hle)
          · exact Or.inr (hKout_of_band p (not_le.mp hle).le hlt.le)
        have hI := hFg_inj (hm p₁ hp₁ h1) (hm p₂ hp₂ h2) hEqg
        have hA := congrArg (affDisc4D 0 r₀) hI
        rwa [affDisc4D_rightInv 0 hr₀_pos.ne', affDisc4D_rightInv 0 hr₀_pos.ne'] at hA
      · push Not at h2
        exfalso
        have hp2_far : C.disc.extMap (handleToEuc4 p₂) ∈ K_far := ⟨p₂, h2, (C.disc.extMap_eq p₂).symm⟩
        have hp2_eq : F_tot (handleToEuc4 p₂) = C.disc.extMap (handleToEuc4 p₂) := by
          dsimp only [F_tot]; split_ifs with hc
          · exact absurd (by simpa [handleToEuc4] using hc) (not_lt.mpr h2)
          · rfl
        rcases hFtot_class p₁ hp₁ with ⟨h1l, h1eq, h1G⟩ | ⟨_, _, h1V⟩ | ⟨_, _, h1O⟩ | ⟨hfar, _⟩
        · have hInAnn : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) ∈ AnnImg := by
            rw [← h1eq, hEq, hp2_eq, C.disc.extMap_eq]; exact ⟨p₂, show r₀ ≤ ‖(p₂.1 : Euc2)‖ by nlinarith [hε₀_pos, hr₀_pos], rfl⟩
          have hInBody : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) ∈ SmoothModelGrope4D.bodyCarrier G_in :=
            Or.inl (Or.inl (by rw [G_in.stage.thickening_eq]; exact Or.inl (h1eq ▸ h1G)))
          have hBdy : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) ∈ Set.range b_in.map :=
            hGin_inter_ann ▸ ⟨hInBody, hInAnn⟩
          rcases hBdy with ⟨q, hq⟩
          rw [← G_in.stage.agrees_b q] at hq
          have hq_pb : q.1 ∈ puncturedDiscBase g hg := fun l => by
            by_contra hltl; push Not at hltl
            have := punctureBall_norm_lt_quarter hg l hltl.le
            rw [mem_sphere_zero_iff_norm.mp q.2] at this; linarith
          have hEqE := G_in.stage.injOn_base (hPtot_in p₁ hp₁ (by nlinarith)) ⟨q.1, hq_pb, rfl⟩ hq.symm
          have h1n : ‖(euc4ToEuc2Prod (affDisc4DInv 0 r₀ (handleToEuc4 p₁))).1‖ = 1 := by
            rw [hEqE]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
          simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_eq_one_iff_eq hr₀_pos.ne'] at h1n
          nlinarith
        · exact h1V.2 (Or.inl (Or.inl (Or.inl (hEq ▸ hp2_eq ▸ hp2_far))))
        · rcases h1O with ⟨w, hw, hwEq⟩
          have h1C : affDisc4D 0 r₀ w ∈ Set.range handleToEuc4 := by
            rcases hAff_Kout_sub ⟨w, hw, rfl⟩ with ⟨q, -, hq⟩; exact ⟨q, hq⟩
          have hEqC := hUC_inj (hKh_UC h1C) (hKh_UC ⟨p₂, rfl⟩) (hwEq.trans (hEq.trans hp2_eq))
          have hnw : ‖(p₂.1 : Euc2)‖ = r₀ * ‖(euc4ToEuc2Prod w).1‖ := by
            have := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hEqC.symm
            simpa [affDisc4D, handleToEuc4, norm_smul, abs_of_pos hr₀_pos] using this
          have hle2 : ‖(p₂.1 : Euc2)‖ ≤ (1 + ε₀) * r₀ := by rw [hnw]; nlinarith [hw.2.1]
          have hEq_b : ‖(p₂.1 : Euc2)‖ = (1 + ε₀) * r₀ := le_antisymm hle2 h2
          have hmem2 := hKout_of_band p₂ (by nlinarith) hle2
          have h2g : F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) = C.disc.extMap (handleToEuc4 p₂) := by
            rw [hFg_out _ (hWg_sub (Or.inr hmem2))]
            · change C.disc.extMap (affDisc4D 0 r₀ (affDisc4DInv 0 r₀ (handleToEuc4 p₂))) = _
              rw [affDisc4D_rightInv 0 hr₀_pos.ne']
            · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]; nlinarith
          have hmem1 : affDisc4DInv 0 r₀ (handleToEuc4 p₁) ∈ K_in ∪ K_out_std := by
            by_cases hle1 : ‖(p₁.1 : Euc2)‖ ≤ r₀
            · exact Or.inl (hPtot_in p₁ hp₁ hle1)
            · exact Or.inr (hKout_of_band p₁ (not_le.mp hle1).le h1.le)
          have hEqI := hFg_inj hmem1 (Or.inr hmem2) (by
            have : F_tot (handleToEuc4 p₁) = F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) := by
              dsimp only [F_tot]; split_ifs with hc; rfl
              exact absurd (by simpa [handleToEuc4] using h1) hc
            rw [← this, hEq, hp2_eq, h2g])
          have hA := congrArg (affDisc4D 0 r₀) hEqI
          rw [affDisc4D_rightInv 0 hr₀_pos.ne', affDisc4D_rightInv 0 hr₀_pos.ne'] at hA
          have hpEq := isEmbedding_handleToEuc4.injective hA
          subst hpEq; linarith
        · linarith
    · push Not at h1
      by_cases h2 : ‖(p₂.1 : Euc2)‖ < (1 + ε₀) * r₀
      · exfalso
        have hp1_far : C.disc.extMap (handleToEuc4 p₁) ∈ K_far := ⟨p₁, h1, (C.disc.extMap_eq p₁).symm⟩
        have hp1_eq : F_tot (handleToEuc4 p₁) = C.disc.extMap (handleToEuc4 p₁) := by
          dsimp only [F_tot]; split_ifs with hc
          · exact absurd (by simpa [handleToEuc4] using hc) (not_lt.mpr h1)
          · rfl
        rcases hFtot_class p₂ hp₂ with ⟨h2l, h2eq, h2G⟩ | ⟨_, _, h2V⟩ | ⟨_, _, h2O⟩ | ⟨hfar, _⟩
        · have hInAnn : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) ∈ AnnImg := by
            rw [← h2eq, ← hEq, hp1_eq, C.disc.extMap_eq]; exact ⟨p₁, show r₀ ≤ ‖(p₁.1 : Euc2)‖ by nlinarith [hε₀_pos, hr₀_pos], rfl⟩
          have hInBody : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) ∈ SmoothModelGrope4D.bodyCarrier G_in :=
            Or.inl (Or.inl (by rw [G_in.stage.thickening_eq]; exact Or.inl (h2eq ▸ h2G)))
          have hBdy : G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) ∈ Set.range b_in.map :=
            hGin_inter_ann ▸ ⟨hInBody, hInAnn⟩
          rcases hBdy with ⟨q, hq⟩
          rw [← G_in.stage.agrees_b q] at hq
          have hq_pb : q.1 ∈ puncturedDiscBase g hg := fun l => by
            by_contra hltl; push Not at hltl
            have := punctureBall_norm_lt_quarter hg l hltl.le
            rw [mem_sphere_zero_iff_norm.mp q.2] at this; linarith
          have hEqE := G_in.stage.injOn_base (hPtot_in p₂ hp₂ (by nlinarith)) ⟨q.1, hq_pb, rfl⟩ hq.symm
          have h2n : ‖(euc4ToEuc2Prod (affDisc4DInv 0 r₀ (handleToEuc4 p₂))).1‖ = 1 := by
            rw [hEqE]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
          simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_eq_one_iff_eq hr₀_pos.ne'] at h2n
          nlinarith
        · exact h2V.2 (Or.inl (Or.inl (Or.inl (hEq.symm ▸ hp1_eq ▸ hp1_far))))
        · rcases h2O with ⟨w, hw, hwEq⟩
          have h2C : affDisc4D 0 r₀ w ∈ Set.range handleToEuc4 := by
            rcases hAff_Kout_sub ⟨w, hw, rfl⟩ with ⟨q, -, hq⟩; exact ⟨q, hq⟩
          have hEqC := hUC_inj (hKh_UC h2C) (hKh_UC ⟨p₁, rfl⟩) (hwEq.trans (hEq.symm.trans hp1_eq))
          have hnw : ‖(p₁.1 : Euc2)‖ = r₀ * ‖(euc4ToEuc2Prod w).1‖ := by
            have := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hEqC.symm
            simpa [affDisc4D, handleToEuc4, norm_smul, abs_of_pos hr₀_pos] using this
          have hle1 : ‖(p₁.1 : Euc2)‖ ≤ (1 + ε₀) * r₀ := by rw [hnw]; nlinarith [hw.2.1]
          have hmem1 := hKout_of_band p₁ (by nlinarith) hle1
          have h1g : F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₁)) = C.disc.extMap (handleToEuc4 p₁) := by
            rw [hFg_out _ (hWg_sub (Or.inr hmem1))]
            · change C.disc.extMap (affDisc4D 0 r₀ (affDisc4DInv 0 r₀ (handleToEuc4 p₁))) = _
              rw [affDisc4D_rightInv 0 hr₀_pos.ne']
            · simp only [affDisc4DInv, sub_zero, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, le_div_iff₀ hr₀_pos]; nlinarith
          have hmem2 : affDisc4DInv 0 r₀ (handleToEuc4 p₂) ∈ K_in ∪ K_out_std := by
            by_cases hle2 : ‖(p₂.1 : Euc2)‖ ≤ r₀
            · exact Or.inl (hPtot_in p₂ hp₂ hle2)
            · exact Or.inr (hKout_of_band p₂ (not_le.mp hle2).le h2.le)
          have hEqI := hFg_inj hmem2 (Or.inr hmem1) (by
            have : F_tot (handleToEuc4 p₂) = F_g (affDisc4DInv 0 r₀ (handleToEuc4 p₂)) := by
              dsimp only [F_tot]; split_ifs with hc; rfl
              exact absurd (by simpa [handleToEuc4] using h2) hc
            rw [← this, hEq.symm, hp1_eq, h1g])
          have hA := congrArg (affDisc4D 0 r₀) hEqI
          rw [affDisc4D_rightInv 0 hr₀_pos.ne', affDisc4D_rightInv 0 hr₀_pos.ne'] at hA
          have hpEq := isEmbedding_handleToEuc4.injective hA
          subst hpEq; linarith
        · linarith
      · push Not at h2
        have hEqC : C.disc.extMap (handleToEuc4 p₁) = C.disc.extMap (handleToEuc4 p₂) := by
          simpa [F_tot, handleToEuc4, not_lt.mpr h1, not_lt.mpr h2] using hEq
        exact hKh_inj ⟨p₁, rfl⟩ ⟨p₂, rfl⟩ hEqC
  have hFtot_K : Disjoint (F_tot '' (handleToEuc4 '' P_tot)) K := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hyK
    rcases hFtot_class p hp with ⟨_, _, hG⟩ | ⟨_, _, hV⟩ | ⟨_, _, hO⟩ | ⟨_, hC⟩
    · exact Set.disjoint_left.mp G_in.stage.toThickened.disjoint_K (by rw [G_in.stage.thickening_eq]; exact Or.inl hG) hyK
    · exact Set.disjoint_left.mp hVseam_K hV.1 hyK
    · rcases hO with ⟨w, hw, hwEq⟩
      rcases hAff_Kout_sub ⟨w, hw, rfl⟩ with ⟨q, -, hq⟩
      exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, by rw [← C.disc.extMap_eq q, hq]; exact hwEq⟩ hyK
    · rw [hC, C.disc.extMap_eq] at hyK; exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ hyK
  have hFtot_b : ∀ p : attachingRegion, F_tot (handleToEuc4 p.1) = b.map p := fun p => by
    have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hge : ¬ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ < (1 + ε₀) * r₀ := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h1]; linarith
    dsimp only [F_tot]; simp only [hge, ↓reduceIte, C.disc.extMap_eq, C.disc.agrees_boundary]
  have hFtot_near_punc : ∀ (j : Fin g) (p : StandardHandle), ‖(p.1 : Euc2) - uP j‖ = δP j →
      F_tot (handleToEuc4 p) = G_in.stage.baseMap (affDisc4DInv 0 r₀ (handleToEuc4 p)) := fun j p hp => by
    have hnorm : ‖(p.1 : Euc2)‖ < (1 / 4 : ℝ) * r₀ := by
      have htri := norm_add_le ((p.1 : Euc2) - uP j) (uP j)
      rw [sub_add_cancel, hp] at htri
      have h4 := punctureCenter_norm_add_radius_lt_quarter hg j
      have hu : ‖uP j‖ = r₀ * ‖punctureCenter g j‖ := by dsimp [uP]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      dsimp only [δP] at htri; rw [hu] at htri; nlinarith
    have hp_tot : p ∈ P_tot := fun j' => by
      by_cases hjj : j' = j
      · subst hjj; exact hp.ge
      · have hsep := huP_disj hjj
        have htri := norm_sub_le ((p.1 : Euc2) - uP j') ((p.1 : Euc2) - uP j)
        have hsub : (p.1 : Euc2) - uP j' - ((p.1 : Euc2) - uP j) = uP j - uP j' := by abel
        rw [hsub, norm_sub_rev, hp] at htri; linarith
    rcases hFtot_class p hp_tot with ⟨_, hEq, _⟩ | ⟨hgt, _, _⟩ | ⟨hgt, _, _⟩ | ⟨hge, _⟩
    · exact hEq
    · nlinarith
    · nlinarith
    · nlinarith
  have hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F_tot (handleToEuc4 (⟨uP j + δP j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        calc ‖uP j + δP j • (p.1.1 : Euc2)‖ ≤ ‖uP j‖ + ‖δP j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖uP j‖ + δP j := by congr 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 j), hp1, mul_one]
          _ ≤ 1 := (huP_in j).le⟩, p.1.2)) =
      G_in.stage.torusMap j (torusThickMap
        (G_in.stage.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (G_in.stage.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := fun j p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    let p0 : StandardHandle := (⟨uP j + δP j • (p.1.1 : Euc2), by
      rw [mem_closedBall_zero_iff]
      calc ‖uP j + δP j • (p.1.1 : Euc2)‖ ≤ ‖uP j‖ + ‖δP j • (p.1.1 : Euc2)‖ := norm_add_le _ _
        _ = ‖uP j‖ + δP j := by congr 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 j), hp1, mul_one]
        _ ≤ 1 := (huP_in j).le⟩, p.1.2)
    have hps : ‖(p0.1 : Euc2) - uP j‖ = δP j := by
      change ‖(uP j + δP j • (p.1.1 : Euc2)) - uP j‖ = δP j
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 j),
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    rw [hFtot_near_punc j p0 hps]
    have harg : affDisc4DInv 0 r₀ (handleToEuc4 p0) = handleToEuc4 (punctureSeamMap g hg j p) := by
      simp only [affDisc4DInv, sub_zero, p0, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, punctureSeamMap, uP, δP]
      congr 1; apply Prod.ext
      · rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]
        rw [← mul_assoc, inv_mul_cancel₀ hr₀_pos.ne', one_mul]
      · rfl
    rw [harg]; exact G_in.stage.seam_glue j p
  have hbase_inter_torus : ∀ j : Fin g,
      (F_tot '' (handleToEuc4 '' P_tot)) ∩ (G_in.stage.torusMap j '' modelPuncturedTorus4D) =
      F_tot '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - uP j‖ = δP j}) := fun j => by
    apply Subset.antisymm
    · rintro y ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hyT⟩
      have hT_in_Gin : G_in.stage.torusMap j '' modelPuncturedTorus4D ⊆ SmoothModelGrope4D.bodyCarrier G_in :=
        fun _ hy => Or.inl (Or.inl (by rw [G_in.stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
      have hT_disj_Ann : Disjoint (G_in.stage.torusMap j '' modelPuncturedTorus4D) AnnImg := by
        rw [Set.disjoint_left]; intro z hzT hzA
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j) hzT (hGin_inter_ann ▸ ⟨hT_in_Gin hzT, hzA⟩)
      rcases hFtot_class p hp with ⟨h1l, h1eq, h1G⟩ | ⟨_, _, h1V⟩ | ⟨_, _, h1O⟩ | ⟨hfar, h1C⟩
      · have hyI : F_tot (handleToEuc4 p) ∈
            (G_in.stage.baseMap '' K_in) ∩ (G_in.stage.torusMap j '' modelPuncturedTorus4D) := ⟨h1G, hyT⟩
        rw [G_in.stage.base_inter_torus j] at hyI
        rcases hyI with ⟨_, ⟨q, hqs, rfl⟩, hqEq⟩
        have hEqE := G_in.stage.injOn_base (hPtot_in p hp (by nlinarith))
          ⟨q, punctureSeam_subset_puncturedDiscBase hg j hqs, rfl⟩ (h1eq.symm.trans hqEq.symm)
        refine ⟨handleToEuc4 p, ⟨p, ?_, rfl⟩, rfl⟩
        have h1 : (q.1 : Euc2) = r₀⁻¹ • (p.1 : Euc2) := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).1) hEqE.symm
          simpa [affDisc4DInv, handleToEuc4] using this
        have hseam : ‖r₀⁻¹ • (p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g := by rw [← h1]; exact hqs
        have hEq2 : r₀⁻¹ • (p.1 : Euc2) - punctureCenter g j = r₀⁻¹ • ((p.1 : Euc2) - uP j) := by
          dsimp only [uP]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]
        rw [hEq2, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_eq_iff hr₀_pos.ne'] at hseam
        change ‖(p.1 : Euc2) - uP j‖ = r₀ * punctureRadius g; linarith
      · exact (h1V.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyT⟩))))).elim
      · rcases h1O with ⟨w, hw, hwEq⟩
        rcases hAff_Kout_sub ⟨w, hw, rfl⟩ with ⟨q, hq, hqEq⟩
        exact (Set.disjoint_left.mp hT_disj_Ann hyT ⟨q, hq, by rw [← C.disc.extMap_eq q, hqEq]; exact hwEq⟩).elim
      · exact (Set.disjoint_left.mp hT_disj_Ann hyT ⟨p, show r₀ ≤ ‖(p.1 : Euc2)‖ by nlinarith [hε₀_pos, hr₀_pos], (C.disc.extMap_eq p).symm.trans h1C.symm⟩).elim
    · rintro _ ⟨_, ⟨p, hps, rfl⟩, rfl⟩
      have hp_tot : p ∈ P_tot := fun j' => by
        by_cases hjj : j' = j
        · subst hjj; exact hps.ge
        · have hsep := huP_disj hjj
          have htri := norm_sub_le ((p.1 : Euc2) - uP j') ((p.1 : Euc2) - uP j)
          have hsub : (p.1 : Euc2) - uP j' - ((p.1 : Euc2) - uP j) = uP j - uP j' := by abel
          rw [hsub, norm_sub_rev, hps] at htri; linarith
      refine ⟨⟨handleToEuc4 p, ⟨p, hp_tot, rfl⟩, rfl⟩, ?_⟩
      let θ : BoundaryS1 := ⟨(δP j)⁻¹ • ((p.1 : Euc2) - uP j),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδP0 j), hps, inv_mul_cancel₀ (hδP0 j).ne'])⟩
      let q_att : attachingRegion := ⟨(⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩, p.2), θ.2⟩
      have hp_eq : (⟨uP j + δP j • (q_att.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        have hq1 : ‖(q_att.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q_att.2
        calc ‖uP j + δP j • (q_att.1.1 : Euc2)‖ ≤ ‖uP j‖ + ‖δP j • (q_att.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖uP j‖ + δP j := by congr 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 j), hq1, mul_one]
          _ ≤ 1 := (huP_in j).le⟩, q_att.1.2) = p := by
        apply Prod.ext
        · apply Subtype.ext; change uP j + δP j • ((δP j)⁻¹ • ((p.1 : Euc2) - uP j)) = p.1.1
          rw [smul_smul, mul_inv_cancel₀ (hδP0 j).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hp_eq, hseam_glue j q_att]
      exact ⟨_, ⟨((G_in.stage.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1, q_att.1.2),
        ⟨(G_in.stage.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩
  have hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - uP j‖ = δP j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F_tot (handleToEuc4 p) ∈ W ∧
        W ⊆ F_tot '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δP l < ‖(q.1 : Euc2) - uP l‖})) ∪
          (G_in.stage.torusMap j '' modelPuncturedTorus4DInt) ∪
          F_tot '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - uP j‖ = δP j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) := by
    intro j p hps hpv
    have hnorm : ‖(p.1 : Euc2)‖ < (1 / 4 : ℝ) * r₀ := by
      have htri := norm_add_le ((p.1 : Euc2) - uP j) (uP j)
      rw [sub_add_cancel, hps] at htri
      have h4 := punctureCenter_norm_add_radius_lt_quarter hg j
      have hu : ‖uP j‖ = r₀ * ‖punctureCenter g j‖ := by dsimp [uP]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      dsimp only [δP] at htri; rw [hu] at htri; nlinarith
    let q0 : StandardHandle :=
      (⟨r₀⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_eq_div, div_le_one hr₀_pos]; linarith)⟩, p.2)
    have hq0_s : q0 ∈ punctureSeam g j := by
      change ‖r₀⁻¹ • p.1.1 - punctureCenter g j‖ = punctureRadius g
      have hEq : r₀⁻¹ • p.1.1 - punctureCenter g j = r₀⁻¹ • (p.1.1 - uP j) := by
        dsimp only [uP]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, hps, inv_mul_eq_div]
      dsimp only [δP]; exact mul_div_cancel_left₀ _ hr₀_pos.ne'
    have hmem_int : F_tot (handleToEuc4 p) ∈ G_in.stage.toThickened.intSet := by
      rw [hFtot_near_punc j p hps, G_in.stage.intSet_eq]
      right; exact mem_iUnion.mpr ⟨j, handleToEuc4 q0, ⟨q0, ⟨hq0_s, hpv⟩, rfl⟩, by simp [affDisc4DInv, handleToEuc4, q0]⟩
    -- Shrink `G_in.stage.intSet` away from `{ (1 - δ) ≤ ‖u‖ }` on `G_in.stage.baseMap` and other tori `j' ≠ j`.
    let Z_bad : Set M :=
      (G_in.stage.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {q : StandardHandle | 1 - δ ≤ ‖(q.1 : Euc2)‖}))) ∪
      (⋃ (j' : Fin g) (_ : j' ≠ j), G_in.stage.torusMap j' '' modelPuncturedTorus4D)
    have hZbad_cl : IsClosed Z_bad :=
      (((isCompact_puncturedDiscBase g hg).inter_right
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)).image
        isEmbedding_handleToEuc4.continuous |>.image_of_continuousOn
          (G_in.stage.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans G_in.stage.base_subset_dom))).isClosed.union
        (isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ =>
          (step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
            ((G_in.stage.contMDiffOn_torusMap j').continuousOn.mono (G_in.stage.torus_subset_dom j'))).isClosed)
    refine ⟨G_in.stage.toThickened.intSet \ Z_bad, G_in.stage.toThickened.isOpen_intSet.sdiff hZbad_cl, ⟨hmem_int, ?_⟩, ?_⟩
    · rintro (⟨_, ⟨r, ⟨hr_pb, hr_ge⟩, rfl⟩, hEq⟩ | hT')
      · rw [hFtot_near_punc j p hps] at hEq
        have harg : affDisc4DInv 0 r₀ (handleToEuc4 p) = handleToEuc4 q0 := by simp [affDisc4DInv, handleToEuc4, q0]
        rw [harg] at hEq
        have hrq := isEmbedding_handleToEuc4.injective
          (G_in.stage.injOn_base ⟨r, hr_pb, rfl⟩ ⟨q0, punctureSeam_subset_puncturedDiscBase hg j hq0_s, rfl⟩ hEq)
        have hlt : ‖(q0.1 : Euc2)‖ < 1 / 4 := punctureBall_norm_lt_quarter hg j hq0_s.le
        have hge' : 1 - δ ≤ ‖(q0.1 : Euc2)‖ := by rw [← hrq]; exact hr_ge
        linarith [hδ8]
      · rcases mem_iUnion₂.mp hT' with ⟨j', hjj', hj'⟩
        rw [hFtot_near_punc j p hps] at hj'
        have harg : affDisc4DInv 0 r₀ (handleToEuc4 p) = handleToEuc4 q0 := by simp [affDisc4DInv, handleToEuc4, q0]
        rw [harg] at hj'
        have hmem_j : G_in.stage.baseMap (handleToEuc4 q0) ∈ G_in.stage.torusMap j '' modelPuncturedTorus4D := by
          have hI : G_in.stage.baseMap (handleToEuc4 q0) ∈
              (G_in.stage.baseMap '' K_in) ∩ (G_in.stage.torusMap j '' modelPuncturedTorus4D) := by
            rw [G_in.stage.base_inter_torus j]; exact ⟨handleToEuc4 q0, ⟨q0, hq0_s, rfl⟩, rfl⟩
          exact hI.2
        exact Set.disjoint_left.mp (G_in.stage.torus_pw_disjoint hjj') hj' hmem_j
    · rintro y ⟨hyInt, hynZ⟩
      rw [G_in.stage.intSet_eq] at hyInt
      rcases hyInt with (⟨_, ⟨q, ⟨⟨hq1, hq2⟩, hqr⟩, rfl⟩, rfl⟩ | hyT) | hyS
      · have hq_lt : ‖(q.1 : Euc2)‖ < 1 - δ := by
          by_contra hge; push Not at hge
          exact hynZ (Or.inl ⟨handleToEuc4 q, ⟨q, ⟨fun l => (hqr l).le, hge⟩, rfl⟩, rfl⟩)
        let p' : StandardHandle :=
          (⟨r₀ • q.1.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]; nlinarith [mem_closedBall_zero_iff.mp q.1.2])⟩, q.2)
        have hp'_tot : p' ∈ P_tot := fun l => by
          change r₀ * punctureRadius g ≤ ‖r₀ • q.1.1 - r₀ • punctureCenter g l‖
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
          nlinarith [(hqr l).le]
        have hp'_eq : F_tot (handleToEuc4 p') = G_in.stage.baseMap (handleToEuc4 q) := by
          rcases hFtot_class p' hp'_tot with ⟨_, hEq, _⟩ | ⟨hgt, _, _⟩ | ⟨hgt, _, _⟩ | ⟨hge, _⟩
          · rw [hEq]; congr 1; simp [affDisc4DInv, handleToEuc4, p', smul_smul, inv_mul_cancel₀ hr₀_pos.ne']
          · have : ‖(p'.1 : Euc2)‖ = r₀ * ‖(q.1 : Euc2)‖ := by dsimp [p']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
            nlinarith
          · have : ‖(p'.1 : Euc2)‖ = r₀ * ‖(q.1 : Euc2)‖ := by dsimp [p']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
            nlinarith
          · have : ‖(p'.1 : Euc2)‖ = r₀ * ‖(q.1 : Euc2)‖ := by dsimp [p']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
            nlinarith
        left; left; refine ⟨handleToEuc4 p', ⟨p', ⟨⟨mem_ball_zero_iff.mpr (by
          change ‖r₀ • q.1.1‖ < 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]; nlinarith [mem_ball_zero_iff.mp hq1]), hq2⟩,
          fun l => by
            change r₀ * punctureRadius g < ‖r₀ • q.1.1 - r₀ • punctureCenter g l‖
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]; nlinarith [hqr l]⟩, rfl⟩, hp'_eq⟩
      · rcases mem_iUnion.mp hyT with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact Or.inl (Or.inr hj')
        · exfalso; apply hynZ; right; refine mem_iUnion₂.mpr ⟨j', hjj, ?_⟩
          rcases hj' with ⟨_, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
          exact ⟨_, ⟨q, ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hq, trivial⟩, rfl⟩, rfl⟩
      · rcases mem_iUnion.mp hyS with ⟨j', _, ⟨q, ⟨hqs, hqv⟩, rfl⟩, rfl⟩
        by_cases hjj : j' = j
        · subst hjj
          let p' : StandardHandle :=
            (⟨r₀ • q.1.1, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]; nlinarith [mem_closedBall_zero_iff.mp q.1.2])⟩, q.2)
          have hp'_s : ‖(p'.1 : Euc2) - uP j'‖ = δP j' := by
            change ‖r₀ • q.1.1 - r₀ • punctureCenter g j'‖ = r₀ * punctureRadius g
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, hqs]
          right; refine ⟨handleToEuc4 p', ⟨p', ⟨hp'_s, hqv⟩, rfl⟩, ?_⟩
          rw [hFtot_near_punc j' p' hp'_s]
          congr 1; simp [affDisc4DInv, handleToEuc4, p', smul_smul, inv_mul_cancel₀ hr₀_pos.ne']
        · exfalso; apply hynZ; right; refine mem_iUnion₂.mpr ⟨j', hjj, ?_⟩
          have hI : G_in.stage.baseMap (handleToEuc4 q) ∈
              (G_in.stage.baseMap '' K_in) ∩ (G_in.stage.torusMap j' '' modelPuncturedTorus4D) := by
            rw [G_in.stage.base_inter_torus j']; exact ⟨handleToEuc4 q, ⟨q, hqs, rfl⟩, rfl⟩
          exact hI.2
  -- Build `S_out` via `SmoothModelSurfaceStage4D.ofMultiPuncturedBase`!
  let hS := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg uP δP hδP0 huP_in huP_disj
    F_tot U_tot hUtot_o hFtot_cd hFtot_bij hFtot_dom hFtot_inj hFtot_K hFtot_b
    G_in.stage.torusMap G_in.stage.torusOpenDom G_in.stage.isOpen_torusOpenDom
    G_in.stage.contMDiffOn_torusMap G_in.stage.bij_fderiv_torusMap G_in.stage.torus_subset_dom
    G_in.stage.injOn_torus G_in.stage.torus_pw_disjoint
    (fun j => G_in.stage.toThickened.disjoint_K.mono_left (by
      rw [G_in.stage.thickening_eq]; exact (subset_iUnion (fun l => G_in.stage.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right))
    G_in.stage.seamParam hseam_glue hbase_inter_torus hseam_open
  let S_out : SmoothModelSurfaceStage4D b := hS.1
  obtain ⟨hG_eq, hS_thick, hS_basisA, hS_basisB⟩ := hS.2
  have hSout_col : ∀ z : Euc4, max (15 / 16) ((1 + ε₀) * r₀) < ‖(euc4ToEuc2Prod z).1‖ →
      S_out.baseMap z = C.disc.extMap z := fun z hz => by
    have h15 : 15 / 16 ≤ ‖(euc4ToEuc2Prod z).1‖ := (le_max_left _ _).trans hz.le
    have hgt : (1 + ε₀) * r₀ < ‖(euc4ToEuc2Prod z).1‖ := lt_of_le_of_lt (le_max_right _ _) hz
    have h1 := ofMultiPuncturedBase_baseMap_eq_on_collar_ST hg uP δP hδP0 huP_in huP_half huP_disj
      F_tot U_tot hUtot_o hFtot_cd hFtot_bij hFtot_dom hFtot_inj hFtot_K hFtot_b
      G_in.stage.torusMap G_in.stage.torusOpenDom G_in.stage.isOpen_torusOpenDom
      G_in.stage.contMDiffOn_torusMap G_in.stage.bij_fderiv_torusMap G_in.stage.torus_subset_dom
      G_in.stage.injOn_torus G_in.stage.torus_pw_disjoint
      (fun j => G_in.stage.toThickened.disjoint_K.mono_left (by
        rw [G_in.stage.thickening_eq]; exact (subset_iUnion (fun l => G_in.stage.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right))
      G_in.stage.seamParam hseam_glue hbase_inter_torus hseam_open h15
    exact h1.trans (by
      dsimp only [F_tot]; split_ifs with hc
      · exact absurd hc (not_lt.mpr hgt.le)
      · rfl)
  -- Transport `G_in.childA` and `G_in.childB` identically onto `S_out`!
  have hEq_bA : ∀ j : Fin S_out.toThickened.genus,
      G_in.stage.toThickened.basisA (j.cast hG_eq) = S_out.toThickened.basisA j := fun j => by
    cases hB1 : G_in.stage.toThickened.basisA (j.cast hG_eq)
    cases hB2 : S_out.toThickened.basisA j
    congr 1; funext p
    have h1 := hS_basisA (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := by ext; simp
    rw [hcast, hB2] at h1
    have h2 := G_in.stage.basisA_eq (j.cast hG_eq) p
    rw [hB1] at h2
    exact h2.trans h1.symm
  have hEq_bB : ∀ j : Fin S_out.toThickened.genus,
      G_in.stage.toThickened.basisB (j.cast hG_eq) = S_out.toThickened.basisB j := fun j => by
    cases hB1 : G_in.stage.toThickened.basisB (j.cast hG_eq)
    cases hB2 : S_out.toThickened.basisB j
    congr 1; funext p
    have h1 := hS_basisB (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := by ext; simp
    rw [hcast, hB2] at h1
    have h2 := G_in.stage.basisB_eq (j.cast hG_eq) p
    rw [hB1] at h2
    exact h2.trans h1.symm
  let cA : ∀ j : Fin S_out.toThickened.genus, SmoothModelGrope4D (S_out.toThickened.basisA j) a :=
    fun j => hEq_bA j ▸ G_in.childA (j.cast hG_eq)
  let cB : ∀ j : Fin S_out.toThickened.genus, SmoothModelGrope4D (S_out.toThickened.basisB j) a :=
    fun j => hEq_bB j ▸ G_in.childB (j.cast hG_eq)
  have hcA_body : ∀ j, SmoothModelGrope4D.bodyCarrier (cA j) =
      SmoothModelGrope4D.bodyCarrier (G_in.childA (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_bodyCarrier _ _
  have hcB_body : ∀ j, SmoothModelGrope4D.bodyCarrier (cB j) =
      SmoothModelGrope4D.bodyCarrier (G_in.childB (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_bodyCarrier _ _
  have hcA_caps : ∀ j, SmoothModelGrope4D.capsCarrier (cA j) =
      SmoothModelGrope4D.capsCarrier (G_in.childA (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_capsCarrier _ _
  have hcB_caps : ∀ j, SmoothModelGrope4D.capsCarrier (cB j) =
      SmoothModelGrope4D.capsCarrier (G_in.childB (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_capsCarrier _ _
  have hcA_open : ∀ j, SmoothModelGrope4D.openCapsCarrier (cA j) =
      SmoothModelGrope4D.openCapsCarrier (G_in.childA (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_openCapsCarrier _ _
  have hcB_open : ∀ j, SmoothModelGrope4D.openCapsCarrier (cB j) =
      SmoothModelGrope4D.openCapsCarrier (G_in.childB (j.cast hG_eq)) := fun j => eqRec_smoothModelGrope4D_openCapsCarrier _ _
  have hFtot_sub : F_tot '' (handleToEuc4 '' P_tot) ⊆
      (G_in.stage.baseMap '' K_in) ∪ AnnImg ∪ V_use := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rcases hFtot_class p hp with ⟨_, _, hG⟩ | ⟨_, _, hV⟩ | ⟨_, _, hO⟩ | ⟨hfar, hC⟩
    · exact Or.inl (Or.inl hG)
    · exact Or.inr hV
    · rcases hO with ⟨w, hw, hwEq⟩
      rcases hAff_Kout_sub ⟨w, hw, rfl⟩ with ⟨q, hq, hqEq⟩
      exact Or.inl (Or.inr ⟨q, hq, by rw [← C.disc.extMap_eq q, hqEq]; exact hwEq⟩)
    · exact Or.inl (Or.inr ⟨p, show r₀ ≤ ‖(p.1 : Euc2)‖ by nlinarith [hε₀_pos, hr₀_pos], (C.disc.extMap_eq p).symm.trans hC.symm⟩)
  have hSthick_sub : S_out.toThickened.thickening ⊆ G_in.stage.toThickened.thickening ∪ AnnImg ∪ V_use := by
    rw [hS_thick]; refine union_subset (hFtot_sub.trans ?_) ?_
    · refine union_subset (union_subset ?_ (subset_union_right.trans subset_union_left)) subset_union_right
      exact (G_in.stage.thickening_eq.symm ▸ subset_union_left).trans (subset_union_left.trans subset_union_left)
    · exact (G_in.stage.thickening_eq.symm ▸ subset_union_right).trans (subset_union_left.trans subset_union_left)
  have hch_disj_Ann_V : ∀ (j : Fin g) (side : Bool),
      Disjoint (if side then SmoothModelGrope4D.bodyCarrier (G_in.childB j)
        else SmoothModelGrope4D.bodyCarrier (G_in.childA j)) (AnnImg ∪ V_use) := by
    intro j side; rw [Set.disjoint_left]; intro y hy hAV
    rcases hAV with hA | hV
    · have hyB : y ∈ SmoothModelGrope4D.bodyCarrier G_in := by
        cases side
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
      have hb : y ∈ Set.range b_in.map := hGin_inter_ann ▸ ⟨hyB, hA⟩
      have hSt : y ∈ G_in.stage.toThickened.thickening := G_in.stage.toThickened.bdry_subset hb
      cases side
      · exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j)
          (G_in.stage.basisA_subset_bdry j ((G_in.childA_inter_stage j).subset ⟨hy, hSt⟩)).1 hb
      · exact Set.disjoint_left.mp (torusMap_disjoint_bdy G_in.stage j)
          (G_in.stage.basisB_subset_bdry j ((G_in.childB_inter_stage j).subset ⟨hy, hSt⟩)).1 hb
    · cases side
      · exact hV.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
      · exact hV.2 (Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
  let G_out : SmoothModelGrope4D b (a + 1) :=
    { stage := S_out
      childA := cA
      childB := cB
      childA_inter_stage := fun j => by
        apply Subset.antisymm
        · rintro y ⟨hyA, hyS⟩
          change y ∈ SmoothModelGrope4D.bodyCarrier (cA j) at hyA
          rw [hcA_body j] at hyA
          rcases hSthick_sub hyS with (hSt | hAnn) | hV
          · have hm := (G_in.childA_inter_stage (j.cast hG_eq)).subset ⟨hyA, hSt⟩
            rwa [hEq_bA j] at hm
          · exact (Set.disjoint_left.mp (hch_disj_Ann_V (j.cast hG_eq) false) hyA (Or.inl hAnn)).elim
          · exact (Set.disjoint_left.mp (hch_disj_Ann_V (j.cast hG_eq) false) hyA (Or.inr hV)).elim
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (cA j)) (S_out.toThickened.basisA_subset j)
      childB_inter_stage := fun j => by
        apply Subset.antisymm
        · rintro y ⟨hyB, hyS⟩
          change y ∈ SmoothModelGrope4D.bodyCarrier (cB j) at hyB
          rw [hcB_body j] at hyB
          rcases hSthick_sub hyS with (hSt | hAnn) | hV
          · have hm := (G_in.childB_inter_stage (j.cast hG_eq)).subset ⟨hyB, hSt⟩
            rwa [hEq_bB j] at hm
          · exact (Set.disjoint_left.mp (hch_disj_Ann_V (j.cast hG_eq) true) hyB (Or.inl hAnn)).elim
          · exact (Set.disjoint_left.mp (hch_disj_Ann_V (j.cast hG_eq) true) hyB (Or.inr hV)).elim
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (cB j)) (S_out.toThickened.basisB_subset j)
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (cA j₁)) (SmoothModelGrope4D.bodyCarrier (cA j₂))
          rw [hcA_body j₁, hcA_body j₂]
          exact G_in.child_body_pw (show (Sum.inl (j₁.cast hG_eq) : Fin g ⊕ Fin g) ≠ Sum.inl (j₂.cast hG_eq) from
            fun h => hne (congrArg Sum.inl (by ext; simpa using congrArg Fin.val (Sum.inl.inj h))))
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (cA j₁)) (SmoothModelGrope4D.bodyCarrier (cB j₂))
          rw [hcA_body j₁, hcB_body j₂]; exact G_in.child_body_pw Sum.inl_ne_inr
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (cB j₁)) (SmoothModelGrope4D.bodyCarrier (cA j₂))
          rw [hcB_body j₁, hcA_body j₂]; exact G_in.child_body_pw Sum.inr_ne_inl
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (cB j₁)) (SmoothModelGrope4D.bodyCarrier (cB j₂))
          rw [hcB_body j₁, hcB_body j₂]
          exact G_in.child_body_pw (show (Sum.inr (j₁.cast hG_eq) : Fin g ⊕ Fin g) ≠ Sum.inr (j₂.cast hG_eq) from
            fun h => hne (congrArg Sum.inr (by ext; simpa using congrArg Fin.val (Sum.inr.inj h))))
      child_openCaps_disj_body := by
        have hbody_sub : S_out.toThickened.thickening ∪
            (⋃ l : Fin S_out.toThickened.genus, SmoothModelGrope4D.bodyCarrier (cA l)) ∪
            (⋃ l : Fin S_out.toThickened.genus, SmoothModelGrope4D.bodyCarrier (cB l)) ⊆
            SmoothModelGrope4D.bodyCarrier G_in ∪ AnnImg ∪ V_seam := by
          refine union_subset (union_subset ?_ ?_) ?_
          · exact hSthick_sub.trans (union_subset (union_subset
              ((subset_union_left.trans subset_union_left).trans (subset_union_left.trans subset_union_left))
              (subset_union_right.trans subset_union_left)) (sdiff_subset.trans subset_union_right))
          · exact iUnion_subset fun l => (hcA_body l).symm ▸
              (((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G_in.childA r)) (l.cast hG_eq)).trans
                (subset_union_right.trans subset_union_left)).trans (subset_union_left.trans subset_union_left))
          · exact iUnion_subset fun l => (hcB_body l).symm ▸
              (((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G_in.childB r)) (l.cast hG_eq)).trans
                subset_union_right).trans (subset_union_left.trans subset_union_left))
        rintro (j | j)
        · refine Disjoint.mono_right hbody_sub ?_
          change Disjoint (SmoothModelGrope4D.openCapsCarrier (cA j)) _
          rw [hcA_open j]
          have hsubO : SmoothModelGrope4D.openCapsCarrier (G_in.childA (j.cast hG_eq)) ⊆
              SmoothModelGrope4D.openCapsCarrier G_in :=
            (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G_in.childA l)) (j.cast hG_eq)).trans subset_union_left
          exact Disjoint.union_right (Disjoint.union_right
            (G_in.child_openCaps_disj_body (Sum.inl (j.cast hG_eq)))
            (hGin_open_disj_ann.mono_left hsubO))
            (hVseam_openCaps.symm.mono_left hsubO)
        · refine Disjoint.mono_right hbody_sub ?_
          change Disjoint (SmoothModelGrope4D.openCapsCarrier (cB j)) _
          rw [hcB_open j]
          have hsubO : SmoothModelGrope4D.openCapsCarrier (G_in.childB (j.cast hG_eq)) ⊆
              SmoothModelGrope4D.openCapsCarrier G_in :=
            (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G_in.childB l)) (j.cast hG_eq)).trans subset_union_right
          exact Disjoint.union_right (Disjoint.union_right
            (G_in.child_openCaps_disj_body (Sum.inr (j.cast hG_eq)))
            (hGin_open_disj_ann.mono_left hsubO))
            (hVseam_openCaps.symm.mono_left hsubO) }
  refine ⟨G_out, max (15 / 16) ((1 + ε₀) * r₀), max_lt (by norm_num) hcol_lt1, hSout_col, ?_, ?_, ?_⟩
  · refine union_subset (union_subset ?_ ?_) ?_
    · exact hSthick_sub.trans (union_subset (union_subset
        ((subset_union_left.trans subset_union_left).trans (subset_union_left.trans subset_union_left))
        (subset_union_right.trans subset_union_left)) (sdiff_subset.trans subset_union_right))
    · exact iUnion_subset fun l => (le_of_eq (hcA_body l)).trans
        (((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G_in.childA r)) (l.cast hG_eq)).trans
          (subset_union_right.trans subset_union_left)).trans (subset_union_left.trans subset_union_left))
    · exact iUnion_subset fun l => (le_of_eq (hcB_body l)).trans
        (((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G_in.childB r)) (l.cast hG_eq)).trans
          subset_union_right).trans (subset_union_left.trans subset_union_left))
  · ext y; constructor
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        change y ∈ SmoothModelGrope4D.capsCarrier (cA j) at hj
        rw [hcA_caps j] at hj; exact Or.inl (mem_iUnion.mpr ⟨j.cast hG_eq, hj⟩)
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        change y ∈ SmoothModelGrope4D.capsCarrier (cB j) at hj
        rw [hcB_caps j] at hj; exact Or.inr (mem_iUnion.mpr ⟨j.cast hG_eq, hj⟩)
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        left; refine mem_iUnion.mpr ⟨j.cast hG_eq.symm, ?_⟩
        change y ∈ SmoothModelGrope4D.capsCarrier (cA (j.cast hG_eq.symm))
        rw [hcA_caps]; simpa using hj
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        right; refine mem_iUnion.mpr ⟨j.cast hG_eq.symm, ?_⟩
        change y ∈ SmoothModelGrope4D.capsCarrier (cB (j.cast hG_eq.symm))
        rw [hcB_caps]; simpa using hj
  · ext y; constructor
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        change y ∈ SmoothModelGrope4D.openCapsCarrier (cA j) at hj
        rw [hcA_open j] at hj; exact Or.inl (mem_iUnion.mpr ⟨j.cast hG_eq, hj⟩)
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        change y ∈ SmoothModelGrope4D.openCapsCarrier (cB j) at hj
        rw [hcB_open j] at hj; exact Or.inr (mem_iUnion.mpr ⟨j.cast hG_eq, hj⟩)
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        left; refine mem_iUnion.mpr ⟨j.cast hG_eq.symm, ?_⟩
        change y ∈ SmoothModelGrope4D.openCapsCarrier (cA (j.cast hG_eq.symm))
        rw [hcA_open]; simpa using hj
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        right; refine mem_iUnion.mpr ⟨j.cast hG_eq.symm, ?_⟩
        change y ∈ SmoothModelGrope4D.openCapsCarrier (cB (j.cast hG_eq.symm))
        rw [hcB_open]; simpa using hj

/-! ## Section 2 — Finite Height-4 Grope Family → Globally Disjoint `P1BStep3OutletHeight2Grope` Family -/

private lemma uniEng03B_openCaps_sub_caps {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      G.openCapsCarrier ⊆ G.capsCarrier
  | 0, _, _C => image_subset_range _ _
  | _ + 1, _, G =>
      union_subset_union
        (iUnion_mono fun j => uniEng03B_openCaps_sub_caps (G.childA j))
        (iUnion_mono fun j => uniEng03B_openCaps_sub_caps (G.childB j))

private lemma uniEng03B_caps_sub_open_union_body {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      G.capsCarrier ⊆ G.openCapsCarrier ∪ G.bodyCarrier
  | 0, _, C => by
      rintro _ ⟨u, rfl⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Or.inl ⟨u, hu, rfl⟩
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        exact Or.inr ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩, (C.disc.agrees_boundary _).symm⟩
  | _ + 1, _, G => by
      rintro w (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        rcases uniEng03B_caps_sub_open_union_body (G.childA j) hj with hO | hB'
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, hO⟩))
        · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hB'⟩)))
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        rcases uniEng03B_caps_sub_open_union_body (G.childB j) hj with hO | hB'
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hO⟩))
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hB'⟩))

set_option maxHeartbeats 3600000 in
/-- **Finite Height-4 Grope Family → Globally Disjoint `P1BStep3OutletHeight2Grope` Family**:
Given ANY finite family of body-disjoint height-4 gropes `G4 : ∀ i : ι, SmoothModelGrope4D (b i) 4`
with OAI outlet collars `hCol i` and Stage-2 height-2 sub-gropes living inside per-index open rooms
`U_sub i ⊆ U_open \ Z_ext` (or globally inside `U_open \ Z_ext`), applies compiled
`p1bStep3_height2_family_balanced_contract` (`Close3A_01`) ONCE across all Stage-2 height-2
sub-gropes simultaneously, producing globally pairwise full-carrier-disjoint
`G2 : ∀ i : ι, P1BStep3OutletHeight2Grope orient K_obs (g i) (Φ i)` with:
- `(G2 i).b = b i`, `(G2 i).grope.stage = (G4 i).stage`,
- `(G2 i).grope.bodyCarrier ⊆ (G4 i).bodyCarrier`,
- `(G2 i).grope.carrier ⊆ (G4 i).bodyCarrier ∪ (U_open \ Z_ext)` (with every open leaf cap inside `U_open \ Z_ext`)! -/
theorem p1bStep3_uniEng_height4_family_to_outletHeight2Gropes
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {g : ι → FramedCircle} {Φ : ι → complexTwoSpace → M}
    {b : ι → FramedDiskBoundary M K_obs}
    (G4 : ∀ i : ι, SmoothModelGrope4D (b i) 4)
    (hCol : ∀ i : ι, (Φ i ∘ (g i).chart) =ᶠ[𝓝ˢ attachingCircle] ((G4 i).stage.baseMap ∘ complexTwoToEuc4CLE_A8))
    (hBody_pw : Pairwise fun i₁ i₂ : ι => Disjoint (G4 i₁).bodyCarrier (G4 i₂).bodyCarrier)
    (hCaps_disj_body : ∀ i₁ i₂ : ι, Disjoint (G4 i₁).openCapsCarrier (G4 i₂).bodyCarrier)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K_obs)
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hSub_UZ : ∀ (i : ι) (x : Fin (G4 i).stage.toThickened.genus ⊕ Fin (G4 i).stage.toThickened.genus),
      let G1 : SmoothModelGrope4D (Sum.elim (G4 i).stage.toThickened.basisA (G4 i).stage.toThickened.basisB x) 3 :=
        match x with | Sum.inl j => (G4 i).childA j | Sum.inr j => (G4 i).childB j
      ∀ (y : Fin G1.stage.toThickened.genus ⊕ Fin G1.stage.toThickened.genus),
        let Gsub : SmoothModelGrope4D (Sum.elim G1.stage.toThickened.basisA G1.stage.toThickened.basisB y) 2 :=
          match y with | Sum.inl l => G1.childA l | Sum.inr l => G1.childB l
        Gsub.carrier \ Set.range (Sum.elim G1.stage.toThickened.basisA G1.stage.toThickened.basisB y).map ⊆ U_open \ Z_ext) :
    ∃ G2 : ∀ i : ι, P1BStep3OutletHeight2Grope orient K_obs (g i) (Φ i),
      (∀ i, (G2 i).b = b i) ∧
      (∀ i, (G2 i).grope.bodyCarrier ⊆ (G4 i).bodyCarrier) ∧
      (∀ i, (G2 i).grope.openCapsCarrier ⊆ U_open \ Z_ext) ∧
      (∀ i, (G2 i).grope.carrier ⊆ (G4 i).bodyCarrier ∪ (U_open \ Z_ext)) ∧
      Pairwise (fun i₁ i₂ : ι => Disjoint (G2 i₁).grope.carrier (G2 i₂).grope.carrier) := by
  classical
  let Idx1 (i : ι) := Fin (G4 i).stage.toThickened.genus ⊕ Fin (G4 i).stage.toThickened.genus
  let b1 (i : ι) (x : Idx1 i) : FramedDiskBoundary M K_obs :=
    Sum.elim (G4 i).stage.toThickened.basisA (G4 i).stage.toThickened.basisB x
  let G1 (i : ι) (x : Idx1 i) : SmoothModelGrope4D (b1 i x) 3 :=
    match x with | Sum.inl j => (G4 i).childA j | Sum.inr j => (G4 i).childB j
  let Idx2 := Σ (i : ι) (x : Idx1 i),
    Fin (G1 i x).stage.toThickened.genus ⊕ Fin (G1 i x).stage.toThickened.genus
  let b2 (p : Idx2) : FramedDiskBoundary M K_obs :=
    Sum.elim (G1 p.1 p.2.1).stage.toThickened.basisA (G1 p.1 p.2.1).stage.toThickened.basisB p.2.2
  let Gsub (p : Idx2) : SmoothModelGrope4D (b2 p) 2 :=
    match p with
    | ⟨i, x, Sum.inl l⟩ => (G1 i x).childA l
    | ⟨i, x, Sum.inr l⟩ => (G1 i x).childB l
  have hG1_body_sub : ∀ i x, SmoothModelGrope4D.bodyCarrier (G1 i x) ⊆ (G4 i).bodyCarrier := by
    intro i x; cases x with
    | inl j =>
      exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G4 i).childA l)) j).trans
        (subset_union_right.trans subset_union_left)
    | inr j =>
      exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G4 i).childB l)) j).trans subset_union_right
  have hGsub_body_G1 : ∀ p : Idx2, (Gsub p).bodyCarrier ⊆ SmoothModelGrope4D.bodyCarrier (G1 p.1 p.2.1) := by
    rintro ⟨i, x, l | l⟩
    · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1 i x).childA r)) l).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1 i x).childB r)) l).trans subset_union_right
  have hGsub_body_G4 : ∀ p : Idx2, (Gsub p).bodyCarrier ⊆ (G4 p.1).bodyCarrier :=
    fun p => (hGsub_body_G1 p).trans (hG1_body_sub p.1 p.2.1)
  have hGsub_open_G4 : ∀ p : Idx2, (Gsub p).openCapsCarrier ⊆ (G4 p.1).openCapsCarrier := by
    rintro ⟨i, x, l | l⟩
    · have h1 : SmoothModelGrope4D.openCapsCarrier ((G1 i x).childA l) ⊆ SmoothModelGrope4D.openCapsCarrier (G1 i x) :=
        (subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G1 i x).childA r)) l).trans subset_union_left
      cases x with
      | inl j => exact h1.trans ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4 i).childA r)) j).trans subset_union_left)
      | inr j => exact h1.trans ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4 i).childB r)) j).trans subset_union_right)
    · have h1 : SmoothModelGrope4D.openCapsCarrier ((G1 i x).childB l) ⊆ SmoothModelGrope4D.openCapsCarrier (G1 i x) :=
        (subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G1 i x).childB r)) l).trans subset_union_right
      cases x with
      | inl j => exact h1.trans ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4 i).childA r)) j).trans subset_union_left)
      | inr j => exact h1.trans ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4 i).childB r)) j).trans subset_union_right)
  have hGsub_pw : Pairwise fun p₁ p₂ : Idx2 => Disjoint (Gsub p₁).bodyCarrier (Gsub p₂).bodyCarrier := by
    rintro ⟨i₁, x₁, y₁⟩ ⟨i₂, x₂, y₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
        have h1 : (Gsub ⟨i₁, x₁, y₁⟩).bodyCarrier =
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1 i₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1 i₁ x₁).childB l)) y₁ := by cases y₁ <;> rfl
        have h2 : (Gsub ⟨i₁, x₁, y₂⟩).bodyCarrier =
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1 i₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1 i₁ x₁).childB l)) y₂ := by cases y₂ <;> rfl
        rw [h1, h2]; exact (G1 i₁ x₁).child_body_pw hy
      · have h1 : SmoothModelGrope4D.bodyCarrier (G1 i₁ x₁) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((G4 i₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((G4 i₁).childB j)) x₁ := by cases x₁ <;> rfl
        have h2 : SmoothModelGrope4D.bodyCarrier (G1 i₁ x₂) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((G4 i₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((G4 i₁).childB j)) x₂ := by cases x₂ <;> rfl
        exact ((G4 i₁).child_body_pw hx).mono (h1 ▸ hGsub_body_G1 ⟨i₁, x₁, y₁⟩) (h2 ▸ hGsub_body_G1 ⟨i₁, x₂, y₂⟩)
    · exact (hBody_pw hi).mono (hGsub_body_G4 _) (hGsub_body_G4 _)
  let Z12 (i : ι) : Set M :=
    (G4 i).stage.toThickened.thickening ∪
      (⋃ j : Fin (G4 i).stage.toThickened.genus, ((G4 i).childA j).stage.toThickened.thickening) ∪
      (⋃ j : Fin (G4 i).stage.toThickened.genus, ((G4 i).childB j).stage.toThickened.thickening)
  have hZ12_cpt : ∀ i, IsCompact (Z12 i) := fun i =>
    ((G4 i).stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j => ((G4 i).childA j).stage.toThickened.isCompact_thickening)).union
      (isCompact_iUnion fun j => ((G4 i).childB j).stage.toThickened.isCompact_thickening)
  have hZ12_sub_G4 : ∀ i, Z12 i ⊆ (G4 i).bodyCarrier := fun i =>
    union_subset (union_subset (subset_union_left.trans subset_union_left)
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans (subset_union_right.trans subset_union_left)))
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans subset_union_right)
  have hGsub_body_inter_Z12 : ∀ p : Idx2, (Gsub p).bodyCarrier ∩ Z12 p.1 ⊆ Set.range (b2 p).map := by
    rintro ⟨i, x, y⟩ z ⟨hzB, hz12⟩
    have hnotSt1 : z ∉ (G4 i).stage.toThickened.thickening := by
      intro hzSt1
      have hb1 : z ∈ Set.range (b1 i x).map := by
        cases x with
        | inl j => exact ((G4 i).childA_inter_stage j).subset ⟨hGsub_body_G1 ⟨i, Sum.inl j, y⟩ hzB, hzSt1⟩
        | inr j => exact ((G4 i).childB_inter_stage j).subset ⟨hGsub_body_G1 ⟨i, Sum.inr j, y⟩ hzB, hzSt1⟩
      have hb2 : z ∈ Set.range (b2 ⟨i, x, y⟩).map := by
        cases y with
        | inl l => exact ((G1 i x).childA_inter_stage l).subset ⟨hzB, (G1 i x).stage.toThickened.bdry_subset hb1⟩
        | inr l => exact ((G1 i x).childB_inter_stage l).subset ⟨hzB, (G1 i x).stage.toThickened.bdry_subset hb1⟩
      have htor : z ∈ (G1 i x).stage.torusMap (Sum.elim id id y) '' modelPuncturedTorus4D := by
        cases y with
        | inl l => exact ((G1 i x).stage.basisA_subset_bdry l hb2).1
        | inr l => exact ((G1 i x).stage.basisB_subset_bdry l hb2).1
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G1 i x).stage (Sum.elim id id y)) htor hb1
    rcases hz12 with (hSt1 | hA) | hB
    · exact (hnotSt1 hSt1).elim
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      have hxj : x = Sum.inl j := by
        by_contra hne
        have h1 : z ∈ Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((G4 i).childA r))
            (fun r => SmoothModelGrope4D.bodyCarrier ((G4 i).childB r)) x := by
          cases x with
          | inl r => exact hGsub_body_G1 ⟨i, Sum.inl r, y⟩ hzB
          | inr r => exact hGsub_body_G1 ⟨i, Sum.inr r, y⟩ hzB
        exact Set.disjoint_left.mp ((G4 i).child_body_pw hne) h1 ((subset_union_left.trans subset_union_left) hj)
      cases x with
      | inr r => exact absurd hxj (by simp)
      | inl r =>
        obtain rfl : r = j := Sum.inl.inj hxj
        cases y with
        | inl l => exact ((G1 i (Sum.inl r)).childA_inter_stage l).subset ⟨hzB, hj⟩
        | inr l => exact ((G1 i (Sum.inl r)).childB_inter_stage l).subset ⟨hzB, hj⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      have hxj : x = Sum.inr j := by
        by_contra hne
        have h1 : z ∈ Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((G4 i).childA r))
            (fun r => SmoothModelGrope4D.bodyCarrier ((G4 i).childB r)) x := by
          cases x with
          | inl r => exact hGsub_body_G1 ⟨i, Sum.inl r, y⟩ hzB
          | inr r => exact hGsub_body_G1 ⟨i, Sum.inr r, y⟩ hzB
        exact Set.disjoint_left.mp ((G4 i).child_body_pw hne) h1 ((subset_union_left.trans subset_union_left) hj)
      cases x with
      | inl r => exact absurd hxj (by simp)
      | inr r =>
        obtain rfl : r = j := Sum.inr.inj hxj
        cases y with
        | inl l => exact ((G1 i (Sum.inr r)).childA_inter_stage l).subset ⟨hzB, hj⟩
        | inr l => exact ((G1 i (Sum.inr r)).childB_inter_stage l).subset ⟨hzB, hj⟩
  let Z_all : Set M := Z_ext ∪ ⋃ i : ι, Z12 i
  have hZall_cl : IsClosed Z_all := hZ_cl.union (isCompact_iUnion hZ12_cpt).isClosed
  have hGsub_UZ : ∀ p : Idx2, (Gsub p).carrier \ Set.range (b2 p).map ⊆ U_open \ Z_all := by
    rintro ⟨i, x, y⟩ z ⟨hzC, hznb⟩
    have hUZ : z ∈ U_open \ Z_ext := by
      cases y with
      | inl l => exact hSub_UZ i x (Sum.inl l) ⟨hzC, hznb⟩
      | inr l => exact hSub_UZ i x (Sum.inr l) ⟨hzC, hznb⟩
    refine ⟨hUZ.1, ?_⟩
    rintro (hZ | hZ12)
    · exact hUZ.2 hZ
    · rcases mem_iUnion.mp hZ12 with ⟨i', hi'⟩
      rcases hzC with hzB | hzCap
      · by_cases hii' : i = i'
        · subst hii'; exact hznb (hGsub_body_inter_Z12 ⟨i, x, y⟩ ⟨hzB, hi'⟩)
        · exact Set.disjoint_left.mp (hBody_pw hii') (hGsub_body_G4 ⟨i, x, y⟩ hzB) (hZ12_sub_G4 i' hi')
      · rcases uniEng03B_caps_sub_open_union_body (Gsub ⟨i, x, y⟩) hzCap with hzO | hzB
        · exact Set.disjoint_left.mp (hCaps_disj_body i i') (hGsub_open_G4 ⟨i, x, y⟩ hzO) (hZ12_sub_G4 i' hi')
        · by_cases hii' : i = i'
          · subst hii'; exact hznb (hGsub_body_inter_Z12 ⟨i, x, y⟩ ⟨hzB, hi'⟩)
          · exact Set.disjoint_left.mp (hBody_pw hii') (hGsub_body_G4 ⟨i, x, y⟩ hzB) (hZ12_sub_G4 i' hi')
  -- Call compiled `p1bStep3_height2_family_balanced_contract` ONCE across ALL `Gsub p`!
  obtain ⟨Δ2, _, _, _, hΔ2_open, hΔ2_rng, hΔ2_pw, hΔ2_sign, hΔ2_fin, hΔ2_nt, hΔ2_bal⟩ :=
    p1bStep3_height2_family_balanced_contract orient Gsub hGsub_pw
      (fun p₁ p₂ => (hCaps_disj_body p₁.1 p₂.1).mono (hGsub_open_G4 p₁) (hGsub_body_G4 p₂))
      U_open hU_open hU_K Z_all hZall_cl hGsub_UZ
  -- Reassemble `G2_grope i : SmoothModelGrope4D (b i) 2`!
  have hS1_sub_Z12 : ∀ i x, (G1 i x).stage.toThickened.thickening ⊆ Z12 i := by
    intro i x; cases x with
    | inl j => exact (subset_iUnion (fun k => ((G4 i).childA k).stage.toThickened.thickening) j).trans (subset_union_right.trans subset_union_left)
    | inr j => exact (subset_iUnion (fun k => ((G4 i).childB k).stage.toThickened.thickening) j).trans subset_union_right
  have hbody1_eq : ∀ i x,
      (G1 i x).stage.toThickened.thickening ∪
        (⋃ l : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisA l).map) ∪
        (⋃ l : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisB l).map) =
        (G1 i x).stage.toThickened.thickening := fun i x =>
    Subset.antisymm (union_subset (union_subset Subset.rfl (iUnion_subset (G1 i x).stage.toThickened.basisA_subset))
      (iUnion_subset (G1 i x).stage.toThickened.basisB_subset)) (subset_union_left.trans subset_union_left)
  let G1' (i : ι) (x : Idx1 i) : SmoothModelGrope4D (b1 i x) 1 :=
    { stage := (G1 i x).stage
      childA := fun l => Δ2 ⟨i, x, Sum.inl l⟩
      childB := fun l => Δ2 ⟨i, x, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((G1 i x).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((G1 i x).stage.toThickened.basisB_subset l)
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact p1bStep3_torusBasis_pw_disjoint (G1 i x).stage (show (l₁, false) ≠ (l₂, false) from fun h => hne (by cases h; rfl))
        · exact p1bStep3_torusBasis_pw_disjoint (G1 i x).stage (show (l₁, false) ≠ (l₂, true) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1 i x).stage (show (l₁, true) ≠ (l₂, false) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1 i x).stage (show (l₁, true) ≠ (l₂, true) from fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · change Disjoint ((Δ2 ⟨i, x, Sum.inl l⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            ((G1 i x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisB r).map))
          rw [hbody1_eq i x]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ2_open _ hy).2 (Or.inr (mem_iUnion.mpr ⟨i, hS1_sub_Z12 i x hS⟩))
        · change Disjoint ((Δ2 ⟨i, x, Sum.inr l⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            ((G1 i x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1 i x).stage.toThickened.genus, Set.range ((G1 i x).stage.toThickened.basisB r).map))
          rw [hbody1_eq i x]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ2_open _ hy).2 (Or.inr (mem_iUnion.mpr ⟨i, hS1_sub_Z12 i x hS⟩)) }
  have hG1'_body : ∀ i x, SmoothModelGrope4D.bodyCarrier (G1' i x) = (G1 i x).stage.toThickened.thickening :=
    fun i x => hbody1_eq i x
  have hG2_body_raw : ∀ i : ι,
      (G4 i).stage.toThickened.thickening ∪
        (⋃ j : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j))) ∪
        (⋃ j : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j))) = Z12 i := fun i => by
    simp only [hG1'_body]; rfl
  let G2_grope (i : ι) : SmoothModelGrope4D (b i) 2 :=
    { stage := (G4 i).stage
      childA := fun j => G1' i (Sum.inl j)
      childB := fun j => G1' i (Sum.inr j)
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j)) ∩ _ = _
        rw [hG1'_body i (Sum.inl j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((G4 i).childA_inter_stage j).subset)
          (subset_inter ((G4 i).childA j).stage.toThickened.bdry_subset ((G4 i).stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j)) ∩ _ = _
        rw [hG1'_body i (Sum.inr j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((G4 i).childB_inter_stage j).subset)
          (subset_inter ((G4 i).childB j).stage.toThickened.bdry_subset ((G4 i).stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j₂)))
          rw [hG1'_body i (Sum.inl j₁), hG1'_body i (Sum.inl j₂)]
          exact ((G4 i).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j₂)))
          rw [hG1'_body i (Sum.inl j₁), hG1'_body i (Sum.inr j₂)]
          exact ((G4 i).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl j₂)))
          rw [hG1'_body i (Sum.inr j₁), hG1'_body i (Sum.inl j₂)]
          exact ((G4 i).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr j₂)))
          rw [hG1'_body i (Sum.inr j₁), hG1'_body i (Sum.inr j₂)]
          exact ((G4 i).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
      child_openCaps_disj_body := by
        rintro (j | j)
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' i (Sum.inl j)))
            ((G4 i).stage.toThickened.thickening ∪
              (⋃ r : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl r))) ∪
              (⋃ r : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr r))))
          rw [hG2_body_raw i]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open ⟨i, Sum.inl j, Sum.inl l⟩ hy).2 (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩))
          · exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open ⟨i, Sum.inl j, Sum.inr l⟩ hy).2 (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩))
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' i (Sum.inr j)))
            ((G4 i).stage.toThickened.thickening ∪
              (⋃ r : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inl r))) ∪
              (⋃ r : Fin (G4 i).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' i (Sum.inr r))))
          rw [hG2_body_raw i]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open ⟨i, Sum.inr j, Sum.inl l⟩ hy).2 (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩))
          · exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open ⟨i, Sum.inr j, Sum.inr l⟩ hy).2 (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩)) }
  have hG2_body : ∀ i, (G2_grope i).bodyCarrier = Z12 i := hG2_body_raw
  have hG2_caps_sub : ∀ i, (G2_grope i).capsCarrier ⊆
      ⋃ (x : Idx1 i) (y : Fin (G1 i x).stage.toThickened.genus ⊕ Fin (G1 i x).stage.toThickened.genus),
        Set.range (Δ2 ⟨i, x, y⟩).disc.framing := by
    intro i z hz
    rcases hz with hA | hB
    · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
      · rcases mem_iUnion.mp hAA with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inl l, hl⟩
      · rcases mem_iUnion.mp hAB with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inr l, hl⟩
    · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
      · rcases mem_iUnion.mp hBA with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inl l, hl⟩
      · rcases mem_iUnion.mp hBB with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inr l, hl⟩
  have hΔ2_bdy_in_Z12 : ∀ p : Idx2, Set.range (b2 p).map ⊆ Z12 p.1 := by
    rintro ⟨i, x, l | l⟩ z hz
    · exact hS1_sub_Z12 i x ((G1 i x).stage.toThickened.basisA_subset l hz)
    · exact hS1_sub_Z12 i x ((G1 i x).stage.toThickened.basisB_subset l hz)
  have hLeaf_toIdx2 : ∀ (i : ι) (q : GropeLeafCapIndex (G2_grope i)),
      ∃ p : Idx2, p.1 = i ∧
        (gropeLeafCap (G2_grope i) q).disc.framing = (Δ2 p).disc.framing ∧
        (gropeLeafCap (G2_grope i) q).disc.core = (Δ2 p).disc.core ∧
        discCoreMap4D (gropeLeafCap (G2_grope i) q).disc = discCoreMap4D (Δ2 p).disc ∧
        discSelfInterSignSum orient (gropeLeafCap (G2_grope i) q).disc = discSelfInterSignSum orient (Δ2 p).disc := by
    rintro i ⟨j, ⟨l, ⟨⟩ | ⟨⟩⟩ | ⟨l, ⟨⟩ | ⟨⟩⟩⟩
    · exact ⟨⟨i, Sum.inl j, Sum.inl l⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨i, Sum.inl j, Sum.inr l⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨i, Sum.inr j, Sum.inl l⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨i, Sum.inr j, Sum.inr l⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hLeaf_pw : ∀ i : ι, Pairwise fun q₁ q₂ : GropeLeafCapIndex (G2_grope i) =>
      Disjoint (Set.range (gropeLeafCap (G2_grope i) q₁).disc.framing)
        (Set.range (gropeLeafCap (G2_grope i) q₂).disc.framing) := by
    intro i
    rintro ⟨j₁, ⟨l₁, ⟨⟩ | ⟨⟩⟩ | ⟨l₁, ⟨⟩ | ⟨⟩⟩⟩ ⟨j₂, ⟨l₂, ⟨⟩ | ⟨⟩⟩ | ⟨l₂, ⟨⟩ | ⟨⟩⟩⟩ hne <;>
      exact hΔ2_pw (fun h => hne (by
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        have hj := congrArg Sigma.fst h2
        have hl := (Sigma.mk.inj h2).2
        first
        | (cases Sum.inl.inj hj; have hl' := eq_of_heq hl; cases Sum.inl.inj hl'; rfl)
        | (cases Sum.inl.inj hj; have hl' := eq_of_heq hl; cases Sum.inr.inj hl'; rfl)
        | (cases Sum.inr.inj hj; have hl' := eq_of_heq hl; cases Sum.inl.inj hl'; rfl)
        | (cases Sum.inr.inj hj; have hl' := eq_of_heq hl; cases Sum.inr.inj hl'; rfl)
        | (cases Sum.inl.inj hj; have hl' := eq_of_heq hl; exact absurd hl' (by simp))
        | (cases Sum.inr.inj hj; have hl' := eq_of_heq hl; exact absurd hl' (by simp))
        | exact absurd hj (by simp)))
  have hObs_clear : ∀ i : ι, Disjoint (G2_grope i).carrier K_obs := fun i => by
    refine Disjoint.union_left ?_ ?_
    · rw [hG2_body i]
      exact Disjoint.union_left
        (Disjoint.union_left (G4 i).stage.toThickened.disjoint_K
          (disjoint_iUnion_left.mpr fun j => ((G4 i).childA j).stage.toThickened.disjoint_K))
        (disjoint_iUnion_left.mpr fun j => ((G4 i).childB j).stage.toThickened.disjoint_K)
    · refine Disjoint.mono_left (hG2_caps_sub i) (disjoint_iUnion₂_left.mpr fun x y => (Δ2 ⟨i, x, y⟩).disc.disjoint_K)
  let G2 : ∀ i : ι, P1BStep3OutletHeight2Grope orient K_obs (g i) (Φ i) := fun i =>
    { b := b i
      grope := G2_grope i
      collar := hCol i
      leaf_pw := hLeaf_pw i
      leaf_open_body := fun q => by
        obtain ⟨p, hp, hfr, -, -, -⟩ := hLeaf_toIdx2 i q
        rw [hfr, hG2_body i]
        exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ2_open p hy).2 (Or.inr (mem_iUnion.mpr ⟨i, hZ⟩))
      leaf_transverse := fun q u v huv hEq => by
        obtain ⟨p, -, -, hcore, hcm, -⟩ := hLeaf_toIdx2 i q
        rw [hcore] at hEq; rw [hcm]
        exact isManifoldTransverseAt_of_sign_ne_zero_A8 orient (hΔ2_sign p u v huv hEq)
      leaf_fin := fun q => by
        obtain ⟨p, -, -, hcore, -, -⟩ := hLeaf_toIdx2 i q
        simpa only [hcore] using hΔ2_fin p
      leaf_no_triple := fun q u v w huv huw => by
        obtain ⟨p, -, -, hcore, -, -⟩ := hLeaf_toIdx2 i q
        rw [hcore] at huv huw
        by_contra h
        push Not at h
        exact hΔ2_nt p u v w h.1 h.2.1 h.2.2 huv huw
      leaf_balanced := fun q => by
        obtain ⟨p, -, -, -, -, hbal⟩ := hLeaf_toIdx2 i q
        rw [hbal]; exact hΔ2_bal p
      obs_clear := hObs_clear i }
  refine ⟨G2, fun _ => rfl, fun i => hG2_body i ▸ hZ12_sub_G4 i, ?_, ?_, ?_⟩
  · intro i z hz
    rcases hz with hA | hB
    · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
      · rcases mem_iUnion.mp hAA with ⟨l, hl⟩; exact ⟨(hΔ2_open _ hl).1, fun hZ => (hΔ2_open _ hl).2 (Or.inl hZ)⟩
      · rcases mem_iUnion.mp hAB with ⟨l, hl⟩; exact ⟨(hΔ2_open _ hl).1, fun hZ => (hΔ2_open _ hl).2 (Or.inl hZ)⟩
    · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
      · rcases mem_iUnion.mp hBA with ⟨l, hl⟩; exact ⟨(hΔ2_open _ hl).1, fun hZ => (hΔ2_open _ hl).2 (Or.inl hZ)⟩
      · rcases mem_iUnion.mp hBB with ⟨l, hl⟩; exact ⟨(hΔ2_open _ hl).1, fun hZ => (hΔ2_open _ hl).2 (Or.inl hZ)⟩
  · intro i z hz
    rcases hz with hB | hC
    · exact Or.inl ((hG2_body i ▸ hZ12_sub_G4 i) hB)
    · rcases mem_iUnion₂.mp (hG2_caps_sub i hC) with ⟨x, y, hxy⟩
      rcases hΔ2_rng ⟨i, x, y⟩ hxy with hUZ | hb
      · exact Or.inr ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl hZ)⟩
      · exact Or.inl (hZ12_sub_G4 i (hΔ2_bdy_in_Z12 ⟨i, x, y⟩ hb))
  · intro i₁ i₂ hne
    have hB_pw : Disjoint (G2_grope i₁).bodyCarrier (G2_grope i₂).bodyCarrier := by
      rw [hG2_body i₁, hG2_body i₂]
      exact (hBody_pw hne).mono (hZ12_sub_G4 i₁) (hZ12_sub_G4 i₂)
    have hC_B : ∀ {a c : ι}, a ≠ c → Disjoint (G2_grope a).capsCarrier (G2_grope c).bodyCarrier := fun {a c} hac => by
      rw [hG2_body c]
      refine Disjoint.mono_left (hG2_caps_sub a) (disjoint_iUnion₂_left.mpr fun x y => ?_)
      rw [Set.disjoint_left]; intro z hz hZc
      rcases hΔ2_rng ⟨a, x, y⟩ hz with hUZ | hb
      · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨c, hZc⟩))
      · exact Set.disjoint_left.mp (hBody_pw hac) (hZ12_sub_G4 a (hΔ2_bdy_in_Z12 ⟨a, x, y⟩ hb)) (hZ12_sub_G4 c hZc)
    have hC_pw : Disjoint (G2_grope i₁).capsCarrier (G2_grope i₂).capsCarrier :=
      Disjoint.mono (hG2_caps_sub i₁) (hG2_caps_sub i₂)
        (disjoint_iUnion₂_left.mpr fun x₁ y₁ => disjoint_iUnion₂_right.mpr fun x₂ y₂ =>
          hΔ2_pw (fun h => hne (congrArg Sigma.fst h)))
    exact Disjoint.union_left (Disjoint.union_right hB_pw (hC_B hne.symm).symm)
      (Disjoint.union_right (hC_B hne) hC_pw)

end CollarGlueAndHeight4To2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_grope_attach_outerCapCollar
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_height4_family_to_outletHeight2Gropes
