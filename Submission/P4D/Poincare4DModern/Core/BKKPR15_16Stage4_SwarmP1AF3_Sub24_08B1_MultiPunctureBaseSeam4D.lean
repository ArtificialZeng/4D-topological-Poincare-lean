/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08A_AnnulusToDonorTorusGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `Sub24_08B1`: Universal Multi-Puncture Base-Seam Smoothing (`g ≥ 1`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_08B1_MultiPunctureBaseSeam4D`)

Compact (~22 KB) universal base-puncture seam smoother built on compiled `Sub24_08A`:
given ANY punctured base `(F, UF)` with `g` punctures `(u j, δ j)` and pairwise-disjoint collar
margins `ε j ∈ (0, 1/2]` inside `ball 0 R_src` (`R_src < 1`), and `g` exterior tube annuli
`A j : Cdx25B2RegularAnnulus M` matching `F` pointwise at `‖w‖ = 1` (`handleToEuc4 q.1`),
simultaneously smooths ALL `g` base puncture seams via `Sub24_08A.sub24_08A_smooth_base_puncture_seam`
and patches them into `(F', UF')` on `baseDom` with:
- `IsOpen UF'`, `ContMDiffOn ∞ F' UF'`, `Bijective fderiv`, `InjOn F' baseDom`,
- `F' z = F z` outside `⋃ j, {‖x - u j‖ < (1 + ε j / 2) * δ j}`,
- `F' z ∈ F '' colDom j` on each collar `colDom j` (hence `F' '' baseDom ⊆ F '' baseDom`),
- smoothed annuli `A'_j` with IDENTICAL outer rims `A'_j ((3/2) • θ, v) = A j ((3/2) • θ, v)`
  and exact `A'_j z = G_j (sub24_08A_revRad4D z)` matching `F' z = G_j (invAff j z)` across `‖s‖ = 1`
  (discharging `Sub24_07B`'s `hseam_open` with **ZERO seam-germ assumption**!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section MultiPunctureBaseSeam

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Affine coordinate inverse `(x, v) ↦ (δ⁻¹ • (x - u), v)` around puncture `(u, δ)`. -/
def sub24_08B1_invAff (u : Euc 2) (δ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (δ⁻¹ • ((euc4ToEuc2Prod z).1 - u), (euc4ToEuc2Prod z).2)

lemma sub24_08B1_invAff_norm (u : Euc 2) {δ : ℝ} (hδ0 : 0 < δ) (z : Euc4) :
    ‖(euc4ToEuc2Prod (sub24_08B1_invAff u δ z)).1‖ = ‖(euc4ToEuc2Prod z).1 - u‖ / δ := by
  simp only [sub24_08B1_invAff, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le), inv_mul_eq_div]

/-- **Universal Multi-Puncture Base-Seam Smoother (`sub24_08B1_smooth_multiPuncture_base_seams`)**:
Smoothly glues ALL `g` base puncture seams `(u j, δ j)` onto `A j : Cdx25B2RegularAnnulus M`
with ZERO seam-germ assumption, producing `(F', UF', W_j, G_j, A'_j, V_in')` ready for
`Sub24_08A.sub24_08A_absorb_annulus_into_puncturedTorus` and `Sub24_07B`! -/
theorem sub24_08B1_smooth_multiPuncture_base_seams
    {g : ℕ} {R_src : ℝ} (hRsrc1 : R_src < 1)
    (u : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j) (hε_le : ∀ j, ε j ≤ 1 / 2)
    (hu_col_in : ∀ j, ‖u j‖ + (1 + ε j) * δ j < R_src)
    (hu_col_disj : Pairwise fun j₁ j₂ => (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖)
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (A : Fin g → Cdx25B2RegularAnnulus M)
    (hRim_in : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (handleToEuc4 q.1) = F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)))
    (V_in : Fin g → Set M)
    (hVin_open : ∀ j, IsOpen (V_in j))
    (hVin_rim : ∀ (j : Fin g) (q : attachingRegion),
      F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in j)
    (hDisj_A_base : ∀ j,
      Disjoint ((A j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}))) :
    let baseDom : Set Euc4 :=
      handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}
    let colDom (j : Fin g) : Set Euc4 :=
      {z : Euc4 | δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u j‖ ≤ (1 + ε j) * δ j ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
    ∃ (F' : Euc4 → M) (UF' : Set Euc4)
      (W_j : Fin g → Set Euc4) (G_j : Fin g → Euc4 → M)
      (A'_j : Fin g → Cdx25B2RegularAnnulus M) (V_in' : Fin g → Set M),
      IsOpen UF' ∧ baseDom ⊆ UF' ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F' UF' ∧
      (∀ z ∈ UF', Function.Bijective (fderiv ℝ (chartAt Euc4 (F' z) ∘ F') z)) ∧
      Set.InjOn F' baseDom ∧
      F' '' baseDom ⊆ F '' baseDom ∧
      (∀ z : Euc4, (∀ j, (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖) → F' z = F z) ∧
      (∀ j z, z ∈ colDom j → F' z ∈ F '' colDom j) ∧
      (∀ j z, z ∈ colDom j →
        F' z = G_j j (sub24_08B1_invAff (u j) (δ j) z) ∧
        1 ≤ ‖(euc4ToEuc2Prod (sub24_08B1_invAff (u j) (δ j) z)).1‖ ∧
        ‖(euc4ToEuc2Prod (sub24_08B1_invAff (u j) (δ j) z)).1‖ ≤ 1 + ε j ∧
        ‖(euc4ToEuc2Prod (sub24_08B1_invAff (u j) (δ j) z)).2‖ ≤ 1) ∧
      (∀ j, IsOpen (W_j j) ∧
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε j ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W_j j ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G_j j) (W_j j) ∧
        (∀ z ∈ W_j j, Function.Bijective (fderiv ℝ (chartAt Euc4 (G_j j z) ∘ G_j j) z)) ∧
        Set.InjOn (G_j j) {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε j ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∧
      (∀ j, (∀ z ∈ cdx25B_annulus, (A'_j j).F z = G_j j (sub24_08A_revRad4D z)) ∧
        (∀ q : attachingRegion, (A'_j j).F (handleToEuc4 q.1) = G_j j (handleToEuc4 q.1)) ∧
        (∀ q : attachingRegion,
          (A'_j j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            (A j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
        (A'_j j).F '' cdx25B_annulus ⊆ (A j).F '' cdx25B_annulus ∪ V_in' j ∧
        (A'_j j).F '' cdx25B_openAnnulus ⊆ (A j).F '' cdx25B_openAnnulus ∪ V_in' j) ∧
      (∀ j, IsOpen (V_in' j) ∧ V_in' j ⊆ V_in j ∧
        Disjoint (V_in' j)
          (F '' (baseDom ∩ {z : Euc4 | (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖}))) := by
  classical
  intro baseDom colDom
  have hCol_sub_base (j : Fin g) : colDom j ⊆ baseDom := by
    intro z hz
    have hx_lt1 : ‖(euc4ToEuc2Prod z).1‖ < 1 := by
      have htri := norm_add_le ((euc4ToEuc2Prod z).1 - u j) (u j)
      rw [sub_add_cancel] at htri; linarith [hz.2.1, hu_col_in j, hRsrc1]
    refine ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hx_lt1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), fun l => ?_, by
      simp [handleToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
    by_cases hlj : l = j
    · subst hlj; exact hz.1
    · have hgap : (1 + ε l) * δ l + (1 + ε j) * δ j < ‖u l - u j‖ := hu_col_disj hlj
      have htri := norm_sub_le_norm_sub_add_norm_sub (u l) (euc4ToEuc2Prod z).1 (u j)
      rw [norm_sub_rev (u l) (euc4ToEuc2Prod z).1] at htri
      change δ l ≤ ‖(euc4ToEuc2Prod z).1 - u l‖
      nlinarith [hz.2.1, hε0 l, hδ0 l]
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hVeff_ex (j : Fin g) : ∃ V_in' : Set M, IsOpen V_in' ∧ V_in' ⊆ V_in j ∧
      (∀ q : attachingRegion, F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in') ∧
      Disjoint V_in' (F '' (baseDom ∩ {z : Euc4 | (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖})) := by
    let FarH : Set StandardHandle :=
      {p : StandardHandle | (∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖) ∧
        (1 + ε j / 2) * δ j ≤ ‖(p.1 : Euc 2) - u j‖}
    have hFarH_cl : IsClosed FarH := by
      have hEq : FarH = (⋂ l : Fin g, {p : StandardHandle | δ l ≤ ‖(p.1 : Euc 2) - u l‖}) ∩
          {p : StandardHandle | (1 + ε j / 2) * δ j ≤ ‖(p.1 : Euc 2) - u j‖} := by
        ext p; simp [FarH]
      rw [hEq]
      exact (isClosed_iInter fun l => isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).inter
        (isClosed_le continuous_const
          ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    have hFar_eq : baseDom ∩ {z : Euc4 | (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖} =
        handleToEuc4 '' FarH := by
      ext z; constructor
      · rintro ⟨⟨p, hp, rfl⟩, hge⟩
        exact ⟨p, ⟨hp, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hge⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hge⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hge⟩
    have hFar_cpt : IsCompact (handleToEuc4 '' FarH) :=
      hFarH_cl.isCompact.image (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
    have hFar_sub_UF : handleToEuc4 '' FarH ⊆ UF :=
      (image_mono (by exact fun _ hp => hp.1)).trans hF_dom
    have hImg_cl : IsClosed (F '' (handleToEuc4 '' FarH)) :=
      (hFar_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hFar_sub_UF)).isClosed
    refine ⟨V_in j ∩ (F '' (handleToEuc4 '' FarH))ᶜ, (hVin_open j).inter hImg_cl.isOpen_compl,
      inter_subset_left, fun q => ⟨hVin_rim j q, ?_⟩, ?_⟩
    · rintro ⟨z, ⟨p, ⟨hp, hge⟩, rfl⟩, hEq⟩
      have hrim_mem : euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1) ∈ colDom j := by
        refine ⟨?_, ?_, by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2⟩
        · simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact le_rfl
        · simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
          nlinarith [hε0 j, hδ0 j]
      have hz_eq := hF_inj ⟨p, hp, rfl⟩ (hCol_sub_base j hrim_mem) hEq
      have h1 := congrArg (fun x => ‖(euc4ToEuc2Prod x).1 - u j‖) hz_eq
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one] at h1
      nlinarith [hε0 j, hδ0 j, hge]
    · rw [hFar_eq, Set.disjoint_left]; intro _ hx hy; exact hx.2 hy
  choose V_in' hVin'_open hVin'_sub hVin'_rim hVin'_disj using hVeff_ex
  -- Smooth each puncture seam individually via compiled `Sub24_08A.sub24_08A_smooth_base_puncture_seam`.
  have hStep1 (j : Fin g) :=
    sub24_08A_smooth_base_puncture_seam hUF_open hF_cd hF_bij (u j) (hδ0 j) (hε0 j) (hε_le j)
      ((hCol_sub_base j).trans hF_dom) (hF_inj.mono (hCol_sub_base j)) (A j) (hRim_in j)
      ((hDisj_A_base j).mono_right (image_mono (hCol_sub_base j)))
      (hVin'_open j) (hVin'_rim j)
  choose W_j G_j A'_j hWj_open hWj_sub hGj_cd hGj_bij hGj_inj hGj_out hA'j_eq hA'j_in hA'j_out
    hGj_img hA'j_img hA'j_openImg using hStep1
  let invAff (j : Fin g) : Euc4 → Euc4 := sub24_08B1_invAff (u j) (δ j)
  have hInvAff_eq (j : Fin g) :
      invAff j = fun x => cdx25B2_radScale (δ j)⁻¹ x + euc2ProdToEuc4 (-(δ j)⁻¹ • u j, 0) := by
    funext x
    dsimp only [invAff, sub24_08B1_invAff]
    rw [cdx25B2_radScale_eq]
    change euc2ProdToEuc4CLM ((δ j)⁻¹ • ((euc4ToEuc2Prod x).1 - u j), (euc4ToEuc2Prod x).2) =
      euc2ProdToEuc4CLM ((δ j)⁻¹ • (euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2) +
        euc2ProdToEuc4CLM (-(δ j)⁻¹ • u j, 0)
    rw [← map_add]
    congr 1; rw [Prod.mk_add_mk]; apply Prod.ext
    · rw [smul_sub, sub_eq_add_neg, neg_smul]
    · simp
  have hInvAff_cd (j : Fin g) : ContDiffOn ℝ ∞ (invAff j) Set.univ := by
    rw [hInvAff_eq]
    exact ((cdx25B2_radScale (δ j)⁻¹).contDiff.add contDiff_const).contDiffOn
  have hInvAff_bij (j : Fin g) (z : Euc4) : Function.Bijective (fderiv ℝ (invAff j) z) := by
    rw [hInvAff_eq]
    have hfd : HasFDerivAt (fun x => cdx25B2_radScale (δ j)⁻¹ x + euc2ProdToEuc4 (-(δ j)⁻¹ • u j, 0))
        (cdx25B2_radScale (δ j)⁻¹ + 0) z :=
      (cdx25B2_radScale (δ j)⁻¹).hasFDerivAt.add (hasFDerivAt_const _ z)
    rw [add_zero] at hfd
    rw [hfd.fderiv]; exact cdx25B2_radScale_bij (inv_ne_zero (hδ0 j).ne')
  have hInvAff_norm (j : Fin g) (z : Euc4) :
      ‖(euc4ToEuc2Prod (invAff j z)).1‖ = ‖(euc4ToEuc2Prod z).1 - u j‖ / δ j :=
    sub24_08B1_invAff_norm (u j) (hδ0 j) z
  let U_col (j : Fin g) : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u j‖ < (1 + ε j) * δ j} ∩ invAff j ⁻¹' W_j j
  have hUcol_open (j : Fin g) : IsOpen (U_col j) :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      ((hWj_open j).preimage (by
        rw [hInvAff_eq j]; exact (cdx25B2_radScale (δ j)⁻¹).continuous.add continuous_const))
  have hUcol_pw : Pairwise fun j₁ j₂ => Disjoint (U_col j₁) (U_col j₂) := fun j₁ j₂ hne => by
    change Disjoint (U_col j₁) (U_col j₂)
    rw [Set.disjoint_left]; intro z h1 h2
    have h1' : ‖(euc4ToEuc2Prod z).1 - u j₁‖ < (1 + ε j₁) * δ j₁ := h1.1
    have h2' : ‖(euc4ToEuc2Prod z).1 - u j₂‖ < (1 + ε j₂) * δ j₂ := h2.1
    have hgap : (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖ := hu_col_disj hne
    have htri := norm_sub_le_norm_sub_add_norm_sub (u j₁) (euc4ToEuc2Prod z).1 (u j₂)
    rw [norm_sub_rev (u j₁) (euc4ToEuc2Prod z).1] at htri
    linarith
  let U_out_base : Set Euc4 :=
    UF ∩ ⋂ j : Fin g, {z : Euc4 | (1 + ε j / 2) * δ j < ‖(euc4ToEuc2Prod z).1 - u j‖}
  have hUout_base_open : IsOpen U_out_base :=
    hUF_open.inter (isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)
  let UF' : Set Euc4 := U_out_base ∪ ⋃ j : Fin g, U_col j
  have hUF'_open : IsOpen UF' := hUout_base_open.union (isOpen_iUnion hUcol_open)
  let F' : Euc4 → M := fun z =>
    if h : ∃ j : Fin g, z ∈ U_col j then G_j (Classical.choose h) (invAff (Classical.choose h) z)
    else F z
  have hF'_eq_col (j : Fin g) (z : Euc4) (hz : z ∈ U_col j) : F' z = G_j j (invAff j z) := by
    dsimp only [F']; split_ifs with hex
    · have hl : Classical.choose hex = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hUcol_pw hne) (Classical.choose_spec hex) hz
      rw [hl]
    · exact absurd ⟨j, hz⟩ hex
  have hF'_eq_out_le (z : Euc4) (hge : ∀ j, (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖) :
      F' z = F z := by
    dsimp only [F']; split_ifs with hex
    · set j := Classical.choose hex
      have hj : z ∈ U_col j := Classical.choose_spec hex
      have hge' : 1 + ε j / 2 ≤ ‖(euc4ToEuc2Prod (invAff j z)).1‖ := by
        rw [hInvAff_norm, le_div_iff₀ (hδ0 j)]; exact hge j
      rw [hGj_out j (invAff j z) hj.2 hge']
      congr 1; simp only [invAff, sub24_08B1_invAff, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
        mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    · rfl
  have hF'_eq_out (z : Euc4) (hz : z ∈ U_out_base) : F' z = F z :=
    hF'_eq_out_le z fun j => (mem_iInter.mp hz.2 j).le
  have hCol_comp (j : Fin g) :=
    cdx25B2_precomp_regular isOpen_univ (hWj_open j) (hGj_cd j) (hGj_bij j) (hInvAff_cd j)
      (fun z _ => hInvAff_bij j z)
  have hF'_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F' UF' := fun z hz => by
    rcases hz with hzO | hzU
    · exact ((hF_cd.contMDiffAt (hUF_open.mem_nhds hzO.1)).congr_of_eventuallyEq
        (Filter.Eventually.mono (hUout_base_open.mem_nhds hzO) hF'_eq_out)).contMDiffWithinAt
    · rcases mem_iUnion.mp hzU with ⟨j, hzC⟩
      exact (((hCol_comp j).2.1.contMDiffAt ((hCol_comp j).1.mem_nhds ⟨trivial, hzC.2⟩)).congr_of_eventuallyEq
        (Filter.Eventually.mono ((hUcol_open j).mem_nhds hzC) (hF'_eq_col j))).contMDiffWithinAt
  have hF'_bij : ∀ z ∈ UF', Function.Bijective (fderiv ℝ (chartAt Euc4 (F' z) ∘ F') z) := fun z hz => by
    rcases hz with hzO | hzU
    · have hev : (chartAt Euc4 (F' z) ∘ F') =ᶠ[𝓝 z] (chartAt Euc4 (F z) ∘ F) := by
        filter_upwards [hUout_base_open.mem_nhds hzO] with x hx
        simp only [Function.comp_apply, hF'_eq_out x hx, hF'_eq_out z hzO]
      rw [hev.fderiv_eq]; exact hF_bij z hzO.1
    · rcases mem_iUnion.mp hzU with ⟨j, hzC⟩
      have hev : (chartAt Euc4 (F' z) ∘ F') =ᶠ[𝓝 z]
          (chartAt Euc4 (G_j j (invAff j z)) ∘ (G_j j ∘ invAff j)) := by
        filter_upwards [(hUcol_open j).mem_nhds hzC] with x hx
        simp only [Function.comp_apply, hF'_eq_col j x hx, hF'_eq_col j z hzC]
      rw [hev.fderiv_eq]; exact (hCol_comp j).2.2 z ⟨trivial, hzC.2⟩
  have hF'_dom : baseDom ⊆ UF' := fun z hz => by
    by_cases hex : ∃ j : Fin g, ‖(euc4ToEuc2Prod z).1 - u j‖ < (1 + ε j) * δ j
    · rcases hex with ⟨j, hj⟩
      rcases hz with ⟨p, hp, rfl⟩
      have hlo : 1 ≤ ‖(euc4ToEuc2Prod (invAff j (handleToEuc4 p))).1‖ := by
        rw [hInvAff_norm, one_le_div (hδ0 j)]
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp j
      have hhi : ‖(euc4ToEuc2Prod (invAff j (handleToEuc4 p))).1‖ ≤ 1 + ε j := by
        rw [hInvAff_norm, div_le_iff₀ (hδ0 j)]; exact hj.le
      have hv : ‖(euc4ToEuc2Prod (invAff j (handleToEuc4 p))).2‖ ≤ 1 := by
        simpa [invAff, sub24_08B1_invAff, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
          mem_closedBall_zero_iff.mp p.2.2
      exact Or.inr (mem_iUnion.mpr ⟨j, hj, hWj_sub j ⟨by linarith, hhi, hv⟩⟩)
    · push Not at hex
      exact Or.inl ⟨hF_dom hz, mem_iInter.mpr fun j => by
        change (1 + ε j / 2) * δ j < ‖(euc4ToEuc2Prod z).1 - u j‖
        nlinarith [hex j, hε0 j, hδ0 j]⟩
  have hF'_col_img (j : Fin g) (z : Euc4) (hz : z ∈ colDom j) : F' z ∈ F '' colDom j := by
    by_cases hlt : ‖(euc4ToEuc2Prod z).1 - u j‖ < (1 + ε j) * δ j
    · have h1 : 1 ≤ ‖(euc4ToEuc2Prod (invAff j z)).1‖ := by
        rw [hInvAff_norm, one_le_div (hδ0 j)]; exact hz.1
      have h2 : ‖(euc4ToEuc2Prod (invAff j z)).1‖ ≤ 1 + ε j := by
        rw [hInvAff_norm, div_le_iff₀ (hδ0 j)]; exact hz.2.1
      have hv : ‖(euc4ToEuc2Prod (invAff j z)).2‖ ≤ 1 := by
        simpa [invAff, sub24_08B1_invAff, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2.2
      rw [hF'_eq_col j z ⟨hlt, hWj_sub j ⟨by linarith, h2, hv⟩⟩]
      exact hGj_img j (invAff j z) h1 h2 hv
    · have hge : ∀ l, (1 + ε l / 2) * δ l ≤ ‖(euc4ToEuc2Prod z).1 - u l‖ := fun l => by
        by_cases hlj : l = j
        · subst hlj; nlinarith [hε0 l, hδ0 l]
        · have hgap : (1 + ε l) * δ l + (1 + ε j) * δ j < ‖u l - u j‖ := hu_col_disj hlj
          have htri := norm_sub_le_norm_sub_add_norm_sub (u l) (euc4ToEuc2Prod z).1 (u j)
          rw [norm_sub_rev (u l) (euc4ToEuc2Prod z).1] at htri
          nlinarith [hgap, hz.2.1, hε0 l, hδ0 l]
      rw [hF'_eq_out_le z hge]; exact ⟨z, hz, rfl⟩
  have hF'_img_sub : F' '' baseDom ⊆ F '' baseDom := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hex : ∃ j, z ∈ colDom j
    · rcases hex with ⟨j, hj⟩
      exact image_mono (hCol_sub_base j) (hF'_col_img j z hj)
    · have hge : ∀ j, (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖ := fun j => by
        rcases hz with ⟨p, hp, rfl⟩
        by_contra! hlt
        apply hex
        refine ⟨j, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp j,
          by nlinarith [hε0 j, hδ0 j],
          by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
      rw [hF'_eq_out_le z hge]; exact ⟨z, hz, rfl⟩
  have hF'_eq_G_on_col (j : Fin g) (z : Euc4) (hz : z ∈ colDom j) :
      F' z = G_j j (invAff j z) ∧
        1 ≤ ‖(euc4ToEuc2Prod (invAff j z)).1‖ ∧
        ‖(euc4ToEuc2Prod (invAff j z)).1‖ ≤ 1 + ε j ∧
        ‖(euc4ToEuc2Prod (invAff j z)).2‖ ≤ 1 := by
    have h1 : 1 ≤ ‖(euc4ToEuc2Prod (invAff j z)).1‖ := by
      rw [hInvAff_norm, one_le_div (hδ0 j)]; exact hz.1
    have h2 : ‖(euc4ToEuc2Prod (invAff j z)).1‖ ≤ 1 + ε j := by
      rw [hInvAff_norm, div_le_iff₀ (hδ0 j)]; exact hz.2.1
    have hv : ‖(euc4ToEuc2Prod (invAff j z)).2‖ ≤ 1 := by
      simpa [invAff, sub24_08B1_invAff, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2.2
    refine ⟨?_, h1, h2, hv⟩
    by_cases hlt : ‖(euc4ToEuc2Prod z).1 - u j‖ < (1 + ε j) * δ j
    · exact hF'_eq_col j z ⟨hlt, hWj_sub j ⟨by linarith, h2, hv⟩⟩
    · have hge : ∀ l, (1 + ε l / 2) * δ l ≤ ‖(euc4ToEuc2Prod z).1 - u l‖ := fun l => by
        by_cases hlj : l = j
        · subst hlj; nlinarith [hε0 l, hδ0 l]
        · have hgap : (1 + ε l) * δ l + (1 + ε j) * δ j < ‖u l - u j‖ := hu_col_disj hlj
          have htri := norm_sub_le_norm_sub_add_norm_sub (u l) (euc4ToEuc2Prod z).1 (u j)
          rw [norm_sub_rev (u l) (euc4ToEuc2Prod z).1] at htri
          nlinarith [hgap, hz.2.1, hε0 l, hδ0 l]
      rw [hF'_eq_out_le z hge, hGj_out j (invAff j z) (hWj_sub j ⟨by linarith, h2, hv⟩)
        (by rw [hInvAff_norm, le_div_iff₀ (hδ0 j)]; exact hge j)]
      congr 1; simp only [invAff, sub24_08B1_invAff, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
        mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
      exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  have hF'_inj : Set.InjOn F' baseDom := fun z₁ hz₁ z₂ hz₂ hEq => by
    by_cases h1 : ∃ j, z₁ ∈ colDom j
    · rcases h1 with ⟨j, hj1⟩
      obtain ⟨w₁, hw₁col, hw₁Eq⟩ := hF'_col_img j z₁ hj1
      by_cases hj2 : z₂ ∈ colDom j
      · have hg1 := hF'_eq_G_on_col j z₁ hj1
        have hg2 := hF'_eq_G_on_col j z₂ hj2
        rw [hg1.1, hg2.1] at hEq
        have hinvEq := hGj_inj j ⟨by linarith [hg1.2.1], hg1.2.2.1, hg1.2.2.2⟩
          ⟨by linarith [hg2.2.1], hg2.2.2.1, hg2.2.2.2⟩ hEq
        have h12 := congrArg euc4ToEuc2Prod hinvEq
        simp only [invAff, sub24_08B1_invAff, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at h12
        have hfst : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
          sub_left_inj.mp (smul_right_injective Euc2 (inv_ne_zero (hδ0 j).ne') h12.1)
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
        exact congrArg euc2ProdToEuc4 (Prod.ext hfst h12.2)
      · exfalso
        by_cases h2 : ∃ k, z₂ ∈ colDom k
        · rcases h2 with ⟨k, hk2⟩
          have hjk : j ≠ k := fun h => hj2 (h ▸ hk2)
          obtain ⟨w₂, hw₂col, hw₂Eq⟩ := hF'_col_img k z₂ hk2
          have hwEq := hF_inj (hCol_sub_base j hw₁col) (hCol_sub_base k hw₂col)
            (hw₁Eq.trans (hEq.trans hw₂Eq.symm))
          rw [hwEq] at hw₁col
          have hgap : (1 + ε j) * δ j + (1 + ε k) * δ k < ‖u j - u k‖ := hu_col_disj hjk
          have htri := norm_sub_le_norm_sub_add_norm_sub (u j) (euc4ToEuc2Prod w₂).1 (u k)
          rw [norm_sub_rev (u j) (euc4ToEuc2Prod w₂).1] at htri
          linarith [hgap, hw₁col.2.1, hw₂col.2.1]
        · have hge2 : ∀ l, (1 + ε l / 2) * δ l ≤ ‖(euc4ToEuc2Prod z₂).1 - u l‖ := fun l => by
            rcases hz₂ with ⟨p, hp, rfl⟩
            by_contra! hlt; apply h2
            exact ⟨l, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp l,
              by nlinarith [hε0 l, hδ0 l],
              by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
          rw [hF'_eq_out_le z₂ hge2] at hEq
          have hwEq := hF_inj (hCol_sub_base j hw₁col) hz₂ (hw₁Eq.trans hEq)
          exact hj2 (hwEq ▸ hw₁col)
    · by_cases h2 : ∃ k, z₂ ∈ colDom k
      · rcases h2 with ⟨k, hk2⟩
        exfalso
        obtain ⟨w₂, hw₂col, hw₂Eq⟩ := hF'_col_img k z₂ hk2
        have hge1 : ∀ l, (1 + ε l / 2) * δ l ≤ ‖(euc4ToEuc2Prod z₁).1 - u l‖ := fun l => by
          rcases hz₁ with ⟨p, hp, rfl⟩; by_contra! hlt; apply h1
          exact ⟨l, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp l,
            by nlinarith [hε0 l, hδ0 l],
            by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
        rw [hF'_eq_out_le z₁ hge1] at hEq
        have hwEq := hF_inj hz₁ (hCol_sub_base k hw₂col) (hEq.trans hw₂Eq.symm)
        exact h1 ⟨k, hwEq ▸ hw₂col⟩
      · have hge1 : ∀ l, (1 + ε l / 2) * δ l ≤ ‖(euc4ToEuc2Prod z₁).1 - u l‖ := fun l => by
          rcases hz₁ with ⟨p, hp, rfl⟩; by_contra! hlt; apply h1
          exact ⟨l, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp l,
            by nlinarith [hε0 l, hδ0 l],
            by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
        have hge2 : ∀ l, (1 + ε l / 2) * δ l ≤ ‖(euc4ToEuc2Prod z₂).1 - u l‖ := fun l => by
          rcases hz₂ with ⟨p, hp, rfl⟩; by_contra! hlt; apply h2
          exact ⟨l, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp l,
            by nlinarith [hε0 l, hδ0 l],
            by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
        rw [hF'_eq_out_le z₁ hge1, hF'_eq_out_le z₂ hge2] at hEq
        exact hF_inj hz₁ hz₂ hEq
  exact ⟨F', UF', W_j, G_j, A'_j, V_in', hUF'_open, hF'_dom, hF'_cd, hF'_bij, hF'_inj, hF'_img_sub,
    hF'_eq_out_le, hF'_col_img, hF'_eq_G_on_col,
    fun j => ⟨hWj_open j, hWj_sub j, hGj_cd j, hGj_bij j, hGj_inj j⟩,
    fun j => ⟨hA'j_eq j, hA'j_in j, hA'j_out j, hA'j_img j, hA'j_openImg j⟩,
    fun j => ⟨hVin'_open j, hVin'_sub j, hVin'_disj j⟩⟩

end MultiPunctureBaseSeam

#print axioms sub24_08B1_smooth_multiPuncture_base_seams

end Poincare4DModern.Core
