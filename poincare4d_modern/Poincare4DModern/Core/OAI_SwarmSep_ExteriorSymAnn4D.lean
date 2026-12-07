import Poincare4DModern.Core.BKKPR17_18SymContractGlue4D
import Poincare4DModern.Core.OAI_SwarmSep_BendBalance4D

/-!
# Exact Collar-Injective Symmetric Contraction Annulus & Core Builders (`OAI_SwarmSep_ExteriorSymAnn4D`)

Upgrades the core gluing primitives of `BKKPR17_18SymContractGlue4D` with exact collar injectivity,
obstacle-avoiding seam zones, and exact inner-disk core germ identities (matching the balance
machinery in `OAI_SwarmSep_AsymTools4D` and `OAI_SwarmSep_BendBalance4D`):

1. **`attachSmoothAnnulus4D_exact`**: Generalizes `attachSmoothAnnulus4D` via
   `glueSmooth4DAlongSeamWithInner_injOn` for any inner collar radius `r_in ∈ (0, 1/2]` and closed
   obstacle `Z_avoid` disjoint from `range b_in.map`. Preserves the exact `range`/`openInt` bounds,
   upgrades global collar injectivity to `{(2/3) * r_in ≤ ‖p.1‖}`, restricts the outer annulus image,
   and gives exact `scale32` agreement on `{‖p.1‖ ≤ 1/2}` and local `discCoreMap4D` germ on `{‖u‖ < 1/2}`.
2. **`bendThinSubCap4D` & `torusBendCapThin4D_exact`**: Exact collar-injective version of
   `torusBendCapThin4D` preserving `SymTorusInvariant R_tube` AND separating the `sgn = ±1` torus
   necks via `0 < bendSgn pos * (torusThickInvPhi w) 1`, avoiding `bendThinSubCap4D C_A (!pos)` and
   any closed `Z_ext` avoiding `range (basisA j).map`.
3. **`archCapCore4D_exact`**: Exact collar-injective version of `archCapCore4D` via
   `glueCapsIntoPuncturedBase4D_exact` + `radZoom 42`, keeping `SymTorusInvariant R_tube`, global
   non-core injectivity outside the two arch holes `c 0, c 1`, `Z_ext`-free outer locus, and exact
   opposite-orientation `mobiusNeg` / `mobiusPos` core germs at `w₀ = ∓1/2` on `C_B`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Topology Manifold ContDiff

section ExactAnnulusAndHelpers

/-- Helper: `radZoom2D 42` pushes `{1/2 ≤ ‖u‖ ≤ 1}` into `{19/20 ≤ ‖·‖ ≤ 1}`. -/
lemma extSym_radZoom2D_42_ge {u : Euc2} (hlo : 1 / 2 ≤ ‖u‖) (hhi : ‖u‖ ≤ 1) :
    19 / 20 ≤ ‖radZoom2D 42 u‖ ∧ ‖radZoom2D 42 u‖ ≤ 1 := by
  have ha42 : (1 : ℝ) ≤ 42 := by norm_num
  have hle1 : ‖radZoom2D 42 u‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha42 u).mpr hhi
  have hu2_ge : (1 / 4 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith only [hlo]
  have hden : 0 < 1 + (42 - 1) * ‖u‖ ^ 2 := by nlinarith only [hu2_ge]
  have h1sub := radZoom2D_one_sub_norm_sq ha42 u
  have hfrac : (1 - ‖u‖ ^ 2) / (1 + (42 - 1) * ‖u‖ ^ 2) ≤ 39 / 400 := by
    rw [div_le_iff₀ hden]
    nlinarith only [hu2_ge]
  have hrz2 : (19 / 20 : ℝ) ^ 2 ≤ ‖radZoom2D 42 u‖ ^ 2 := by linarith only [h1sub, hfrac]
  exact ⟨by nlinarith only [hrz2, norm_nonneg (radZoom2D 42 u)], hle1⟩

/-- Helper: `SmoothCap4D.radZoom ha` agrees on `discCoreMap4D` with `discCoreMap4D C ∘ radZoom2D a`
near every `u : Euc2`. -/
lemma extSym_radZoom_coreMap_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {a : ℝ} (ha : 1 ≤ a) :
    discCoreMap4D (C.radZoom ha).disc = discCoreMap4D C.disc ∘ radZoom2D a := by
  funext u
  change C.disc.extMap (radZoom4D a (euc2ProdToEuc4 (u, 0))) =
    C.disc.extMap (euc2ProdToEuc4 (radZoom2D a u, 0))
  simp [radZoom4D, euc4ToEuc2Prod_euc2ProdToEuc4]

set_option maxHeartbeats 1200000 in
/-- **Universal Exact Collar-Injective Smooth Annulus Attachment (`attachSmoothAnnulus4D_exact`)**:
Upgrades `attachSmoothAnnulus4D` using `glueSmooth4DAlongSeamWithInner_injOn` for any inner
collar radius `r_in ∈ (0, 1/2]` and any closed obstacle `Z_avoid` avoiding `range b_in.map`. -/
theorem attachSmoothAnnulus4D_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_in b_out : FramedDiskBoundary M K}
    (D_in : SmoothCap4D b_in)
    {r_in : ℝ} (_hr_pos : 0 < r_in) (hr_le : r_in ≤ 1 / 2)
    (hDin_collar : ∀ p q : StandardHandle, r_in ≤ ‖(p.1 : Euc2)‖ →
      D_in.disc.framing p = D_in.disc.framing q → p = q)
    {U_out : Set Euc4} {F_out : Euc4 → M}
    (hUout_open : IsOpen U_out)
    (hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out)
    (hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out)
    (hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_in.map p)
    (hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_out.map p)
    (hDisj_in_out : Disjoint
      (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hOut_disj_K : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K)
    (hIn_disj_bout : Disjoint
      (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b_out.map))
    (hOut_open_disj_bout : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) (Set.range b_out.map))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bin : Set.range b_in.map ⊆ V_seam)
    (hVseam_K : Disjoint V_seam K)
    (hVseam_bout : Disjoint V_seam (Set.range b_out.map))
    (Z_avoid : Set M) (hZ_cl : IsClosed Z_avoid)
    (hZ_bin : Disjoint (Set.range b_in.map) Z_avoid) :
    ∃ D_out : SmoothCap4D b_out,
      Set.range D_out.disc.framing ⊆
        Set.range D_in.disc.framing ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ (V_seam \ Z_avoid) ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ (V_seam \ Z_avoid) ∧
      (∀ p q : StandardHandle, (2 / 3 : ℝ) * r_in ≤ ‖(p.1 : Euc2)‖ →
        D_out.disc.framing p = D_out.disc.framing q → p = q) ∧
      D_out.disc.framing '' {p : StandardHandle | (2 / 3 : ℝ) * r_in ≤ ‖(p.1 : Euc2)‖} ⊆
        (D_in.disc.framing '' {p : StandardHandle | r_in ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ (V_seam \ Z_avoid) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 / 2 →
        D_out.disc.framing p = D_in.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1, p.2.1))) ∧
      (∀ u : Euc2, ‖u‖ < 1 / 2 →
        discCoreMap4D D_out.disc =ᶠ[𝓝 u] fun x => discCoreMap4D D_in.disc ((3 / 2 : ℝ) • x)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨U_in, hUin_open, hUin_sub, hUin_bij⟩ := D_in.exists_open_bij_fderiv
  let K_inner : Set M := D_in.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 5 / 8}
  have hKinner_cl : IsClosed K_inner :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact.image D_in.disc.framing.continuous).isClosed
  let V_seam' : Set M := (V_seam \ K_inner) \ Z_avoid
  have hVseam'_open : IsOpen V_seam' := (hVseam_open.sdiff hKinner_cl).sdiff hZ_cl
  have hVseam'_sub : V_seam' ⊆ V_seam \ Z_avoid := fun _ hx => ⟨hx.1.1, hx.2⟩
  let K_in : Set Euc4 :=
    {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : Bornology.IsBounded K_in :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
          simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
        nlinarith only [hsq, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1,
          norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hFin_inj : Set.InjOn D_in.disc.extMap K_in := fun z₁ hz₁ z₂ hz₂ hEq => by
    let p₁ : StandardHandle := (⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz₁.2.1⟩,
      ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2.2⟩)
    let p₂ : StandardHandle := (⟨(euc4ToEuc2Prod z₂).1, mem_closedBall_zero_iff.mpr hz₂.2.1⟩,
      ⟨(euc4ToEuc2Prod z₂).2, mem_closedBall_zero_iff.mpr hz₂.2.2⟩)
    have hp₁ : handleToEuc4 p₁ = z₁ := euc2ProdToEuc4_euc4ToEuc2Prod z₁
    have hp₂ : handleToEuc4 p₂ = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
    rw [← hp₁, ← hp₂, D_in.disc.extMap_eq, D_in.disc.extMap_eq] at hEq
    rw [← hp₁, ← hp₂, hDin_collar p₁ p₂ hz₁.1 hEq]
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      D_in.disc.extMap z = F_out z := fun z hz1 hz2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz, D_in.disc.extMap_eq, D_in.disc.agrees_boundary p, hAgree_in p]
  have hDisj : Disjoint
      (D_in.disc.extMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    refine hDisj_in_out.mono_left ?_
    rintro _ ⟨z, ⟨hzK, hz1⟩, rfl⟩
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzK.2.2⟩)
    refine ⟨p, mem_ball_zero_iff.mpr hz1, ?_⟩
    rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)
  have hSeam_in_V' : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_seam' := by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz, hAgree_in p]
    refine ⟨⟨hVseam_bin ⟨p, rfl⟩, ?_⟩, fun hz => Set.disjoint_left.mp hZ_bin ⟨p, rfl⟩ hz⟩
    rintro ⟨q, hq, hqEq⟩
    exact Set.disjoint_left.mp D_in.open_disj_bdy
      ⟨q, mem_ball_zero_iff.mpr (by linarith only [show ‖(q.1 : Euc2)‖ ≤ 5 / 8 from hq]), hqEq⟩ ⟨p, rfl⟩
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, hUin_W, hW_sub, hF_cd, hF_bij, hF_in, hF_out, hF_V, hF_outer_img, hF_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := r_in) (ε₀ := 1 / 2) (ρ := 1)
      hr_le (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hVseam'_open hKin_cpt (fun z hz => hUin_sub ⟨hz.2.1, hz.2.2⟩)
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) Subset.rfl
      (by convert hOut_sub using 1; ext z; norm_num)
      hFout_cd hFout_bij (by convert hFout_inj using 1; ext z; norm_num)
      D_in.disc.contMDiff_extMap.contMDiffOn hUin_bij hFin_inj hAgree
      (by convert hDisj using 1; ext z; norm_num) hSeam_in_V'
  have hW_full : {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ W := fun w hw => by
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · exact hUin_W w (hUin_sub ⟨by linarith only [h1, hδ0], hw.2⟩) h1
    · by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact hW_sub (Or.inl ⟨by linarith only [not_le.mp h1, hδ8, hr_le], h2, hw.2⟩)
      · exact hW_sub (Or.inr ⟨by linarith only [not_le.mp h2], by linarith only [hw.1], hw.2⟩)
  have hF_inj' : Set.InjOn F_glue {w : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
      ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
    refine hF_inj.mono fun w hw => ?_
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
    · exact Or.inl ⟨hw.1, h1, hw.2.2⟩
    · exact Or.inr ⟨le_of_not_ge h1, by linarith only [hw.2.1], hw.2.2⟩
  let scale32 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((3 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let scale23 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((2 / 3 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hsc32_cd : ContDiff ℝ ∞ scale32 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (3 / 2 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc23_cd : ContDiff ℝ ∞ scale23 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (2 / 3 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc_inv : ∀ z : Euc4, scale23 (scale32 z) = z := fun z => by
    unfold scale23 scale32
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc32_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ scale32 z) := fun z => by
    have hfd : (fderiv ℝ scale23 (scale32 z)).comp (fderiv ℝ scale32 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hsc23_cd.differentiable (by simp) _) (hsc32_cd.differentiable (by simp) _),
        show scale23 ∘ scale32 = id from funext hsc_inv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ scale32 z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let F_cap : Euc4 → M := F_glue ∘ scale32
  let U_cap : Set Euc4 := scale32 ⁻¹' W
  have hUcap_open : IsOpen U_cap := hW_open.preimage hsc32_cd.continuous
  have hUcap_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_cap := fun z hz =>
    hW_full ⟨by
      dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith only [hz.1],
      by dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2⟩
  have hFcap_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap U_cap :=
    hF_cd.comp hsc32_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFcap_bij : ∀ z ∈ U_cap, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap z) ∘ F_cap) z) := fun z hz => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) (scale32 z) := by
      have hcd := hF_cd.contMDiffAt (hW_open.mem_nhds hz)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_glue (scale32 z))) (F_glue (scale32 z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hcd)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ scale32 z := (hsc32_cd.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) ∘ scale32) z)
    rw [fderiv_comp z h1 h2]
    exact (hF_bij (scale32 z) hz).comp (hsc32_bij z)
  have hFcap_img : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ Set.range D_in.disc.framing ∪
        (F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∪ V_seam' := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; left
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith only [h1, hδ0])⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      exact ⟨p, by rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod w)⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv)
      · push Not at h2
        left; right
        rcases hF_outer_img w h2.le (by linarith only [hwn, hu]) hwv with ⟨w', hw', hEq⟩
        exact ⟨w', ⟨hw'.1, by linarith only [hw'.2.1], hw'.2.2⟩, hEq⟩
  have hFcap_outer_ann : ∀ p : StandardHandle, (2 / 3 : ℝ) * r_in ≤ ‖(p.1 : Euc2)‖ →
      F_cap (handleToEuc4 p) ∈
        (D_in.disc.framing '' {q : StandardHandle | r_in ≤ ‖(q.1 : Euc2)‖ ∧ ‖(q.1 : Euc2)‖ < 1}) ∪
          (F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∪ V_seam' := fun p hp => by
    let w := scale32 (handleToEuc4 p)
    have hpu : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hpv : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(p.1 : Euc2)‖ := by
      dsimp only [w, scale32, handleToEuc4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      dsimp only [w, scale32, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hpv
    have hw_W : w ∈ W := hUcap_sub
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hpu,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hpv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap (handleToEuc4 p) = F_glue w from rfl, hF_in w hw_W h1]
      left; left
      let q : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith only [h1, hδ0])⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      exact ⟨q, ⟨by linarith only [hwn, hp], by linarith only [h1, hδ0]⟩,
        by rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod w)⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv)
      · push Not at h2
        left; right
        rcases hF_outer_img w h2.le (by linarith only [hwn, hpu]) hwv with ⟨w', hw', hEq⟩
        exact ⟨w', ⟨hw'.1, by linarith only [hw'.2.1], hw'.2.2⟩, hEq⟩
  have hFcap_open : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 3 / 2 ∧
          ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∪ V_seam' := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu.le, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; left
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith only [h1, hδ0])⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      exact ⟨p, mem_ball_zero_iff.mpr (by linarith only [h1, hδ0]),
        by rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod w)⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv)
      · push Not at h2
        left; right
        rcases hF_outer_img w h2.le (by linarith only [hwn, hu]) hwv with ⟨w', hw', hEq⟩
        have hw'_lt : ‖(euc4ToEuc2Prod w').1‖ < 3 / 2 := by
          by_contra hge; push Not at hge
          have hw'32 : ‖(euc4ToEuc2Prod w').1‖ = 3 / 2 := le_antisymm (by linarith only [hw'.2.1]) hge
          have hw'_W : w' ∈ W := hW_full ⟨hw'32.le, hw'.2.2⟩
          have hFw' : F_glue w' = F_out w' := hF_out w' hw'_W (by linarith only [hw'32])
          have hwEq : w' = w := hF_inj' ⟨by linarith only [hw'.1, hr_le], hw'32.le, hw'.2.2⟩
            ⟨by linarith only [h2, hr_le], by linarith only [hwn, hu], hwv⟩ (hFw'.trans hEq)
          rw [hwEq] at hw'32; linarith only [hw'32, hwn, hu]
        exact ⟨w', ⟨hw'.1, hw'_lt, hw'.2.2⟩, hEq⟩
  have hFcap_bdy : ∀ p : attachingRegion, F_cap (handleToEuc4 p.1) = b_out.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hw_W : scale32 (handleToEuc4 p.1) ∈ W := hUcap_sub
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1.le,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp2⟩
    have hw_norm : ‖(euc4ToEuc2Prod (scale32 (handleToEuc4 p.1))).1‖ = 3 / 2 := by
      simp only [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one]
    change F_glue (scale32 (handleToEuc4 p.1)) = b_out.map p
    rw [hF_out _ hw_W (by linarith only [hw_norm])]
    simpa [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hAgree_out p
  have hUcap_handle : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U_cap := by
    rintro _ ⟨p, -, rfl⟩
    exact hUcap_sub ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
      by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨E_glob, hE_cd, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hUcap_open hUcap_handle hFcap_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_cap (handleToEuc4 p)) ∘ F_cap) := by
      rw [hE_eq p]
      exact (hE_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]
    exact hFcap_bij (handleToEuc4 p) (hUcap_handle ⟨p, mem_univ p, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      hcd.hasStrictFDerivAt (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  let discOut : CInfFramedDisc b_out :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_cd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun p => (hE_eq p.1).trans (hFcap_bdy p)
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hyK
        change E_glob (handleToEuc4 p) ∈ K at hyK
        rw [hE_eq p] at hyK
        rcases hFcap_img (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
          with (hIn | hOut) | hV
        · exact Set.disjoint_left.mp D_in.disc.disjoint_K hIn hyK
        · exact Set.disjoint_left.mp hOut_disj_K hOut hyK
        · exact Set.disjoint_left.mp hVseam_K hV.1.1 hyK }
  have hopen_disj : Disjoint (discOut.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_out.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hqb
    change E_glob (handleToEuc4 p) ∈ Set.range b_out.map at hqb
    rw [hE_eq p] at hqb
    rcases hFcap_open (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      with (hIn | hOut) | hV
    · exact Set.disjoint_left.mp hIn_disj_bout hIn hqb
    · exact Set.disjoint_left.mp hOut_open_disj_bout hOut hqb
    · exact Set.disjoint_left.mp hVseam_bout hV.1.1 hqb
  have hInner_eq : ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 / 2 →
      E_glob (handleToEuc4 p) = D_in.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1, p.2.1)) := fun p hp => by
    rw [hE_eq p]
    have hwn : ‖(euc4ToEuc2Prod (scale32 (handleToEuc4 p))).1‖ ≤ 1 - δ := by
      simp only [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith only [hp, hδ8]
    have hw_W : scale32 (handleToEuc4 p) ∈ W := hUcap_handle ⟨p, mem_univ p, rfl⟩
    change F_glue (scale32 (handleToEuc4 p)) = _
    rw [hF_in _ hw_W hwn]
    simp [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨⟨discOut, hE_bij, hopen_disj⟩, ?_, ?_, ?_, ?_, hInner_eq, ?_⟩
  · rintro _ ⟨p, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    rcases hFcap_img (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (hVseam'_sub h3)
  · rintro _ ⟨p, hp, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    rcases hFcap_open (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (hVseam'_sub h3)
  · intro p q hp hEq
    change E_glob (handleToEuc4 p) = E_glob (handleToEuc4 q) at hEq
    by_cases hq : (2 / 3 : ℝ) * r_in ≤ ‖(q.1 : Euc2)‖
    · rw [hE_eq p, hE_eq q] at hEq
      have hsc_mem : ∀ s : StandardHandle, (2 / 3 : ℝ) * r_in ≤ ‖(s.1 : Euc2)‖ →
          scale32 (handleToEuc4 s) ∈ {w : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
            ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := fun s hs => by
        simp only [mem_ofPred_eq, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        exact ⟨by linarith only [hs], by linarith only [mem_closedBall_zero_iff.mp s.1.2],
          mem_closedBall_zero_iff.mp s.2.2⟩
      have hw := hF_inj' (hsc_mem p hp) (hsc_mem q hq) hEq
      have hz := congrArg scale23 hw
      rw [hsc_inv, hsc_inv] at hz
      exact isEmbedding_handleToEuc4.injective hz
    · exfalso; push Not at hq
      have hq_le12 : ‖(q.1 : Euc2)‖ ≤ 1 / 2 := by linarith only [hq, hr_le]
      have hq_norm : ‖(3 / 2 : ℝ) • q.1.1‖ < r_in := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        linarith only [hq]
      let q' : StandardHandle :=
        (⟨(3 / 2 : ℝ) • q.1.1, mem_closedBall_zero_iff.mpr (by linarith only [hq_norm, hr_le])⟩, q.2)
      have hDq : E_glob (handleToEuc4 q) = D_in.disc.framing q' :=
        (hInner_eq q hq_le12).trans (D_in.disc.extMap_eq q')
      rw [hE_eq p, hDq] at hEq
      rcases hFcap_outer_ann p hp with (⟨s, hs, hsEq⟩ | hOut) | hV
      · have hsq := hDin_collar s q' hs.1 (hsEq.trans hEq)
        have hsn : ‖(s.1 : Euc2)‖ = ‖(q'.1 : Euc2)‖ := congrArg (fun x : StandardHandle => ‖(x.1 : Euc2)‖) hsq
        linarith only [hs.1, hsn, hq_norm]
      · exact Set.disjoint_left.mp hDisj_in_out
          ⟨q', mem_ball_zero_iff.mpr (by linarith only [hq_norm, hr_le]), hEq.symm⟩ hOut
      · exact hV.1.2 ⟨q', by change ‖(3 / 2 : ℝ) • q.1.1‖ ≤ 5 / 8; linarith only [hq_norm, hr_le], hEq.symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    rcases hFcap_outer_ann p hp with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (hVseam'_sub h3)
  · intro u hu
    let z₀ : Euc4 := euc2ProdToEuc4 (u, 0)
    have hz₀_h : z₀ ∈ handleToEuc4 '' (Set.univ : Set StandardHandle) :=
      ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith only [hu])⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_univ _, rfl⟩
    let O : Set Euc4 := scale32 ⁻¹' (U_in ∩ {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - δ})
    have hO_open : IsOpen O :=
      (hUin_open.inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)).preimage
        hsc32_cd.continuous
    have hz₀_O : z₀ ∈ O := by
      refine ⟨hUin_sub ⟨?_, ?_⟩, ?_⟩
      · simp only [scale32, z₀, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hu]
      · simp [scale32, z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
      · simp only [mem_ofPred_eq, scale32, z₀, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hu, hδ8]
    have hev4 : E_glob =ᶠ[𝓝 z₀] fun w => D_in.disc.extMap (scale32 w) := by
      filter_upwards [hE_ev z₀ hz₀_h, hO_open.mem_nhds hz₀_O] with w hwE hwO
      rw [hwE]; exact hF_in (scale32 w) (hUin_W _ hwO.1 hwO.2.le) hwO.2.le
    have hcont0 : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    exact (hcont0.continuousAt.tendsto.eventually hev4).mono fun x hx => by
      change E_glob (euc2ProdToEuc4 (x, 0)) = D_in.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • x, 0))
      simpa [scale32, euc4ToEuc2Prod_euc2ProdToEuc4] using hx

/-- Thinned parallel sub-cap `C_A.subCapW0` of radius `bendRho * symCs` centered at
`w₀ = -(bendSgn pos * 1/2)`. -/
lemma extSym_bendThinRho_pos : 0 < bendRho * symCs := mul_pos bendRho_pos symCs_pos

lemma extSym_bendThinRho_le16 : bendRho * symCs ≤ 1 / 16 := by
  nlinarith only [bendRho_pos, bendRho_le_eighth, symCs_pos, symCs_le]

lemma extSym_bendThin_arp_pos : |-(1 / 2 : ℝ)| + bendRho * symCs ≤ 1 := by
  rw [abs_neg, abs_of_pos (by norm_num)]; linarith only [extSym_bendThinRho_le16]

lemma extSym_bendThin_arp_neg : |(1 / 2 : ℝ)| + bendRho * symCs ≤ 1 := by
  rw [abs_of_pos (by norm_num)]; linarith only [extSym_bendThinRho_le16]

def bendThinSubBdy4D {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) (pos : Bool) : FramedDiskBoundary M K :=
  if pos then (b.subDiscW0 extSym_bendThinRho_pos extSym_bendThin_arp_pos).flipV0
  else b.subDiscW0 extSym_bendThinRho_pos extSym_bendThin_arp_neg

def bendThinSubCap4D {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (pos : Bool) :
    SmoothCap4D (bendThinSubBdy4D b pos) :=
  match pos with
  | true => (C.subCapW0 extSym_bendThinRho_pos extSym_bendThin_arp_pos).flipV0
  | false => C.subCapW0 extSym_bendThinRho_pos extSym_bendThin_arp_neg

lemma bendThinSubCap4D_framing_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (pos : Bool) (p : StandardHandle) :
    ∃ v : ClosedD2,
      (bendThinSubCap4D C pos).disc.framing p = C.disc.framing (p.1, v) ∧
      (v : Euc2) 0 = -(bendSgn pos * (1 / 2 : ℝ)) - bendSgn pos * (bendRho * symCs * (p.2 : Euc2) 0) ∧
      (v : Euc2) 1 = bendRho * symCs * (p.2 : Euc2) 1 ∧
      (if pos then (v : Euc2) 0 ≤ -(7 / 16 : ℝ) else (7 / 16 : ℝ) ≤ (v : Euc2) 0) := by
  have hv0 : |(p.2 : Euc2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hbr := extSym_bendThinRho_pos
  have hbr16 := extSym_bendThinRho_le16
  have hv_bd : |bendRho * symCs * (p.2 : Euc2) 0| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hbr]
    nlinarith only [hbr, hbr16, hv0, abs_nonneg ((p.2 : Euc2) 0)]
  cases pos
  · let v : ClosedD2 := ⟨WithLp.toLp 2 ![(1 / 2 : ℝ) + bendRho * symCs * p.2.1 0, bendRho * symCs * p.2.1 1], by
      rw [mem_closedBall_zero_iff]
      have hsp : (WithLp.toLp 2 ![(1 / 2 : ℝ) + bendRho * symCs * p.2.1 0, bendRho * symCs * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![1 / 2, 0] + (bendRho * symCs) • p.2.1 := by
        ext i; fin_cases i <;> simp
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2) + (bendRho * symCs) • p.2.1‖
          ≤ ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2)‖ + ‖(bendRho * symCs) • p.2.1‖ := norm_add_le _ _
        _ = 1 / 2 + bendRho * symCs * ‖p.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2)‖ = 1 / 2 := by
              have hsq : ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
                rw [euc2_norm_sq_expand]; simp
              nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![1 / 2, 0] : Euc2)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hbr]
        _ ≤ 1 := by nlinarith only [hbr, hbr16, mem_closedBall_zero_iff.mp p.2.2]⟩
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · change C.disc.framing (p.1, _) = C.disc.framing (p.1, v); congr 1
    · simp [v, bendSgn]
    · simp [v]
    · simp only [Bool.false_eq_true, ↓reduceIte, v, Matrix.cons_val_zero]
      linarith only [(abs_le.mp hv_bd).1]
  · let v : ClosedD2 := ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ) + bendRho * symCs * (-p.2.1 0), bendRho * symCs * p.2.1 1], by
      rw [mem_closedBall_zero_iff]
      have hsp : (WithLp.toLp 2 ![-(1 / 2 : ℝ) + bendRho * symCs * (-p.2.1 0), bendRho * symCs * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![-(1 / 2), 0] + (bendRho * symCs) • flipV0_2D p.2.1 := by
        ext i; fin_cases i <;> simp [flipV0_2D]
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2) + (bendRho * symCs) • flipV0_2D p.2.1‖
          ≤ ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ + ‖(bendRho * symCs) • flipV0_2D p.2.1‖ := norm_add_le _ _
        _ = 1 / 2 + bendRho * symCs * ‖p.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ = 1 / 2 := by
              have hsq : ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
                rw [euc2_norm_sq_expand]; simp
              nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hbr, norm_flipV0_2D]
        _ ≤ 1 := by nlinarith only [hbr, hbr16, mem_closedBall_zero_iff.mp p.2.2]⟩
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · change C.disc.framing (p.1, _) = C.disc.framing (p.1, v); congr 1
    · simp [v, bendSgn]; ring
    · simp [v]
    · simp only [↓reduceIte, v, Matrix.cons_val_zero]
      linarith only [(abs_le.mp hv_bd).1]

lemma bendThinSubCap4D_collar_props
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hcol : ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p = C.disc.framing q → p = q)
    (pos : Bool) :
    (∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      (bendThinSubCap4D C pos).disc.framing p = (bendThinSubCap4D C pos).disc.framing q → p = q) ∧
    Disjoint ((bendThinSubCap4D C pos).disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖})
      (Set.range (bendThinSubCap4D C (!pos)).disc.framing) := by
  constructor
  · intro p q hp hEq
    obtain ⟨vp, hvp_eq, hvp0, hvp1, _⟩ := bendThinSubCap4D_framing_eq C pos p
    obtain ⟨vq, hvq_eq, hvq0, hvq1, _⟩ := bendThinSubCap4D_framing_eq C pos q
    rw [hvp_eq, hvq_eq] at hEq
    have h1 := hcol (p.1, vp) (q.1, vq) hp hEq
    have hu : p.1 = q.1 := (Prod.mk.inj h1).1
    have hveq : vp = vq := (Prod.mk.inj h1).2
    have hv : p.2 = q.2 := by
      apply Subtype.ext; ext i; fin_cases i
      · have h0 : (vp : Euc2) 0 = (vq : Euc2) 0 := by rw [hveq]
        rw [hvp0, hvq0] at h0
        have hmul : bendRho * symCs * p.2.1 0 = bendRho * symCs * q.2.1 0 := by
          cases pos <;> simp only [bendSgn, Bool.false_eq_true, ↓reduceIte] at h0 <;> linarith only [h0]
        exact mul_left_cancel₀ extSym_bendThinRho_pos.ne' hmul
      · have h1' : (vp : Euc2) 1 = (vq : Euc2) 1 := by rw [hveq]
        rw [hvp1, hvq1] at h1'
        exact mul_left_cancel₀ extSym_bendThinRho_pos.ne' h1'
    exact Prod.ext hu hv
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hqEq⟩
    obtain ⟨vp, hvp_eq, _, _, hvp_bd⟩ := bendThinSubCap4D_framing_eq C pos p
    obtain ⟨vq, hvq_eq, _, _, hvq_bd⟩ := bendThinSubCap4D_framing_eq C (!pos) q
    rw [hvp_eq, hvq_eq] at hqEq
    have hv_eq : vp = vq := congrArg Prod.snd (hcol (p.1, vp) (q.1, vq) hp hqEq.symm)
    rw [hv_eq] at hvp_bd
    cases pos <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvp_bd hvq_bd <;>
      linarith only [hvp_bd, hvq_bd]

lemma bendThinSubCap4D_coreMap_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (pos : Bool) (x : Euc2) :
    discCoreMap4D (bendThinSubCap4D C pos).disc x =
      C.disc.extMap (euc2ProdToEuc4 (x, WithLp.toLp 2 ![-(bendSgn pos * (1 / 2 : ℝ)), 0])) := by
  cases pos
  · change C.disc.extMap _ = _
    congr 1; simp [bendSgn, euc4ToEuc2Prod_euc2ProdToEuc4]
  · change C.disc.extMap _ = _
    congr 1; simp [flipV0_4D, flipV0_2D, bendSgn, euc4ToEuc2Prod_euc2ProdToEuc4]

end ExactAnnulusAndHelpers

section TorusBendCapThinExact

set_option maxHeartbeats 1600000 in
/-- **Exact Collar-Injective Thinned Bent `basisA` Cap (`torusBendCapThin4D_exact`)**:
Upgrades `torusBendCapThin4D` via `attachSmoothAnnulus4D_exact`, keeping `SymTorusInvariant R_tube`
AND adding:
- global collar injectivity on `{1/3 ≤ ‖p.1‖}`,
- `0 < bendSgn pos * (torusThickInvPhi w) 1` channel separation between `pos = false` and `pos = true`,
- collar disjointness from `bendThinSubCap4D C_A (!pos)` and seam disjointness from `Z_ext`,
- exact inner-disk core germ `C_A.disc.extMap ((3/2) • x, (-(bendSgn pos * 1/2), 0))` on `{‖u‖ < 1/2}`! -/
theorem torusBendCapThin4D_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_A : SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCA_collar : ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      C_A.disc.framing p = C_A.disc.framing q → p = q)
    (pos : Bool)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 512)
    (b_out : FramedDiskBoundary M K)
    (hb_out : ∀ p : attachingRegion,
      b_out.map p = S.torusMap j (torusThickMap p.1.1.1 (chordS1 (bendSgn pos * (1 / 2))) (symCs • p.1.2.1)))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_basisA : Set.range (S.toThickened.basisA j).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_bA : Disjoint (Set.range (bendThinSubBdy4D (S.toThickened.basisA j) pos).map) Z_ext) :
    ∃ D : SmoothCap4D b_out,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪
          C_A.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_A.symBand ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvPhi w) 0 < 7 / 8 ∧ -(1 / 16 : ℝ) < (torusThickInvV w) 0 ∧
          0 < bendSgn pos * (torusThickInvPhi w) 1})) ∪
        C_A.symBandOpen ∧
      (∀ p q : StandardHandle, 1 / 3 ≤ ‖(p.1 : Euc2)‖ → D.disc.framing p = D.disc.framing q → p = q) ∧
      D.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvPhi w) 0 ≤ 7 / 8 ∧ -(1 / 16 : ℝ) < (torusThickInvV w) 0 ∧
          0 < bendSgn pos * (torusThickInvPhi w) 1})) ∪
        ((bendThinSubCap4D C_A pos).disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) ∧
      D.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
        (S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 | -(1 / 16 : ℝ) < (torusThickInvV w) 0})) ∪
        (V_amb \ Z_ext) ∪
        ((bendThinSubCap4D C_A pos).disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖})
        (Set.range (bendThinSubCap4D C_A (!pos)).disc.framing) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 / 3 →
        D.disc.framing p ∈ Set.range (bendThinSubCap4D C_A pos).disc.framing) ∧
      (∀ u : Euc2, ‖u‖ < 1 / 2 →
        discCoreMap4D D.disc =ᶠ[𝓝 u] fun x =>
          C_A.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • x, WithLp.toLp 2 ![-(bendSgn pos * (1 / 2 : ℝ)), 0]))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let sgn : ℝ := bendSgn pos
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases pos <;> simp [sgn, bendSgn]
  have hρ_pos : 0 < bendRho * symCs := extSym_bendThinRho_pos
  have hρ_le16 : bendRho * symCs ≤ 1 / 16 := extSym_bendThinRho_le16
  have hαρ_pos : |-(1 / 2 : ℝ)| + bendRho * symCs ≤ 1 := extSym_bendThin_arp_pos
  have hαρ_neg : |(1 / 2 : ℝ)| + bendRho * symCs ≤ 1 := extSym_bendThin_arp_neg
  let b_in : FramedDiskBoundary M K := bendThinSubBdy4D (S.toThickened.basisA j) pos
  let D_in : SmoothCap4D b_in := bendThinSubCap4D C_A pos
  let D_opp := bendThinSubCap4D C_A (!pos)
  have hDin_col_props := bendThinSubCap4D_collar_props C_A hCA_collar pos
  have hDin_range : Set.range D_in.disc.framing ⊆ C_A.symBand := by
    cases pos
    · exact C_A.range_subCapW0_subset_symBand _ _ (by norm_num) hρ_le16
    · exact (SmoothCap4D.range_flipV0 _).trans_subset (C_A.range_subCapW0_subset_symBand _ _ (by norm_num) hρ_le16)
  have hDin_open : D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ C_A.symBandOpen := by
    cases pos
    · exact C_A.openInt_subCapW0_subset_symBandOpen _ _ (by norm_num) hρ_le16
    · exact (SmoothCap4D.openInt_flipV0 _).trans_subset (C_A.openInt_subCapW0_subset_symBandOpen _ _ (by norm_num) hρ_le16)
  have hbin_sub_bA : Set.range b_in.map ⊆ Set.range (S.toThickened.basisA j).map := by
    rintro _ ⟨p, rfl⟩; cases pos <;> exact ⟨_, rfl⟩
  have hb_in_eq : ∀ p : attachingRegion,
      b_in.map p = (S.toThickened.basisA j).map
        (if sgn = 1 then subDiscW0AttachingCoord hρ_pos hαρ_pos (flipV0Attaching p)
         else subDiscW0AttachingCoord hρ_pos hαρ_neg p) := fun p => by
    cases pos
    · simp only [b_in, bendThinSubBdy4D, Bool.false_eq_true, ↓reduceIte, sgn, bendSgn,
        show (-1 : ℝ) ≠ 1 by norm_num, FramedDiskBoundary.subDiscW0, Function.comp_apply]
    · simp only [b_in, bendThinSubBdy4D, ↓reduceIte, sgn, bendSgn,
        FramedDiskBoundary.flipV0, FramedDiskBoundary.subDiscW0, Function.comp_apply]
  -- Every point of `torusBendNeck4D sgn (scaleV4D symCs z)` satisfies `SymTorusInvariant R_tube`!
  have hneck_inv : ∀ {z : Euc4}, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ symCs → SymTorusInvariant R_tube (torusBendNeck4D sgn z) := by
    intro z hu1 hu2 hv
    obtain ⟨hmem, hopen, hv0_ge, hv1_le, hφ1_gt, hv0_φ⟩ := torusBendNeck4D_thin_bounds hsgn hu1 hu2 hv
    refine ⟨hopen, fun _ => lt_of_le_of_lt hv1_le (by linarith only [symCs_le]), ?_,
      fun _ => by linarith only [hv0_ge, symCs_le],
      fun h => absurd h.2.2 (not_le.mpr hφ1_gt),
      fun h => hv0_φ h.2.2⟩
    rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
    have hq_abs0 : |(euc4ToEuc2Prod q).1 0| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [h, hq1, hR_le]
    have hq_abs1 : |(euc4ToEuc2Prod q).1 1| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [h, hq1, hR_le]
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hφ_eq : torusThickInvPhi (torusBendNeck4D sgn z) = rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0 := by
      rw [← hEq]; exact hinv_q.2.1
    rw [hφ_eq] at hφ1_gt
    have hsin_le : |(rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0) 1| ≤ R_tube / 3 := by
      change |Real.sin ((euc4ToEuc2Prod q).1 1) * 1 + Real.cos ((euc4ToEuc2Prod q).1 1) * 0| ≤ R_tube / 3
      rw [mul_one, mul_zero, add_zero]
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      exact Real.abs_sin_le_abs.trans (h.trans hq1)
    linarith only [hφ1_gt, hsin_le, hR_le]
  -- Define the open seam zone `W_seam` inside `W_tor` containing `b_in` and satisfying `SymTorusInvariant`!
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvPhi w) 0 < 7 / 8 ∧
      -(1 / 16 : ℝ) < (torusThickInvV w) 0 ∧ 0 < sgn * (torusThickInvPhi w) 1}
  have hWseam_open : IsOpen W_seam := by
    have hφ0 : ContinuousOn (fun w => (torusThickInvPhi w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hφ1 : ContinuousOn (fun w => sgn * (torusThickInvPhi w) 1) torusThickOpenDom :=
      continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn)
    have hEq : W_seam = W_tor ∩ {w | SymTorusInvariant R_tube w} ∩
        (torusThickOpenDom ∩ {w | (torusThickInvPhi w) 0 < 7 / 8}) ∩
        (torusThickOpenDom ∩ {w | -(1 / 16 : ℝ) < (torusThickInvV w) 0}) ∩
        (torusThickOpenDom ∩ {w | 0 < sgn * (torusThickInvPhi w) 1}) := by
      ext w; simp only [W_seam, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hW, hS, h1, h2, h3⟩ => ⟨⟨⟨⟨hW, hS⟩, hS.1, h1⟩, hS.1, h2⟩, hS.1, h3⟩,
        fun ⟨⟨⟨⟨hW, hS⟩, _, h1⟩, _, h2⟩, _, h3⟩ => ⟨hW, hS, h1, h2, h3⟩⟩
    rw [hEq]
    exact (((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hφ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)).inter
      (hφ1.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  -- Build the annulus map `F_out z = S.torusMap j (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z)))`!
  let F_out : Euc4 → M := fun z => S.torusMap j (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z)))
  let U_out : Set Euc4 :=
    {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} ∩
      (fun z => scaleV4D symCs (radShiftHalf4D z)) ⁻¹'
        (torusBendImmDom ∩ torusBendNeck4D sgn ⁻¹' (S.torusOpenDom j))
  have hsc_cd : ContDiff ℝ ∞ (scaleV4D symCs) :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (euc4SndCLM.contDiff.const_smul symCs))
  have hsr_cd : ContDiffOn ℝ ∞ (fun z => scaleV4D symCs (radShiftHalf4D z))
      {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} :=
    hsc_cd.comp_contDiffOn contDiffOn_radShiftHalf4D
  have hUout_open : IsOpen U_out := by
    have h1 : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have h2 : IsOpen (torusBendImmDom ∩ torusBendNeck4D sgn ⁻¹' (S.torusOpenDom j)) :=
      ((contDiffOn_torusBendNeck4D sgn).continuousOn.mono inter_subset_left).isOpen_inter_preimage
        isOpen_torusBendImmDom (S.isOpen_torusOpenDom j)
    exact hsr_cd.continuousOn.isOpen_inter_preimage h1 h2
  have hAnn_map : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 / 2 ≤ ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).1‖ ∧
      ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).2‖ ≤ symCs := fun {z} h1 h2 hv => by
    have hgt : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [h1]
    have hfst : (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).1 = (euc4ToEuc2Prod (radShiftHalf4D z)).1 := by
      unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).2 = symCs • (euc4ToEuc2Prod z).2 := by
      unfold scaleV4D radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨by rw [hfst, radShiftHalf4D_norm hgt]; linarith only [h1],
      by rw [hfst, radShiftHalf4D_norm hgt]; linarith only [h2],
      by rw [hsnd, norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, hv]⟩
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨hz1, hz2, hzv⟩ => by
    have ha := hAnn_map hz1 hz2 hzv
    have hv1 : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).2‖ ≤ 1 :=
      ha.2.2.trans (symCs_le.trans (by norm_num))
    exact ⟨show 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ by linarith only [hz1],
      torusBendAnnulus_subset_immDom ⟨ha.1, ha.2.1, hv1⟩,
      S.torus_subset_dom j (torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1 hv1)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have h1 : ContDiffOn ℝ ∞ (fun z => torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z))) U_out :=
      ((contDiffOn_torusBendNeck4D sgn).mono inter_subset_left).comp
        (hsr_cd.mono inter_subset_left) (fun _ hz => hz.2.1)
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn (fun _ hz => hz.2.2)
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ radShiftHalf4D z :=
      (contDiffOn_radShiftHalf4D.contDiffAt ((isOpen_lt continuous_const
        (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hz.1)).differentiableAt (by simp)
    have hdsc : DifferentiableAt ℝ (scaleV4D symCs) (radShiftHalf4D z) :=
      (hsc_cd.differentiable (by simp)) _
    have hd2 : DifferentiableAt ℝ (torusBendNeck4D sgn) (scaleV4D symCs (radShiftHalf4D z)) :=
      (((contDiffOn_torusBendNeck4D sgn).mono inter_subset_left).contDiffAt
        (isOpen_torusBendImmDom.mem_nhds hz.2.1)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j)
        (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z))) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp
        (hch.comp (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z))) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusBendNeck4D sgn) ∘
      scaleV4D symCs) ∘ radShiftHalf4D) z)
    rw [fderiv_comp z ((hd3.comp _ hd2).comp _ hdsc) hd1,
      fderiv_comp (radShiftHalf4D z) (hd3.comp _ hd2) hdsc,
      fderiv_comp (scaleV4D symCs (radShiftHalf4D z)) hd3 hd2]
    exact (((S.bij_fderiv_torusMap j _ hz.2.2).comp
      (torusBendNeck4D_bijective_fderiv hsgn hz.2.1.1 hz.2.1.2.1 hz.2.1.2.2)).comp
      (scaleV4D_bijective_fderiv symCs_pos.ne' _)).comp
      (radShiftHalf4D_bijective_fderiv hz.1)
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have ha1 := hAnn_map hz₁.1 hz₁.2.1 hz₁.2.2
    have ha2 := hAnn_map hz₂.1 hz₂.2.1 hz₂.2.2
    have htor := htor_injW
      (htor_sub_W (torusBendNeck4D_mem_torus hsgn ha1.1 ha1.2.1 (ha1.2.2.trans (symCs_le.trans (by norm_num)))))
      (htor_sub_W (torusBendNeck4D_mem_torus hsgn ha2.1 ha2.2.1 (ha2.2.2.trans (symCs_le.trans (by norm_num))))) hEq
    have hsc := torusBendNeck4D_injOn hsgn
      ⟨ha1.1, ha1.2.1, ha1.2.2.trans (symCs_le.trans (by norm_num))⟩
      ⟨ha2.1, ha2.2.1, ha2.2.2.trans (symCs_le.trans (by norm_num))⟩ htor
    have hrad : radShiftHalf4D z₁ = radShiftHalf4D z₂ := by
      have h := congrArg (scaleV4D symCs⁻¹) hsc
      simpa [scaleV4D_leftInv symCs_pos.ne'] using h
    have h := congrArg radShiftHalfInv4D hrad
    rwa [radShiftHalf4D_leftInv (by linarith only [hz₁.1]),
      radShiftHalf4D_leftInv (by linarith only [hz₂.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_in.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hrad_eq : scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)) =
        euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, symCs • p.1.2.1) := by
      unfold scaleV4D radShiftHalf4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp1]
      congr 1; apply Prod.ext
      · rw [show 1 - (2 * (1 : ℝ))⁻¹ = 1 / 2 by norm_num]
      · rfl
    have hnorm : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).1‖ = 1 / 2 := by
      rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
    have hv_le : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2‖ ≤ 1 := by
      rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]
      nlinarith only [symCs_pos, symCs_le, hp2]
    dsimp only [F_out]
    rw [hb_in_eq p]
    rcases hsgn with hs | hs
    · rw [hs]; simp only [↓reduceIte]; rw [S.basisA_eq j]
      congr 1
      rw [torusBendNeck4D_inner_seam_pos hnorm hv_le]
      congr 1; apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; change (2 : ℝ) • _ = p.1.1.1
        rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
      · apply Subtype.ext; ext i; fin_cases i
        · change -(1 / 2 : ℝ) + bendRho * (-(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2 0) =
              -(1 / 2 : ℝ) + bendRho * symCs * (-(p.1.2.1 0))
          rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; simp [PiLp.smul_apply]; ring
        · change bendRho * (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2 1 =
              bendRho * symCs * p.1.2.1 1
          rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; simp [PiLp.smul_apply]; ring
    · rw [hs, ite_eq_right (by norm_num), S.basisA_eq j]
      congr 1
      rw [torusBendNeck4D_inner_seam_neg hnorm hv_le]
      congr 1; apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; change (2 : ℝ) • _ = p.1.1.1
        rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
      · apply Subtype.ext; ext i; fin_cases i
        · change (1 / 2 : ℝ) + bendRho * (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2 0 =
              (1 / 2 : ℝ) + bendRho * symCs * p.1.2.1 0
          rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; simp [PiLp.smul_apply]; ring
        · change bendRho * (euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).2 1 =
              bendRho * symCs * p.1.2.1 1
          rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; simp [PiLp.smul_apply]; ring
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_out.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad1 : radShiftHalf4D (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) =
        handleToEuc4 p.1 := by
      unfold radShiftHalf4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        hp1, mul_one, smul_smul, show (1 - (2 * (3 / 2 : ℝ))⁻¹) * (3 / 2) = 1 by norm_num, one_smul]
    have hrad_eq : scaleV4D symCs (radShiftHalf4D (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2)))) =
        euc2ProdToEuc4 (p.1.1.1, symCs • p.1.2.1) := by
      rw [hrad1]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [F_out]; rw [hrad_eq, hb_out p]
    congr 1
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using
      torusBendNeck4D_outer_seam hsgn (z := euc2ProdToEuc4 (p.1.1.1, symCs • p.1.2.1))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp1)
  have hVseam_bin : Set.range b_in.map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    refine ⟨hVamb_basisA (hbin_sub_bA ⟨p, rfl⟩), ?_⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have ha := hAnn_map hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    have htb := torusBendNeck4D_thin_bounds hsgn ha.1 ha.2.1 ha.2.2
    have hφ_lt : (torusThickInvPhi (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1))))) 0 < 7 / 8 := by
      have hlt1 : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).1‖ < 1 := by
        have hgt : 1 / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ := by linarith only [hhp1]
        unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radShiftHalf4D_norm hgt, hhp1]; norm_num
      obtain ⟨φ, hφ_gt, hφ_le, hφ_eq⟩ := torusBendNeck4D_phi_strict hsgn ha.1 hlt1
        (ha.2.2.trans (symCs_le.trans (by norm_num)))
      rw [hφ_eq]; simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      have hcos_eq : Real.cos (sgn * φ) = Real.cos φ := by rcases hsgn with hs | hs <;> rw [hs] <;> simp
      rw [hcos_eq, ← cos_bendPhi0]
      exact Real.strictAntiOn_cos ⟨bendPhi0_pos.le, by linarith [bendPhi0_lt_pi_div_three, Real.pi_pos]⟩
        ⟨by linarith [bendPhi0_pos], by linarith⟩ hφ_gt
    have hφ1_pos : 0 < sgn * (torusThickInvPhi (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1))))) 1 := by
      have hlt1 : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D (handleToEuc4 p.1)))).1‖ < 1 := by
        have hgt : 1 / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ := by linarith only [hhp1]
        unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radShiftHalf4D_norm hgt, hhp1]; norm_num
      obtain ⟨φ, hφ_gt, hφ_le, hφ_eq⟩ := torusBendNeck4D_phi_strict hsgn ha.1 hlt1
        (ha.2.2.trans (symCs_le.trans (by norm_num)))
      rw [hφ_eq]; simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (lt_trans bendPhi0_pos hφ_gt) (by linarith)
      rcases hsgn with hs | hs
      · rw [hs]; simpa using hsin
      · rw [hs]; simp [Real.sin_neg]; exact hsin
    exact ⟨_, ⟨htor_sub_W htb.1, hneck_inv ha.1 ha.2.1 ha.2.2, hφ_lt, by linarith only [htb.2.2.1, symCs_le], hφ1_pos⟩, rfl⟩
  have hq_out_tor : ∀ q : attachingRegion,
      torusThickMap q.1.1.1 (chordS1 (sgn * (1 / 2))) (symCs • q.1.2.1) ∈ modelPuncturedTorus4D ∧
      (torusThickInvPhi (torusThickMap q.1.1.1 (chordS1 (sgn * (1 / 2))) (symCs • q.1.2.1))) 0 = 7 / 8 := fun q => by
    have hq_abs : |sgn * (1 / 2 : ℝ)| ≤ 2 := by rcases hsgn with hs | hs <;> rw [hs] <;> norm_num
    have hv_le : ‖symCs • q.1.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]
      nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp q.1.2.2]
    refine ⟨⟨((⟨q.1.1.1, q.2⟩, ⟨chordS1 (sgn * (1 / 2)), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq_abs)⟩),
        ⟨symCs • q.1.2.1, mem_closedBall_zero_iff.mpr hv_le⟩), ⟨?_, mem_univ _⟩, rfl⟩, ?_⟩
    · change (1 / 16 : ℝ) ≤ ‖q.1.1.1 - torusBaseE0‖ ^ 2 + ‖chordS1 (sgn * (1 / 2)) - torusBaseE0‖ ^ 2
      rw [norm_sq_chordS1_sub_e0 hq_abs]
      have hsq : (sgn * (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by rcases hsgn with hs | hs <;> rw [hs] <;> norm_num
      linarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖]
    · rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2) (norm_chordS1 hq_abs) hv_le).2.1]
      rcases hsgn with hs | hs <;> rw [hs] <;> simp [chordS1] <;> norm_num
  have hOut_open_sub_Wseam :
      F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_map h1 h2.le hv
    have hlt1 : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).1‖ < 1 := by
      unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radShiftHalf4D_norm (by linarith only [h1])]
      linarith only [h2]
    have htb := torusBendNeck4D_thin_bounds hsgn ha.1 ha.2.1 ha.2.2
    obtain ⟨φ, hφ_gt, hφ_le, hφ_eq⟩ := torusBendNeck4D_phi_strict hsgn ha.1 hlt1
      (ha.2.2.trans (symCs_le.trans (by norm_num)))
    have hφ_lt : (torusThickInvPhi (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z)))) 0 < 7 / 8 := by
      rw [hφ_eq]; simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      have hcos_eq : Real.cos (sgn * φ) = Real.cos φ := by rcases hsgn with hs | hs <;> rw [hs] <;> simp
      rw [hcos_eq, ← cos_bendPhi0]
      exact Real.strictAntiOn_cos ⟨bendPhi0_pos.le, by linarith [bendPhi0_lt_pi_div_three, Real.pi_pos]⟩
        ⟨by linarith [bendPhi0_pos], by linarith⟩ hφ_gt
    have hφ1_pos : 0 < sgn * (torusThickInvPhi (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z)))) 1 := by
      rw [hφ_eq]; simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (lt_trans bendPhi0_pos hφ_gt) (by linarith)
      rcases hsgn with hs | hs
      · rw [hs]; simpa using hsin
      · rw [hs]; simp [Real.sin_neg]; exact hsin
    exact ⟨_, ⟨htor_sub_W htb.1, hneck_inv ha.1 ha.2.1 ha.2.2, hφ_lt, by linarith only [htb.2.2.1, symCs_le], hφ1_pos⟩, rfl⟩
  have hWseam_disj_bout : Disjoint (S.torusMap j '' W_seam) (Set.range b_out.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨q, hqb⟩
    rw [hb_out q] at hqb
    have hw_eq := htor_injW hw.1 (htor_sub_W (hq_out_tor q).1) hqb.symm
    linarith only [hw.2.2.1, hw_eq ▸ (hq_out_tor q).2]
  have hDisj_in_out : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨z, hz, rfl⟩
    have ha := hAnn_map hz.1 hz.2.1 hz.2.2
    exact Set.disjoint_left.mp hCA_disj (C_A.symBandOpen_subset_openInt (hDin_open hy)) (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _,
        torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1 (ha.2.2.trans (symCs_le.trans (by norm_num))), rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hyK
    have ha := hAnn_map hz.1 hz.2.1 hz.2.2
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _,
        torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1 (ha.2.2.trans (symCs_le.trans (by norm_num))), rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_out.map) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨q, hqb⟩
    rw [hb_out q] at hqb
    exact Set.disjoint_left.mp hCA_disj (C_A.symBandOpen_subset_openInt (hDin_open hy)) (by
      rw [← hqb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hq_out_tor q).1, rfl⟩))
  let Z_av : Set M := Set.range D_opp.disc.framing ∪ Z_ext
  have hZav_cl : IsClosed Z_av := (isCompact_range D_opp.disc.framing.continuous).isClosed.union hZext_cl
  have hZav_bin : Disjoint (Set.range b_in.map) Z_av := by
    refine Disjoint.union_right ?_ hZext_bA
    refine hDin_col_props.2.mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, by change 1 / 2 ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num,
      D_in.disc.agrees_boundary p⟩
  obtain ⟨D, hD_range, hD_open, hD_col, hD_ann, hD_in_eq, hD_core⟩ :=
    attachSmoothAnnulus4D_exact D_in (r_in := 1 / 2) (by norm_num) le_rfl hDin_col_props.1
      hUout_open hOut_sub hFout_cd hFout_bij hFout_inj hAgree_in hAgree_out hDisj_in_out
      hOut_disj_K hIn_disj_bout (hWseam_disj_bout.mono_left hOut_open_sub_Wseam)
      V_seam hVseam_open hVseam_bin (hVamb_K.mono_left inter_subset_left)
      (hWseam_disj_bout.mono_left inter_subset_right) Z_av hZav_cl hZav_bin
  have hFout_full_ch : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_out z ∈ S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (torusThickInvPhi w) 0 ≤ 7 / 8 ∧ -(1 / 16 : ℝ) < (torusThickInvV w) 0 ∧
        0 < sgn * (torusThickInvPhi w) 1}) := fun {z} h1 h2 hv => by
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2
    · rcases hOut_open_sub_Wseam ⟨z, ⟨h1, hlt, hv⟩, rfl⟩ with ⟨w, hw, hwEq⟩
      exact ⟨w, ⟨hw.1, hw.2.1, hw.2.2.1.le, hw.2.2.2.1, hw.2.2.2.2⟩, hwEq⟩
    · have hz32 : ‖(euc4ToEuc2Prod z).1‖ = 3 / 2 := le_antisymm h2 (not_lt.mp hlt)
      have ha := hAnn_map h1 h2 hv
      have htb := torusBendNeck4D_thin_bounds hsgn ha.1 ha.2.1 ha.2.2
      have hsr1 : ‖(euc4ToEuc2Prod (scaleV4D symCs (radShiftHalf4D z))).1‖ = 1 := by
        unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radShiftHalf4D_norm (by linarith only [h1]), hz32]; norm_num
      have houter := torusBendNeck4D_outer_seam hsgn hsr1
      have habs : |sgn * (1 / 2 : ℝ)| ≤ 2 := by rcases hsgn with hs | hs <;> rw [hs] <;> norm_num
      have hinv_φ := (torusThickInv_leftInverse hsr1 (norm_chordS1 habs)
        (ha.2.2.trans (symCs_le.trans (by norm_num)))).2.1
      refine ⟨_, ⟨htor_sub_W htb.1, hneck_inv ha.1 ha.2.1 ha.2.2, ?_, by linarith only [htb.2.2.1, symCs_le], ?_⟩, rfl⟩
      · rw [houter, hinv_φ]; rcases hsgn with hs | hs <;> rw [hs] <;> simp [chordS1] <;> norm_num
      · rw [houter, hinv_φ]
        have hsq : (sgn * (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by rcases hsgn with hs | hs <;> rw [hs] <;> norm_num
        have hpos_sq : 0 < Real.sqrt (1 - (sgn * (1 / 2 : ℝ)) ^ 2 / 4) :=
          Real.sqrt_pos.mpr (by rw [hsq]; norm_num)
        change 0 < sgn * (sgn * (1 / 2 : ℝ) * Real.sqrt (1 - (sgn * (1 / 2 : ℝ)) ^ 2 / 4))
        rcases hsgn with hs | hs <;> (rw [hs] at hpos_sq ⊢; nlinarith only [hpos_sq])
  have h13 : (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 := by norm_num
  rw [h13] at hD_col hD_ann
  refine ⟨D, ?_, ?_, ?_, hD_col, ?_, ?_, ?_, ?_, ?_⟩
  · refine hD_range.trans ?_
    rintro y ((hyIn | ⟨z, hz, rfl⟩) | ⟨⟨_, ⟨w, hw, rfl⟩⟩, _⟩)
    · exact Or.inr (hDin_range hyIn)
    · have ha := hAnn_map hz.1 hz.2.1 hz.2.2
      exact Or.inl ⟨_, ⟨htor_sub_W (torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1
        (ha.2.2.trans (symCs_le.trans (by norm_num)))), hneck_inv ha.1 ha.2.1 ha.2.2⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_range.trans ?_
    rintro y ((hyIn | ⟨z, hz, rfl⟩) | ⟨⟨hV, _⟩, _⟩)
    · exact Or.inl (Or.inr (hDin_range hyIn))
    · have ha := hAnn_map hz.1 hz.2.1 hz.2.2
      exact Or.inl (Or.inl ⟨_, torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1
        (ha.2.2.trans (symCs_le.trans (by norm_num))), rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨⟨_, hyW⟩, _⟩)
    · exact Or.inr (hDin_open hyIn)
    · exact Or.inl (hOut_open_sub_Wseam hyOut)
    · exact Or.inl hyW
  · refine hD_ann.trans ?_
    rintro y ((hyIn | ⟨z, hz, rfl⟩) | ⟨⟨_, ⟨w, hw, rfl⟩⟩, _⟩)
    · exact Or.inr hyIn
    · exact Or.inl (hFout_full_ch hz.1 hz.2.1 hz.2.2)
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1, hw.2.2.1.le, hw.2.2.2.1, hw.2.2.2.2⟩, rfl⟩
  · refine hD_ann.trans ?_
    rintro y ((hyIn | ⟨z, hz, rfl⟩) | ⟨⟨hV, _⟩, hnz⟩)
    · exact Or.inr hyIn
    · have ha := hAnn_map hz.1 hz.2.1 hz.2.2
      have htb := torusBendNeck4D_thin_bounds hsgn ha.1 ha.2.1 ha.2.2
      dsimp only at htb
      have hgt_neg : -(1 / 16 : ℝ) < (torusThickInvV (torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z)))) 0 := by
        linarith only [htb.2.2.1, symCs_le]
      exact Or.inl (Or.inl ⟨torusBendNeck4D sgn (scaleV4D symCs (radShiftHalf4D z)), ⟨htb.1, hgt_neg⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨hV, fun h => hnz (Or.inr h)⟩)
  · rw [Set.disjoint_left]; rintro y hy ⟨q, hqEq⟩
    rcases hD_ann hy with (⟨p, hp, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨_, hnz⟩
    · exact Set.disjoint_left.mp hDin_col_props.2 ⟨p, hp.1, rfl⟩ ⟨q, hqEq⟩
    · have ha := hAnn_map hz.1 hz.2.1 hz.2.2
      have htor : F_out z ∈ S.toThickened.thickening := by
        rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _,
          torusBendNeck4D_mem_torus hsgn ha.1 ha.2.1 (ha.2.2.trans (symCs_le.trans (by norm_num))), rfl⟩)
      by_cases hql : ‖(q.1 : Euc2)‖ < 1
      · obtain ⟨vq, hvq, _⟩ := bendThinSubCap4D_framing_eq C_A (!pos) q
        rw [hvq] at hqEq
        exact Set.disjoint_left.mp hCA_disj ⟨(q.1, vq), mem_ball_zero_iff.mpr hql, hqEq⟩ htor
      · have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hql)
        obtain ⟨vq, hvq, hvq_bd⟩ := bendThinSubCap4D_framing_eq C_A (!pos) q
        let qa : attachingRegion := ⟨(q.1, vq), mem_sphere_zero_iff_norm.mpr hq1⟩
        have hbEq : F_out z = S.torusMap j (torusBasisAMap qa) := by
          rw [← hqEq, hvq, C_A.disc.agrees_boundary qa, S.basisA_eq j qa]
        have hch := hFout_full_ch hz.1 hz.2.1 hz.2.2
        rcases hch with ⟨w, hw, hwEq⟩
        have hφ_b : torusBasisAMap qa ∈ modelPuncturedTorus4D ∧
            torusThickInvPhi (torusBasisAMap qa) = rotAngle2D ((1 / 8 : ℝ) * (vq : Euc2) 0) torusAntiE0 := by
          have hth : ‖(q.1 : Euc2)‖ = 1 := hq1
          have hph : ‖rotAngle2D ((1 / 8 : ℝ) * (vq : Euc2) 0) torusAntiE0‖ = 1 := by
            rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
            nlinarith only [hsq, norm_nonneg torusAntiE0]
          have hvv : ‖rotAngle2D ((1 / 8 : ℝ) * (vq : Euc2) 1) torusBaseE0‖ ≤ 1 := by
            rw [norm_rotAngle2D, norm_torusBaseE0]
          have hvq0 : |(vq : Euc2) 0| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vq.1 0).trans (mem_closedBall_zero_iff.mp vq.2)
          have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (vq : Euc2) 0) := by
            have ha8 : |(1 / 8 : ℝ) * (vq : Euc2) 0| ≤ 1 / 8 := by
              rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [hvq0]
            have hsq : ((1 / 8 : ℝ) * (vq : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
              rw [← sq_abs]; nlinarith only [ha8, abs_nonneg ((1 / 8 : ℝ) * (vq : Euc2) 0)]
            linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (vq : Euc2) 0)]
          refine ⟨⟨((⟨q.1.1, mem_sphere_zero_iff_norm.mpr hth⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hph⟩),
            ⟨_, mem_closedBall_zero_iff.mpr hvv⟩), ⟨?_, trivial⟩, rfl⟩, (torusThickInv_leftInverse hth hph hvv).2.1⟩
          change (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D _ torusAntiE0 - torusBaseE0‖ ^ 2
          have hpsq : 1 / 16 ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (vq : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
            rw [euc2_norm_sq_expand]
            simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
              Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
            nlinarith only [hcos, Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (vq : Euc2) 0)]
          linarith only [hpsq, sq_nonneg ‖q.1.1 - torusBaseE0‖]
        have hw_qa : w = torusBasisAMap qa := htor_injW hw.1 (htor_sub_W hφ_b.1) (hwEq.trans hbEq)
        have hpos_w := hw.2.2.2.2
        rw [hw_qa, hφ_b.2] at hpos_w
        simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, add_zero] at hpos_w
        have hvq0 : |(vq : Euc2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vq.1 0).trans (mem_closedBall_zero_iff.mp vq.2)
        have hpi := Real.two_le_pi
        cases pos
        · simp only [Bool.not_false, ↓reduceIte] at hvq_bd
          have hsin : 0 < Real.sin (-((1 / 8 : ℝ) * (vq : Euc2) 0)) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith only [hvq_bd]) (by linarith only [(abs_le.mp hvq0).1, hpi])
          rw [Real.sin_neg] at hsin
          simp only [sgn, bendSgn, Bool.false_eq_true, ↓reduceIte] at hpos_w
          linarith only [hpos_w, hsin]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvq_bd
          have hsin : 0 < Real.sin ((1 / 8 : ℝ) * (vq : Euc2) 0) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith only [hvq_bd]) (by linarith only [(abs_le.mp hvq0).2, hpi])
          simp only [sgn, bendSgn, ↓reduceIte] at hpos_w
          linarith only [hpos_w, hsin]
    · exact hnz (Or.inl ⟨q, hqEq⟩)
  · intro p hp
    have hle : ‖(3 / 2 : ℝ) • p.1.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hp]
    let p' : StandardHandle := (⟨(3 / 2 : ℝ) • p.1.1, mem_closedBall_zero_iff.mpr hle⟩, p.2)
    exact ⟨p', ((hD_in_eq p (by linarith only [hp])).trans (D_in.disc.extMap_eq p')).symm⟩
  · intro u hu
    exact (hD_core u hu).mono fun x hx => hx.trans (bendThinSubCap4D_coreMap_eq C_A pos ((3 / 2 : ℝ) • x))

end TorusBendCapThinExact

section ArchCapCoreExact

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- Centers and radii of the two `basisB` punctures inside `archCapCore4D_exact`. -/
def archHoleCenter : Fin 2 → Euc2 :=
  ![-(1 / 8 : ℝ) • pantsHoleNeg, -(1 / 8 : ℝ) • pantsHolePos32]

def archHoleRadius : Fin 2 → ℝ := ![1 / 48, 3 / 80]

set_option maxHeartbeats 2000000 in
/-- **Exact Collar-Injective `basisB` Arch Cap (`archCapCore4D_exact`)**:
Upgrades `archCapCore4D` via `glueCapsIntoPuncturedBase4D_exact` + `radZoom 42`, keeping the exact
`SymTorusInvariant R_tube` range/open bounds AND adding:
- global non-core injectivity for all `p` outside the two half-radius holes `{‖p.1 - c k‖ < r k / 2}`,
- outer-locus (`∀ k, r k / 2 ≤ ‖p.1 - c k‖`) avoidance of `Z_ext`,
- exact opposite-orientation local `discCoreMap4D` germs on both holes `k : Fin 2`
  (`mobiusNeg` at `w₀ = -1/2` for `k = 0`, `mobiusPos` at `w₀ = +1/2` for `k = 1`)! -/
theorem archCapCore4D_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCB_collar : ∀ p q : StandardHandle, 1 / 3 ≤ ‖(p.1 : Euc2)‖ →
      C_B.disc.framing p = C_B.disc.framing q → p = q)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    (b_arch : FramedDiskBoundary M K)
    (hb_arch : ∀ p : attachingRegion,
      b_arch.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_basisB : Set.range (S.toThickened.basisB j).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_CBcol : Disjoint (C_B.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) Z_ext)
    (hZext_torNeg : Disjoint (S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 | (torusThickInvV w) 0 < -(1 / 6 : ℝ)})) Z_ext) :
    ∃ D : SmoothCap4D b_arch,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪
          C_B.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
          1 / 32 < ‖archRoofY w - torusBaseE0‖})) ∪
        C_B.symBandOpen ∧
      (∀ p q : StandardHandle,
        (∀ k : Fin 2, (1 / 2 : ℝ) * archHoleRadius k ≤ ‖(p.1 : Euc2) - archHoleCenter k‖) →
        D.disc.framing p = D.disc.framing q → p = q) ∧
      (∀ p : StandardHandle,
        (∀ k : Fin 2, (1 / 2 : ℝ) * archHoleRadius k ≤ ‖(p.1 : Euc2) - archHoleCenter k‖) →
        D.disc.framing p ∉ Z_ext) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ →
        ∀ k : Fin 2, (1 / 2 : ℝ) * archHoleRadius k ≤ ‖(p.1 : Euc2) - archHoleCenter k‖) ∧
      (∀ (k : Fin 2) (u : Euc2), ‖u - archHoleCenter k‖ < (1 / 2 : ℝ) * archHoleRadius k →
        discCoreMap4D D.disc =ᶠ[𝓝 u] fun x =>
          C_B.disc.extMap (euc2ProdToEuc4
            (-(if k = 0 then mobiusNeg2D (flipV0_2D (radZoom2D 42 ((archHoleRadius k)⁻¹ • (x - archHoleCenter k))))
               else mobiusPos2D (flipV0_2D (radZoom2D 42 ((archHoleRadius k)⁻¹ • (x - archHoleCenter k))))),
             WithLp.toLp 2 ![if k = 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ), 0]))) ∧
      (∀ (k : Fin 2) (p : StandardHandle), ‖(p.1 : Euc2) - archHoleCenter k‖ < (1 / 2 : ℝ) * archHoleRadius k →
        D.disc.framing p ∈ C_B.symBand) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  -- Puncture centers and radii for `h_arch u = -(mobiusPants2D (8 • flipV0_2D u))`!
  let c : Fin 2 → Euc2 := ![-(1 / 8 : ℝ) • pantsHoleNeg, -(1 / 8 : ℝ) • pantsHolePos32]
  let r : Fin 2 → ℝ := ![1 / 48, 3 / 80]
  have hr0 : ∀ k : Fin 2, 0 < r k := fun k => by fin_cases k <;> norm_num [r]
  have hc_norm0 : ‖c 0‖ = 1 / 24 := by
    have hsq : ‖c 0‖ ^ 2 = (1 / 24 : ℝ) ^ 2 := by
      rw [euc2_norm_sq_expand]; simp [c, pantsHoleNeg]; norm_num
    nlinarith only [hsq, norm_nonneg (c 0)]
  have hc_norm1 : ‖c 1‖ = 1 / 40 := by
    have hsq : ‖c 1‖ ^ 2 = (1 / 40 : ℝ) ^ 2 := by
      rw [euc2_norm_sq_expand]; simp [c, pantsHolePos32]; norm_num
    nlinarith only [hsq, norm_nonneg (c 1)]
  have hc_in : ∀ k : Fin 2, ‖c k‖ + r k < 1 := fun k => by
    fin_cases k
    · dsimp [r]; linarith only [hc_norm0]
    · dsimp [r]; linarith only [hc_norm1]
  have hc_sep : ‖c 0 - c 1‖ = 1 / 15 := by
    have hsq : ‖c 0 - c 1‖ ^ 2 = (1 / 15 : ℝ) ^ 2 := by
      rw [euc2_norm_sq_expand]; simp [c, pantsHoleNeg, pantsHolePos32]; norm_num
    nlinarith only [hsq, norm_nonneg (c 0 - c 1)]
  have hc_disj : Pairwise fun k₁ k₂ : Fin 2 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := fun k₁ k₂ hne => by
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · dsimp [r]; linarith only [hc_sep]
    · dsimp [r]; rw [norm_sub_rev]; linarith only [hc_sep]
    · exact absurd rfl hne
  let hArch2D : Euc2 → Euc2 := fun u => -(mobiusPants2D ((8 : ℝ) • flipV0_2D u))
  let hArch4D : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (hArch2D (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let F_base : Euc4 → M := fun z => S.torusMap j (archMap4D symCs (hArch4D z))
  -- Exact Möbius norm-transfer lemma for `w = 8 • flipV0_2D u`!
  have h8flip : ∀ u : Euc2,
      (8 : ℝ) • flipV0_2D u - pantsHoleNeg = (8 : ℝ) • flipV0_2D (u - c 0) ∧
      (8 : ℝ) • flipV0_2D u - pantsHolePos32 = (8 : ℝ) • flipV0_2D (u - c 1) := fun u => by
    constructor <;> (ext i; fin_cases i <;> simp [flipV0_2D, c, pantsHoleNeg, pantsHolePos32] <;> ring)
  have h8norm : ∀ u : Euc2,
      ‖(8 : ℝ) • flipV0_2D u - pantsHoleNeg‖ = 8 * ‖u - c 0‖ ∧
      ‖(8 : ℝ) • flipV0_2D u - pantsHolePos32‖ = 8 * ‖u - c 1‖ := fun u => by
    constructor
    · rw [(h8flip u).1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV0_2D]
    · rw [(h8flip u).2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV0_2D]
  have hhArch_props : ∀ {u : Euc2}, r 0 ≤ ‖u - c 0‖ → r 1 ≤ ‖u - c 1‖ → ‖u‖ ≤ 1 →
      u ≠ 0 ∧ 1 / 2 ≤ ‖hArch2D u‖ ∧ ‖hArch2D u‖ ≤ 3 / 2 ∧
      ‖hArch2D u - torusBaseE0‖ = 1 / (32 * ‖u‖) := fun {u} h0 h1 hu1 => by
    have h0' : 1 / 6 ≤ ‖(8 : ℝ) • flipV0_2D u - pantsHoleNeg‖ := by
      rw [(h8norm u).1]; dsimp [r] at h0; linarith only [h0]
    have h1' : 3 / 10 ≤ ‖(8 : ℝ) • flipV0_2D u - pantsHolePos32‖ := by
      rw [(h8norm u).2]; dsimp [r] at h1; linarith only [h1]
    have hw_ne : (8 : ℝ) • flipV0_2D u ≠ 0 :=
      mobiusPants2D_ne_zero_of_outside_pos32 (by linarith only [h1'])
    have hu_ne : u ≠ 0 := fun h => hw_ne (by rw [h]; simp [flipV0_2D])
    have hlo : 1 / 2 ≤ ‖hArch2D u‖ := by
      dsimp only [hArch2D]; rw [norm_neg]
      exact (mobiusPants2D_norm_ge_half_iff hw_ne).mpr h0'
    have hhi : ‖hArch2D u‖ ≤ 3 / 2 := by
      dsimp only [hArch2D]; rw [norm_neg]
      exact (mobiusPants2D_norm_le_three_halves_iff hw_ne).mpr h1'
    have hdist : ‖hArch2D u - torusBaseE0‖ = 1 / (32 * ‖u‖) := by
      have hsub : hArch2D u - torusBaseE0 = -(mobiusPants2D ((8 : ℝ) • flipV0_2D u) - torusAntiE0) := by
        dsimp only [hArch2D]; ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0] <;> ring
      rw [hsub, norm_neg, mobiusPants2D_dist_anti hw_ne, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num), norm_flipV0_2D]
      ring
    exact ⟨hu_ne, hlo, hhi, hdist⟩

  -- Actually keep `U_base` clean so `archMap4D_bijective_fderiv` applies on an open neighborhood of `P_arch`!
  -- Wait: `archMap4D_bijective_fderiv` requires `1/2 ≤ ‖y‖ ≤ 3/2, ‖v‖ ≤ 1`! So we intersect with an open nhd
  -- where `fderiv` is bijective by `isOpen_bijective_fderiv`? YES! Look how easy that is:
  -- Let's use `ContinuousOn` of `fderiv` on `archOpenDom` (via `isOpen_setOf_bijective_fderiv` or `isOpen_of_contDiffOn`)!
  let K_arch : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hflip0 : flipV0_2D (0 : Euc2) = 0 := by ext i; fin_cases i <;> simp [flipV0_2D]
  have hArch2D_cd : ContDiffOn ℝ ∞ hArch2D {u : Euc2 | u ≠ 0} :=
    (contDiffOn_mobiusPants2D.comp ((contDiff_flipV0_2D.const_smul (8 : ℝ)).contDiffOn) fun u hu => by
      change (8 : ℝ) • flipV0_2D u ≠ 0
      exact smul_ne_zero (by norm_num) fun h => hu (by rw [← flipV0_2D_invol u, h]; exact hflip0)).neg
  have hArch2D_bij : ∀ u : Euc2, u ≠ 0 → Function.Bijective (fderiv ℝ hArch2D u) := fun u hu => by
    let g1 : Euc2 → Euc2 := fun x => (8 : ℝ) • flipV0_2D x
    have hg1_ne : g1 u ≠ 0 := smul_ne_zero (by norm_num) fun h => hu (by rw [← flipV0_2D_invol u, h]; exact hflip0)
    have h1 : DifferentiableAt ℝ (fun y : Euc2 => -y) (mobiusPants2D (g1 u)) := differentiableAt_id.neg
    have h2 : DifferentiableAt ℝ mobiusPants2D (g1 u) :=
      (contDiffOn_mobiusPants2D.contDiffAt (isOpen_ne.mem_nhds hg1_ne)).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ g1 u := (contDiff_flipV0_2D.const_smul (8 : ℝ)).differentiable (by simp) u
    change Function.Bijective (fderiv ℝ (((fun y : Euc2 => -y) ∘ mobiusPants2D) ∘ g1) u)
    rw [fderiv_comp u (h1.comp _ h2) h3, fderiv_comp (g1 u) h1 h2]
    have hneg_bij : Function.Bijective (fderiv ℝ (fun y : Euc2 => -y) (mobiusPants2D (g1 u))) := by
      have hfd : fderiv ℝ (fun y : Euc2 => -y) (mobiusPants2D (g1 u)) = -ContinuousLinearMap.id ℝ Euc2 :=
        (hasFDerivAt_id _).neg.fderiv
      rw [hfd]
      exact ⟨fun a b hab => neg_injective hab, fun y => ⟨-y, neg_neg y⟩⟩
    have hg1_bij : Function.Bijective (fderiv ℝ g1 u) := by
      let L0 : Euc2 →ₗ[ℝ] Euc2 :=
        { toFun := flipV0_2D
          map_add' := fun a b => by ext i; fin_cases i <;> simp [flipV0_2D] <;> ring
          map_smul' := fun s a => by ext i; fin_cases i <;> simp [flipV0_2D] <;> ring }
      let L : Euc2 →L[ℝ] Euc2 := (8 : ℝ) • L0.toContinuousLinearMap
      have hEq : g1 = L := funext fun x => by ext i; fin_cases i <;> simp [g1, L, L0, flipV0_2D]
      rw [hEq, L.hasFDerivAt.fderiv]
      refine ⟨fun a b hab => ?_, fun y => ⟨(1 / 8 : ℝ) • flipV0_2D y, ?_⟩⟩
      · have h' := congrArg (fun x : Euc2 => (1 / 8 : ℝ) • flipV0_2D x) hab
        change (1 / 8 : ℝ) • flipV0_2D ((8 : ℝ) • flipV0_2D a) = (1 / 8 : ℝ) • flipV0_2D ((8 : ℝ) • flipV0_2D b) at h'
        have hfl : ∀ x : Euc2, (1 / 8 : ℝ) • flipV0_2D ((8 : ℝ) • flipV0_2D x) = x := fun x => by
          ext i; fin_cases i <;> simp [flipV0_2D] <;> ring
        rwa [hfl, hfl] at h'
      · ext i; fin_cases i <;> simp [L, L0, flipV0_2D] <;> ring
    exact (hneg_bij.comp (mobiusPants2D_bijective_fderiv hg1_ne)).comp hg1_bij
  have hArch4D_cd : ContDiffOn ℝ ∞ hArch4D {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((hArch2D_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).prodMk euc4SndCLM.contDiff.contDiffOn)
  have hArch4D_bij : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ≠ 0 → Function.Bijective (fderiv ℝ hArch4D z) := fun z hz => by
    have hcd2 := hArch2D_cd.contDiffAt (isOpen_ne.mem_nhds hz)
    have hfst : HasFDerivAt (fun x : Euc4 => hArch2D (euc4FstCLM x))
        ((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1).comp euc4FstCLM) z :=
      HasFDerivAt.comp (g := hArch2D) (f := euc4FstCLM) z
        ((hcd2.differentiableAt (by simp)).hasFDerivAt) euc4FstCLM.hasFDerivAt
    have hfd : HasFDerivAt hArch4D
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (hfst.prodMk euc4SndCLM.hasFDerivAt)
    rw [hfd.fderiv]
    suffices hinj : Function.Injective (euc2ProdToEuc4CLM.comp
        (((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    intro a b hab
    have h1 := congrArg euc4ToEuc2Prod hab
    change euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod a).1, (euc4ToEuc2Prod a).2)) =
      euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ hArch2D (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod b).1, (euc4ToEuc2Prod b).2)) at h1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    have hf := (hArch2D_bij _ hz).1 (Prod.mk.inj h1).1
    have hs := (Prod.mk.inj h1).2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
    exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
  -- Open neighborhood `U_arch_imm ⊆ archOpenDom` where `fderiv ℝ (archMap4D symCs)` is bijective!
  let U_arch_imm : Set Euc4 :=
    archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)} ∩
      archMap4D symCs ⁻¹' (S.torusOpenDom j)
  have hUarch_open : IsOpen U_arch_imm := by
    have hbij_open : IsOpen (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) := by
      rw [isOpen_iff_mem_nhds]; rintro q ⟨hqU, hqbij⟩
      let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (archMap4D symCs) q
      let eL : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L.toLinearMap hqbij).toContinuousLinearEquiv
      let rL : ℝ := (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
      have hrL_pos : 0 < rL := by positivity
      have hcont : ContinuousAt (fderiv ℝ (archMap4D symCs)) q :=
        ((contDiffOn_archMap4D symCs).continuousOn_fderiv_of_isOpen isOpen_archOpenDom (by simp)).continuousAt
          (isOpen_archOpenDom.mem_nhds hqU)
      filter_upwards [isOpen_archOpenDom.mem_nhds hqU, hcont.preimage_mem_nhds (Metric.ball_mem_nhds L hrL_pos)] with x hxU hxB
      refine ⟨hxU, ?_⟩
      suffices hinj : Function.Injective (fderiv ℝ (archMap4D symCs) x) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]; intro v hv
      have hdist : ‖fderiv ℝ (archMap4D symCs) x - L‖ < rL := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      have hlv : rL * ‖v‖ ≤ ‖L v‖ := by
        have h1 : ‖v‖ = ‖eL.symm (L v)‖ := by change ‖v‖ = ‖eL.symm (eL v)‖; rw [eL.symm_apply_apply]
        have h2 : ‖eL.symm (L v)‖ ≤ ‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L v‖ := (eL.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L v)
        have h3 : ‖v‖ ≤ (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L v‖ := by nlinarith only [h1, h2, norm_nonneg (L v)]
        dsimp only [rL]; rw [inv_mul_le_iff₀ (by positivity)]; linarith only [h3]
      have hsub : ‖L v‖ = ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ := by
        simp only [sub_apply, hv, zero_sub, norm_neg]
      have hup : ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ ≤ ‖fderiv ℝ (archMap4D symCs) x - L‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
      have hv0 : ‖v‖ = 0 := by nlinarith only [hlv, hsub, hup, hdist, norm_nonneg v]
      exact norm_eq_zero.mp hv0
    have h2 := ((contDiffOn_archMap4D symCs).continuousOn).isOpen_inter_preimage isOpen_archOpenDom (S.isOpen_torusOpenDom j)
    have hEq : U_arch_imm = (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) ∩
        (archOpenDom ∩ archMap4D symCs ⁻¹' (S.torusOpenDom j)) := by
      ext q; simp only [U_arch_imm, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto
    rw [hEq]; exact hbij_open.inter h2
  let U_M : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ hArch4D ⁻¹' U_arch_imm
  have hUM_open : IsOpen U_M :=
    hArch4D_cd.continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous) hUarch_open
  have hFM_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_M := by
    have h1 : ContDiffOn ℝ ∞ (archMap4D symCs ∘ hArch4D) U_M :=
      (contDiffOn_archMap4D symCs).comp (hArch4D_cd.mono inter_subset_left) fun _ hz => hz.2.1.1
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn fun _ hz => hz.2.2
  have hFM_bij : ∀ z ∈ U_M, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ hArch4D z :=
      (hArch4D_cd.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (archMap4D symCs) (hArch4D z) :=
      ((contDiffOn_archMap4D symCs).contDiffAt (isOpen_archOpenDom.mem_nhds hz.2.1.1)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (chartAt Euc4 (F_base z) ∘ S.torusMap j) (archMap4D symCs (hArch4D z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_base z)) (F_base z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (archMap4D symCs (hArch4D z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (((chartAt Euc4 (F_base z) ∘ S.torusMap j) ∘ archMap4D symCs) ∘ hArch4D) z)
    rw [fderiv_comp z (hd3.comp _ hd2) hd1, fderiv_comp (hArch4D z) hd3 hd2]
    exact ((S.bij_fderiv_torusMap j _ hz.2.2).comp hz.2.1.2).comp (hArch4D_bij z hz.1)
  have hKarch_map : ∀ z ∈ handleToEuc4 '' K_arch,
      (euc4ToEuc2Prod z).1 ≠ 0 ∧
      1 / 2 ≤ ‖(euc4ToEuc2Prod (hArch4D z)).1‖ ∧
      ‖(euc4ToEuc2Prod (hArch4D z)).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod (hArch4D z)).2‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (hArch4D z)).1 - torusBaseE0‖ = 1 / (32 * ‖(euc4ToEuc2Prod z).1‖) := by
    rintro _ ⟨p, hp, rfl⟩
    have hu1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hv1 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have hpr := hhArch_props (hp 0) (hp 1) hu1
    have h1 : (euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1 := by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (handleToEuc4 p)).2 = p.2.1 := by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h3 : (euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1 = hArch2D p.1.1 := by
      dsimp only [hArch4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1]
    have h4 : (euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).2 = p.2.1 := by
      dsimp only [hArch4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h2]
    rw [h1, h3, h4]; exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, hv1, hpr.2.2.2⟩
  have hFM_dom : handleToEuc4 '' K_arch ⊆ U_M := fun z hz => by
    have hm := hKarch_map z hz
    have htb := archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1
    exact ⟨hm.1, ⟨⟨by linarith only [hm.2.1], by linarith only [hm.2.2.1], by linarith only [hm.2.2.2.1]⟩,
      archMap4D_bijective_fderiv symCs_pos symCs_le symCs_arch_width hm.2.1 hm.2.2.1 hm.2.2.2.1⟩,
      S.torus_subset_dom j htb.1⟩
  have hFM_inj : Set.InjOn F_base (handleToEuc4 '' K_arch) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have m1 := hKarch_map z₁ hz₁; have m2 := hKarch_map z₂ hz₂
    have htor := htor_injW (htor_sub_W (archMap4D_sym_bounds m1.2.1 m1.2.2.1 m1.2.2.2.1).1)
      (htor_sub_W (archMap4D_sym_bounds m2.2.1 m2.2.2.1 m2.2.2.2.1).1) hEq
    have harch := archMap4D_injOn symCs_pos symCs_le symCs_arch_width
      ⟨m1.2.1, m1.2.2.1, m1.2.2.2.1⟩ ⟨m2.2.1, m2.2.2.1, m2.2.2.2.1⟩ htor
    have hfst : hArch2D (euc4ToEuc2Prod z₁).1 = hArch2D (euc4ToEuc2Prod z₂).1 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).1) harch
      simpa only [hArch4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hsnd : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).2) harch
      simpa only [hArch4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hw1 : (8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₁).1 ≠ 0 :=
      smul_ne_zero (by norm_num) fun h => m1.1 (by rw [← flipV0_2D_invol (euc4ToEuc2Prod z₁).1, h]; exact hflip0)
    have hw2 : (8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₂).1 ≠ 0 :=
      smul_ne_zero (by norm_num) fun h => m2.1 (by rw [← flipV0_2D_invol (euc4ToEuc2Prod z₂).1, h]; exact hflip0)
    have hmp : mobiusPants2D ((8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₁).1) =
        mobiusPants2D ((8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₂).1) := neg_injective hfst
    have h8eq : (8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₁).1 = (8 : ℝ) • flipV0_2D (euc4ToEuc2Prod z₂).1 := by
      rw [← mobiusPants2D_leftInv hw1, ← mobiusPants2D_leftInv hw2, hmp]
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have hfl := smul_right_injective Euc2 (by norm_num : (8 : ℝ) ≠ 0) h8eq
      rw [← flipV0_2D_invol (euc4ToEuc2Prod z₁).1, ← flipV0_2D_invol (euc4ToEuc2Prod z₂).1, hfl]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hsnd)
  have hFM_K : Disjoint (F_base '' (handleToEuc4 '' K_arch)) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hyK
    have hm := hKarch_map z hz
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1, rfl⟩)) hyK
  have hFM_b : ∀ p : attachingRegion, F_base (handleToEuc4 p.1) = b_arch.map p := fun p => by
    rw [hb_arch p]; dsimp only [F_base, hArch4D]; congr 2
    unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; congr 1; apply Prod.ext
    · have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hsq : p.1.1.1 0 ^ 2 + p.1.1.1 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hp1]; norm_num
      dsimp only [hArch2D]
      ext i; fin_cases i
      · change -(-1 + (8 * -(p.1.1.1 0)) / (4 * ((8 * -(p.1.1.1 0)) ^ 2 + (8 * p.1.1.1 1) ^ 2))) =
            1 + (1 / 32 : ℝ) * p.1.1.1 0
        have hd : 4 * ((8 * -(p.1.1.1 0)) ^ 2 + (8 * p.1.1.1 1) ^ 2) = 256 := by linear_combination 256 * hsq
        rw [hd]; ring
      · change -(-(8 * p.1.1.1 1) / (4 * ((8 * -(p.1.1.1 0)) ^ 2 + (8 * p.1.1.1 1) ^ 2))) =
            0 + (1 / 32 : ℝ) * p.1.1.1 1
        have hd : 4 * ((8 * -(p.1.1.1 0)) ^ 2 + (8 * p.1.1.1 1) ^ 2) = 256 := by linear_combination 256 * hsq
        rw [hd]; ring
    · rfl
  -- Build the two thinned `basisB` sub-caps `D0` (for `‖y‖ = 1/2`) and `D1` (for `‖y‖ = 3/2`)!
  have hαρ_neg : |-(1 / 2 : ℝ)| + symRhoB ≤ 1 := by
    rw [abs_neg, abs_of_pos (by norm_num)]; linarith only [symRhoB_le]
  have hαρ_pos : |(1 / 2 : ℝ)| + symRhoB ≤ 1 := by
    rw [abs_of_pos (by norm_num)]; linarith only [symRhoB_le]
  let D0_raw := (C_B.subCapW0 symRhoB_pos hαρ_neg).flipV
  let D1_raw := ((C_B.subCapW0 symRhoB_pos hαρ_pos).flipV).flipV0
  have ha42 : (1 : ℝ) ≤ 42 := by norm_num
  let D0_pre := ((D0_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto DiscAuto2D.flipV0
  let D1_pre := ((D1_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto DiscAuto2D.flipV0
  let D0 := D0_pre.radZoom ha42
  let D1 := D1_pre.radZoom ha42
  let b_k : Fin 2 → FramedDiskBoundary M K := fun k => Fin.cases
    ((((((S.toThickened.basisB j).subDiscW0 symRhoB_pos hαρ_neg).flipV).reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto
      DiscAuto2D.mobiusNeg).reparamDiscAuto DiscAuto2D.flipV0)
    (fun _ => (((((((S.toThickened.basisB j).subDiscW0 symRhoB_pos hαρ_pos).flipV).flipV0).reparamDiscAuto
      DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto DiscAuto2D.flipV0)) k
  let D_k : ∀ k : Fin 2, SmoothCap4D (b_k k) := fun k => Fin.cases D0 (fun _ => D1) k
  have hb_k_eq : ∀ (k : Fin 2) (p : attachingRegion),
      (b_k k).map p = F_base (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun k p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hfp1 : ‖flipV0_2D p.1.1.1‖ = 1 := by rw [norm_flipV0_2D, hp1]
    fin_cases k
    · change (b_k 0).map p = F_base (affDisc4D (c 0) (r 0) (handleToEuc4 p.1))
      have h8eq : (8 : ℝ) • flipV0_2D (c 0 + r 0 • p.1.1.1) = pantsHoleNeg + (1 / 6 : ℝ) • flipV0_2D p.1.1.1 := by
        ext i; fin_cases i <;> simp [c, r, pantsHoleNeg, flipV0_2D] <;> ring
      have harg : hArch4D (affDisc4D (c 0) (r 0) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((1 / 2 : ℝ) • (-(mobiusNeg2D (flipV0_2D p.1.1.1))), p.1.2.1) := by
        dsimp only [hArch4D, hArch2D, affDisc4D, handleToEuc4]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h8eq, mobiusNeg2D_pants_match hfp1, smul_neg]
      have hnorm : ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c 0) (r 0) (handleToEuc4 p.1)))).1‖ = 1 / 2 := by
        rw [harg, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          norm_neg, mobiusNeg2D_norm_eq_one_of hfp1, mul_one]
      dsimp only [F_base]; rw [archMap4D_inner_seam symCs hnorm, harg, euc4ToEuc2Prod_euc2ProdToEuc4,
        smul_smul, show (1 / 2 : ℝ)⁻¹ * (1 / 2) = 1 by norm_num, one_smul]
      change (S.toThickened.basisB j).map _ = _
      rw [S.basisB_eq j]; congr 1
      unfold torusBasisBMap; congr 1
      congr 1; simp [subDiscW0AttachingCoord,
        flipVAttachingCoord, flipV2, DiscAuto2D.attachingCoord, DiscAuto2D.neg, DiscAuto2D.mobiusNeg,
        DiscAuto2D.flipV0, symRhoB]
    · change (b_k 1).map p = F_base (affDisc4D (c 1) (r 1) (handleToEuc4 p.1))
      have h8eq : (8 : ℝ) • flipV0_2D (c 1 + r 1 • p.1.1.1) = pantsHolePos32 + (3 / 10 : ℝ) • flipV0_2D p.1.1.1 := by
        ext i; fin_cases i <;> simp [c, r, pantsHolePos32, flipV0_2D] <;> ring
      have harg : hArch4D (affDisc4D (c 1) (r 1) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((3 / 2 : ℝ) • (-(mobiusPos2D (flipV0_2D p.1.1.1))), p.1.2.1) := by
        dsimp only [hArch4D, hArch2D, affDisc4D, handleToEuc4]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h8eq, mobiusPos2D_pants_match hfp1, smul_neg]
      have hnorm : ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c 1) (r 1) (handleToEuc4 p.1)))).1‖ = 3 / 2 := by
        rw [harg, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          norm_neg, mobiusPos2D_norm_eq_one_of hfp1, mul_one]
      dsimp only [F_base]; rw [archMap4D_outer_seam symCs hnorm, harg, euc4ToEuc2Prod_euc2ProdToEuc4,
        smul_smul, show (3 / 2 : ℝ)⁻¹ * (3 / 2) = 1 by norm_num, one_smul]
      change (S.toThickened.basisB j).map _ = _
      rw [S.basisB_eq j]; congr 1
      unfold torusBasisBMap; congr 1
      · congr 1; simp [subDiscW0AttachingCoord, flipVAttachingCoord, flipV0Attaching, flipV2, flipV0_2D,
          DiscAuto2D.attachingCoord, DiscAuto2D.neg, DiscAuto2D.mobiusPos, DiscAuto2D.flipV0, symRhoB]; ring
      · congr 1; simp [subDiscW0AttachingCoord, flipVAttachingCoord, flipV0Attaching, flipV2, flipV0_2D,
          DiscAuto2D.attachingCoord, DiscAuto2D.neg, DiscAuto2D.mobiusPos, DiscAuto2D.flipV0, symRhoB]
  have hDk_open_sub : ∀ k : Fin 2,
      (D_k k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ C_B.symBandOpen := fun k => by
    have hρ16 : symRhoB ≤ 1 / 16 := by linarith only [symRhoB_le]
    fin_cases k
    · change D0.disc.framing '' _ ⊆ _
      dsimp only [D0, D0_pre, D0_raw]
      rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
        SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.flipV_open_eq]
      exact C_B.openInt_subCapW0_subset_symBandOpen _ _ (by norm_num) hρ16
    · change D1.disc.framing '' _ ⊆ _
      dsimp only [D1, D1_pre, D1_raw]
      rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
        SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
        SmoothCap4D.openInt_flipV0, SmoothCap4D.flipV_open_eq]
      exact C_B.openInt_subCapW0_subset_symBandOpen _ _ (by norm_num) hρ16
  have hDk_rng_sub : ∀ k : Fin 2, Set.range (D_k k).disc.framing ⊆ C_B.symBand := fun k => by
    have hρ16 : symRhoB ≤ 1 / 16 := by linarith only [symRhoB_le]
    fin_cases k
    · change Set.range D0.disc.framing ⊆ _
      dsimp only [D0, D0_pre, D0_raw]
      rw [SmoothCap4D.radZoom_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.flipV_range_eq]
      exact C_B.range_subCapW0_subset_symBand _ _ (by norm_num) hρ16
    · change Set.range D1.disc.framing ⊆ _
      dsimp only [D1, D1_pre, D1_raw]
      rw [SmoothCap4D.radZoom_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.range_flipV0, SmoothCap4D.flipV_range_eq]
      exact C_B.range_subCapW0_subset_symBand _ _ (by norm_num) hρ16
  -- Exact collar representation of `D_k k` in `C_B.disc.framing` with separated `w₀` bands!
  have hDk_coord : ∀ (k : Fin 2) (p : StandardHandle), ∃ q : StandardHandle,
      (D_k k).disc.framing p = C_B.disc.framing q ∧
      (1 / 2 ≤ ‖(p.1 : Euc2)‖ → 1 / 3 ≤ ‖(q.1 : Euc2)‖) ∧
      (if k = 0 then (q.2 : Euc2) 0 ≤ -(7 / 16 : ℝ) else (7 / 16 : ℝ) ≤ (q.2 : Euc2) 0) ∧
      (if k = 0 then
          (q.1 : Euc2) = -(mobiusNeg2D (flipV0_2D (radZoom2D 42 p.1.1))) ∧
          (q.2 : Euc2) 0 = -(1 / 2 : ℝ) + symRhoB * p.2.1 0 ∧
          (q.2 : Euc2) 1 = symRhoB * (-p.2.1 1)
       else
          (q.1 : Euc2) = -(mobiusPos2D (flipV0_2D (radZoom2D 42 p.1.1))) ∧
          (q.2 : Euc2) 0 = (1 / 2 : ℝ) + symRhoB * (-p.2.1 0) ∧
          (q.2 : Euc2) 1 = symRhoB * (-p.2.1 1)) := fun k p => by
    have hv0 : |(p.2 : Euc2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hρ_bd : |symRhoB * (p.2 : Euc2) 0| ≤ 3 / 64 := by
      rw [abs_mul, abs_of_pos symRhoB_pos]
      nlinarith only [symRhoB_pos, symRhoB_le, hv0, abs_nonneg ((p.2 : Euc2) 0)]
    have hrz_le1 : ‖radZoom2D 42 p.1.1‖ ≤ 1 :=
      (radZoom2D_norm_le_one_iff ha42 _).mpr (mem_closedBall_zero_iff.mp p.1.2)
    have hfl_le1 : ‖flipV0_2D (radZoom2D 42 p.1.1)‖ ≤ 1 := by rwa [norm_flipV0_2D]
    have hpz_ge : 1 / 2 ≤ ‖(p.1 : Euc2)‖ → 19 / 20 ≤ ‖radZoom2D 42 p.1.1‖ ∧ ‖radZoom2D 42 p.1.1‖ ≤ 1 :=
      fun hp => extSym_radZoom2D_42_ge hp (mem_closedBall_zero_iff.mp p.1.2)
    rcases fin2_cases k with rfl | rfl
    · let uq : ClosedD2 := ⟨-(mobiusNeg2D (flipV0_2D (radZoom2D 42 p.1.1))), by
        rw [mem_closedBall_zero_iff, norm_neg]
        exact (mobiusNeg2D_norm_le_one_iff (by linarith only [hfl_le1])).mpr hfl_le1⟩
      let vq : ClosedD2 := ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ) + symRhoB * p.2.1 0, symRhoB * (-p.2.1 1)], by
        rw [mem_closedBall_zero_iff]
        have hsp : (WithLp.toLp 2 ![-(1 / 2 : ℝ) + symRhoB * p.2.1 0, symRhoB * (-p.2.1 1)] : Euc2) =
            WithLp.toLp 2 ![-(1 / 2), 0] + symRhoB • flipV2 p.2.1 := by
          ext i; fin_cases i <;> simp [flipV2]
        rw [hsp]
        calc ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2) + symRhoB • flipV2 p.2.1‖
            ≤ ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ + ‖symRhoB • flipV2 p.2.1‖ := norm_add_le _ _
          _ = 1 / 2 + symRhoB * ‖p.2.1‖ := by
              have hn : ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ = 1 / 2 := by
                have hsq : ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
                  rw [euc2_norm_sq_expand]; simp
                nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)]
              rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos symRhoB_pos, norm_flipV2]
          _ ≤ 1 := by nlinarith only [symRhoB_pos, symRhoB_le, mem_closedBall_zero_iff.mp p.2.2]⟩
      refine ⟨(uq, vq), ?_, fun hp => ?_, ?_, ?_⟩
      · change C_B.disc.framing _ = C_B.disc.framing (uq, vq); congr 1
      · have hfz := hpz_ge hp
        have hfl_n : ‖flipV0_2D (radZoom2D 42 p.1.1)‖ = ‖radZoom2D 42 p.1.1‖ := norm_flipV0_2D _
        change 1 / 3 ≤ ‖-(mobiusNeg2D (flipV0_2D (radZoom2D 42 p.1.1)))‖
        rw [norm_neg]
        exact (mobiusNeg2D_norm_gt_third_of_ge (by linarith only [hfz.1, hfl_n])
          (by linarith only [hfz.2, hfl_n])).le
      · simp only [↓reduceIte, vq, Matrix.cons_val_zero]
        linarith only [(abs_le.mp hρ_bd).2]
      · simp only [↓reduceIte, uq, vq, Matrix.cons_val_zero, Matrix.cons_val_one, and_self]
    · let uq : ClosedD2 := ⟨-(mobiusPos2D (flipV0_2D (radZoom2D 42 p.1.1))), by
        rw [mem_closedBall_zero_iff, norm_neg]
        exact (mobiusPos2D_norm_le_one_iff (by linarith only [hfl_le1])).mpr hfl_le1⟩
      let vq : ClosedD2 := ⟨WithLp.toLp 2 ![(1 / 2 : ℝ) + symRhoB * (-p.2.1 0), symRhoB * (-p.2.1 1)], by
        rw [mem_closedBall_zero_iff]
        have hsp : (WithLp.toLp 2 ![(1 / 2 : ℝ) + symRhoB * (-p.2.1 0), symRhoB * (-p.2.1 1)] : Euc2) =
            WithLp.toLp 2 ![1 / 2, 0] + symRhoB • flipV2 (flipV0_2D p.2.1) := by
          ext i; fin_cases i <;> simp [flipV2, flipV0_2D]
        rw [hsp]
        calc ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2) + symRhoB • flipV2 (flipV0_2D p.2.1)‖
            ≤ ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2)‖ + ‖symRhoB • flipV2 (flipV0_2D p.2.1)‖ := norm_add_le _ _
          _ = 1 / 2 + symRhoB * ‖p.2.1‖ := by
              have hn : ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2)‖ = 1 / 2 := by
                have hsq : ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
                  rw [euc2_norm_sq_expand]; simp
                nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![1 / 2, 0] : Euc2)]
              rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos symRhoB_pos, norm_flipV2, norm_flipV0_2D]
          _ ≤ 1 := by nlinarith only [symRhoB_pos, symRhoB_le, mem_closedBall_zero_iff.mp p.2.2]⟩
      refine ⟨(uq, vq), ?_, fun hp => ?_, ?_, ?_⟩
      · change C_B.disc.framing _ = C_B.disc.framing (uq, vq); congr 1
      · have hfz := hpz_ge hp
        have hfl_n : ‖flipV0_2D (radZoom2D 42 p.1.1)‖ = ‖radZoom2D 42 p.1.1‖ := norm_flipV0_2D _
        change 1 / 3 ≤ ‖-(mobiusPos2D (flipV0_2D (radZoom2D 42 p.1.1)))‖
        rw [norm_neg]
        exact (mobiusPos2D_norm_gt_third_of_ge (by linarith only [hfz.1, hfl_n])
          (by linarith only [hfz.2, hfl_n])).le
      · simp only [Fin.reduceEq, ↓reduceIte, vq, Matrix.cons_val_zero]
        linarith only [(abs_le.mp hρ_bd).2]
      · simp only [Fin.reduceEq, ↓reduceIte, uq, vq, Matrix.cons_val_zero, Matrix.cons_val_one, and_self]
  have hD_collar_inj : ∀ (k : Fin 2) (p₁ p₂ : StandardHandle),
      1 / 2 ≤ ‖(p₁.1 : Euc2)‖ → (D_k k).disc.framing p₁ = (D_k k).disc.framing p₂ → p₁ = p₂ := by
    intro k p₁ p₂ hp₁ hEq
    have hrz_inj : Function.Injective (radZoom2D 42) := fun a b' h => by
      have := congrArg (radZoomInv2D 42) h
      rwa [radZoom2D_leftInv ha42, radZoom2D_leftInv ha42] at this
    have hfl_inj : Function.Injective flipV0_2D := fun a b' h => by
      rw [← flipV0_2D_invol a, ← flipV0_2D_invol b', h]
    obtain ⟨q₁, hq1_eq, hq1_ge, _, hq1_f⟩ := hDk_coord k p₁
    obtain ⟨q₂, hq2_eq, _, _, hq2_f⟩ := hDk_coord k p₂
    rw [hq1_eq, hq2_eq] at hEq
    have hq_eq : q₁ = q₂ := hCB_collar q₁ q₂ (hq1_ge hp₁) hEq
    have hm1 : ‖flipV0_2D (radZoom2D 42 p₁.1.1)‖ < 5 / 4 := by
      rw [norm_flipV0_2D]
      have hle := (radZoom2D_norm_le_one_iff ha42 _).mpr (mem_closedBall_zero_iff.mp p₁.1.2)
      linarith only [hle]
    have hm2 : ‖flipV0_2D (radZoom2D 42 p₂.1.1)‖ < 5 / 4 := by
      rw [norm_flipV0_2D]
      have hle := (radZoom2D_norm_le_one_iff ha42 _).mpr (mem_closedBall_zero_iff.mp p₂.1.2)
      linarith only [hle]
    rcases fin2_cases k with rfl | rfl
    · simp only [↓reduceIte] at hq1_f hq2_f
      have hu_eq : -(mobiusNeg2D (flipV0_2D (radZoom2D 42 p₁.1.1))) =
          -(mobiusNeg2D (flipV0_2D (radZoom2D 42 p₂.1.1))) := by
        rw [← hq1_f.1, ← hq2_f.1, hq_eq]
      have hu : p₁.1 = p₂.1 := Subtype.ext (hrz_inj (hfl_inj (by
        have hi := congrArg mobiusNeg2D (neg_injective hu_eq)
        rwa [mobiusNeg2D_invol (by linarith only [hm1]), mobiusNeg2D_invol (by linarith only [hm2])] at hi)))
      have hv : p₁.2 = p₂.2 := Subtype.ext (by
        ext i; rcases fin2_cases i with rfl | rfl
        · have h0 : (q₁.2 : Euc2) 0 = (q₂.2 : Euc2) 0 := by rw [hq_eq]
          rw [hq1_f.2.1, hq2_f.2.1] at h0
          exact mul_left_cancel₀ symRhoB_pos.ne' (by linarith only [h0])
        · have h1' : (q₁.2 : Euc2) 1 = (q₂.2 : Euc2) 1 := by rw [hq_eq]
          rw [hq1_f.2.2, hq2_f.2.2] at h1'
          exact mul_left_cancel₀ symRhoB_pos.ne' (by linarith only [h1']))
      exact Prod.ext hu hv
    · simp only [Fin.reduceEq, ↓reduceIte] at hq1_f hq2_f
      have hu_eq : -(mobiusPos2D (flipV0_2D (radZoom2D 42 p₁.1.1))) =
          -(mobiusPos2D (flipV0_2D (radZoom2D 42 p₂.1.1))) := by
        rw [← hq1_f.1, ← hq2_f.1, hq_eq]
      have hu : p₁.1 = p₂.1 := Subtype.ext (hrz_inj (hfl_inj (by
        have hi := congrArg mobiusPos2DInv (neg_injective hu_eq)
        rwa [mobiusPos2D_leftInv hm1, mobiusPos2D_leftInv hm2] at hi)))
      have hv : p₁.2 = p₂.2 := Subtype.ext (by
        ext i; rcases fin2_cases i with rfl | rfl
        · have h0 : (q₁.2 : Euc2) 0 = (q₂.2 : Euc2) 0 := by rw [hq_eq]
          rw [hq1_f.2.1, hq2_f.2.1] at h0
          exact mul_left_cancel₀ symRhoB_pos.ne' (by linarith only [h0])
        · have h1' : (q₁.2 : Euc2) 1 = (q₂.2 : Euc2) 1 := by rw [hq_eq]
          rw [hq1_f.2.2, hq2_f.2.2] at h1'
          exact mul_left_cancel₀ symRhoB_pos.ne' (by linarith only [h1']))
      exact Prod.ext hu hv
  have hD_collar_disj : ∀ k l : Fin 2, k ≠ l →
      Disjoint ((D_k k).disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖})
        (Set.range (D_k l).disc.framing) := by
    intro k l hkl; rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hqEq⟩
    obtain ⟨qp, hqp_eq, hqp_ge, hqp_bd, _⟩ := hDk_coord k p
    obtain ⟨qq, hqq_eq, _, hqq_bd, _⟩ := hDk_coord l q
    rw [hqp_eq, hqq_eq] at hqEq
    have hEq := hCB_collar qp qq (hqp_ge hp) hqEq.symm
    rw [hEq] at hqp_bd
    rcases fin2_cases k with rfl | rfl <;>
      rcases fin2_cases l with rfl | rfl
    · exact absurd rfl hkl
    · simp only [↓reduceIte, Fin.reduceEq] at hqp_bd hqq_bd; linarith only [hqp_bd, hqq_bd]
    · simp only [↓reduceIte, Fin.reduceEq] at hqp_bd hqq_bd; linarith only [hqp_bd, hqq_bd]
    · exact absurd rfl hkl
  have hD_open_disj : ∀ k : Fin 2,
      Disjoint ((D_k k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (F_base '' (handleToEuc4 '' K_arch)) := fun k => by
    rw [Set.disjoint_left]; rintro _ hyD ⟨z, hz, rfl⟩
    have hm := hKarch_map z hz
    exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt (hDk_open_sub k hyD)) (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1, rfl⟩))
  -- Open seam zone `W_seam` preserving `SymTorusInvariant R_tube ∧ v₀ < -1/6 ∧ θ₀ < -1/2 ∧ 1/32 < ‖archRoofY - e₀‖`!
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧
      (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧ 1 / 32 < ‖archRoofY w - torusBaseE0‖}
  have hWseam_open : IsOpen W_seam := by
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hrf : ContinuousOn (fun w => ‖archRoofY w - torusBaseE0‖) torusThickOpenDom :=
      (continuousOn_archRoofY.sub continuousOn_const).norm
    have hEq : W_seam = W_tor ∩ {w | SymTorusInvariant R_tube w} ∩
        (torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | 1 / 32 < ‖archRoofY w - torusBaseE0‖}) := by
      ext w; simp only [W_seam, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hW, hS, h1, hθ, h2⟩ => ⟨⟨⟨⟨hW, hS⟩, hS.1, h1⟩, hS.1, hθ⟩, hS.1, h2⟩,
        fun ⟨⟨⟨⟨hW, hS⟩, _, h1⟩, _, hθ⟩, _, h2⟩ => ⟨hW, hS, h1, hθ, h2⟩⟩
    rw [hEq]
    exact (((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hrf.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hVseam_k : ∀ k : Fin 2, Set.range (b_k k).map ⊆ V_seam := fun k => by
    rintro _ ⟨p, rfl⟩
    have hsubB : (b_k k).map p ∈ Set.range (S.toThickened.basisB j).map := by
      fin_cases k <;> exact ⟨_, rfl⟩
    refine ⟨hVamb_basisB hsubB, ?_⟩
    rw [hb_k_eq k p]
    have hmemK : affDisc4D (c k) (r k) (handleToEuc4 p.1) ∈ handleToEuc4 '' K_arch := by
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hu_le : ‖c k + r k • p.1.1.1‖ ≤ 1 := by
        calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
          _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), hp1, mul_one]
          _ ≤ 1 := (hc_in k).le
      let q : StandardHandle := (⟨c k + r k • p.1.1.1, mem_closedBall_zero_iff.mpr hu_le⟩, p.1.2)
      refine ⟨q, fun l => ?_, by simp [q, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      by_cases hlk : l = k
      · subst hlk; dsimp [q]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l), hp1, mul_one]
      · have htri : ‖c l - c k‖ ≤ ‖c k + r k • p.1.1.1 - c l‖ + ‖r k • p.1.1.1‖ := by
          rw [show c l - c k = r k • p.1.1.1 - (c k + r k • p.1.1.1 - c l) by abel]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        have hsep := hc_disj hlk
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), hp1, mul_one] at htri
        dsimp [q]; linarith only [htri, hsep]
    have hm := hKarch_map _ hmemK
    have htb := archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1
    have hnorm_u_lt : ‖(euc4ToEuc2Prod (affDisc4D (c k) (r k) (handleToEuc4 p.1))).1‖ < 1 := by
      simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
        _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ < 1 := hc_in k
    have hroof_gt : 1 / 32 < ‖archRoofY (archMap4D symCs (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))) - torusBaseE0‖ := by
      by_cases hr : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖ ∧
          ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖ ≤ 9 / 8
      · rw [htb.2.2.2.2.2.1 hr.1 hr.2, hm.2.2.2.2]
        have hpos_u : 0 < ‖(euc4ToEuc2Prod (affDisc4D (c k) (r k) (handleToEuc4 p.1))).1‖ := norm_pos_iff.mpr hm.1
        rw [lt_div_iff₀ (by positivity)]
        linarith only [hnorm_u_lt]
      · have hoff : ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖ < 7 / 8 ∨
            9 / 8 < ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖ := by
          by_cases h1 : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1)))).1‖
          · exact Or.inr (lt_of_not_ge fun h2 => hr ⟨h1, h2⟩)
          · exact Or.inl (lt_of_not_ge h1)
        linarith only [htb.2.2.2.2.2.2 hoff]
    exact ⟨_, ⟨htor_sub_W htb.1, archMap4D_symTorusInvariant_of_roof_gt hR_le hm.2.1 hm.2.2.1 hm.2.2.2.1 hroof_gt,
      by linarith only [htb.2.2.2.1], archMap4D_theta0_lt hm.2.1 hm.2.2.1 hm.2.2.2.1, hroof_gt⟩, rfl⟩
  have hbar_roof : ∀ p : attachingRegion,
      archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1)) ∈ modelPuncturedTorus4D ∧
      ‖archRoofY (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))) - torusBaseE0‖ = 1 / 32 := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hny_lo : 31 / 32 ≤ ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-(1 / 32 : ℝ) • p.1.1.1)
      have hsub : torusBaseE0 - (-(1 / 32 : ℝ) • p.1.1.1) = torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1 := by
        rw [neg_smul, sub_neg_eq_add]
      rw [hsub, norm_torusBaseE0, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one] at htri
      linarith only [htri]
    have hny_hi : ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ ≤ 33 / 32 := by
      calc ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ ≤ ‖torusBaseE0‖ + ‖(1 / 32 : ℝ) • p.1.1.1‖ := norm_add_le _ _
        _ = 1 + 1 / 32 := by rw [norm_torusBaseE0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
        _ = 33 / 32 := by norm_num
    have htb := archMap4D_sym_bounds (z := euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hny_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hny_hi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp2)
    refine ⟨htb.1, ?_⟩
    rw [htb.2.2.2.2.2.1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hny_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hny_hi]),
      euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
  have hVseam_b : Disjoint V_seam (Set.range b_arch.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨w, hw, rfl⟩⟩ ⟨p, hpb⟩
    rw [hb_arch p] at hpb
    have hwEq := htor_injW hw.1 (htor_sub_W (hbar_roof p).1) hpb.symm
    linarith only [hw.2.2.2.2, hwEq ▸ (hbar_roof p).2]
  -- Separate `range (b_k 0).map` and `range (b_k 1).map` into pairwise disjoint open `V_k ⊆ V_seam \ Z_ext`!
  have hbk_pw : Pairwise (fun k l : Fin 2 => Disjoint (Set.range (b_k k).map) (Set.range (b_k l).map)) := by
    intro k l hkl
    refine (hD_collar_disj k l hkl).mono ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨p.1, by change 1 / 2 ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num,
        (D_k k).disc.agrees_boundary p⟩
    · rintro _ ⟨p, rfl⟩; exact ⟨p.1, (D_k l).disc.agrees_boundary p⟩
  have hbk_torNeg : ∀ k : Fin 2, Set.range (b_k k).map ⊆
      S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) := by
    rintro k _ ⟨p, rfl⟩
    rw [hb_k_eq k p]
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hmemK : affDisc4D (c k) (r k) (handleToEuc4 p.1) ∈ handleToEuc4 '' K_arch := by
      have hu_le : ‖c k + r k • p.1.1.1‖ ≤ 1 := by
        calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
          _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), hp1, mul_one]
          _ ≤ 1 := (hc_in k).le
      let q : StandardHandle := (⟨c k + r k • p.1.1.1, mem_closedBall_zero_iff.mpr hu_le⟩, p.1.2)
      refine ⟨q, fun l => ?_, by simp [q, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      by_cases hlk : l = k
      · subst hlk; dsimp [q]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l), hp1, mul_one]
      · have htri : ‖c l - c k‖ ≤ ‖c k + r k • p.1.1.1 - c l‖ + ‖r k • p.1.1.1‖ := by
          rw [show c l - c k = r k • p.1.1.1 - (c k + r k • p.1.1.1 - c l) by abel]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        have hsep := hc_disj hlk
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), hp1, mul_one] at htri
        dsimp [q]; linarith only [htri, hsep]
    have hm := hKarch_map _ hmemK
    have htb := archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1
    have hv0_lt : (torusThickInvV (archMap4D symCs (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1))))) 0 < -(1 / 6 : ℝ) := by
      linarith only [htb.2.2.2.1]
    exact ⟨archMap4D symCs (hArch4D (affDisc4D (c k) (r k) (handleToEuc4 p.1))), ⟨htb.1, hv0_lt⟩, rfl⟩
  obtain ⟨U_k, hUk_open, hbk_Uk, hUk_sub, hUk_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact (fun k : Fin 2 => Set.range (b_k k).map)
      (V_seam \ Z_ext) (hVseam_open.sdiff hZext_cl)
      (fun k => isCompact_range (b_k k).isEmbedding.continuous)
      (fun k => fun _ hx => ⟨hVseam_k k hx, fun hz => Set.disjoint_left.mp hZext_torNeg (hbk_torNeg k hx) hz⟩)
      hbk_pw
  let V_k : Fin 2 → Set M := fun k =>
    U_k k \ (⋃ l : {l : Fin 2 // l ≠ k}, Set.range (D_k l.1).disc.framing)
  have hVk_open : ∀ k : Fin 2, IsOpen (V_k k) := fun k =>
    (hUk_open k).sdiff (isClosed_iUnion_of_finite fun l : {l : Fin 2 // l ≠ k} =>
      (isCompact_range (D_k l.1).disc.framing.continuous).isClosed)
  have hVk_seam : ∀ k : Fin 2, Set.range (b_k k).map ⊆ V_k k := fun k _ hx => by
    refine ⟨hbk_Uk k hx, ?_⟩
    intro hu; rcases mem_iUnion.mp hu with ⟨⟨l, hlk⟩, hl⟩
    rcases hx with ⟨p, rfl⟩
    exact Set.disjoint_left.mp (hD_collar_disj k l hlk.symm)
      ⟨p.1, by change 1 / 2 ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num,
        (D_k k).disc.agrees_boundary p⟩ hl
  have hVk_sub_Vseam : ∀ k : Fin 2, V_k k ⊆ V_seam \ Z_ext := fun k => sdiff_subset.trans (hUk_sub k)
  obtain ⟨D, _, _, _, _, hD_rng, hD_exact, hD_noncore_inj⟩ :=
    glueCapsIntoPuncturedBase4D_exact c r hr0 hc_in hc_disj
      F_base U_M hUM_open hFM_cd hFM_bij hFM_dom hFM_inj hFM_K hFM_b
      b_k hb_k_eq D_k hD_open_disj hD_collar_inj hD_collar_disj
      V_k hVk_open hVk_seam (fun k => (hVamb_K.mono_left inter_subset_left).mono_left
        ((hVk_sub_Vseam k).trans sdiff_subset))
      (fun k l hkl => (hUk_pw hkl).mono sdiff_subset sdiff_subset)
      (fun k l hkl => Set.disjoint_left.mpr fun _ hx hl => hx.2 (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hl⟩))
  -- Check `archMap4D symCs (hArch4D (handleToEuc4 p))` satisfies `SymTorusInvariant R_tube` for all `p ∈ K_arch`!
  have hKarch_inv : ∀ p ∈ K_arch,
      SymTorusInvariant R_tube (archMap4D symCs (hArch4D (handleToEuc4 p))) ∧
      (‖(p.1 : Euc2)‖ < 1 →
        (torusThickInvV (archMap4D symCs (hArch4D (handleToEuc4 p)))) 0 < -(1 / 6 : ℝ) ∧
        1 / 32 < ‖archRoofY (archMap4D symCs (hArch4D (handleToEuc4 p))) - torusBaseE0‖) := fun p hp => by
    have hm := hKarch_map (handleToEuc4 p) ⟨p, hp, rfl⟩
    have htb := archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1
    have hpu : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ = ‖(p.1 : Euc2)‖ := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hroof_ge : 1 / 32 ≤ ‖archRoofY (archMap4D symCs (hArch4D (handleToEuc4 p))) - torusBaseE0‖ := by
      by_cases hr : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ ∧
          ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ ≤ 9 / 8
      · rw [htb.2.2.2.2.2.1 hr.1 hr.2, hm.2.2.2.2, hpu]
        rw [le_div_iff₀ (by have := norm_pos_iff.mpr hm.1; rw [hpu] at this; positivity)]
        linarith only [mem_closedBall_zero_iff.mp p.1.2]
      · have hoff : ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ < 7 / 8 ∨
            9 / 8 < ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ := by
          by_cases h1 : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖
          · exact Or.inr (lt_of_not_ge fun h2 => hr ⟨h1, h2⟩)
          · exact Or.inl (lt_of_not_ge h1)
        linarith only [htb.2.2.2.2.2.2 hoff]
    have hinv : SymTorusInvariant R_tube (archMap4D symCs (hArch4D (handleToEuc4 p))) := by
      by_cases hgt : 1 / 32 < ‖archRoofY (archMap4D symCs (hArch4D (handleToEuc4 p))) - torusBaseE0‖
      · exact archMap4D_symTorusInvariant_of_roof_gt hR_le hm.2.1 hm.2.2.1 hm.2.2.2.1 hgt
      · -- On `‖archRoofY - e₀‖ = 1/32`, `R_tube / 3 ≤ 1/3072 < 1/32` so still disjoint from shaft!
        have heq32 : ‖archRoofY (archMap4D symCs (hArch4D (handleToEuc4 p))) - torusBaseE0‖ = 1 / 32 :=
          le_antisymm (not_lt.mp hgt) hroof_ge
        refine ⟨htb.2.1, fun _ => htb.2.2.1, ?_, fun h => htb.2.2.2.2.1 ⟨h.2.1, h.2.2⟩,
          fun _ => by linarith only [htb.2.2.2.1], fun h => by linarith only [htb.2.2.2.1, h.2.2]⟩
        rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
        have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube / 3 := by
          have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
        have hβ_abs : |(euc4ToEuc2Prod q).1 1| ≤ R_tube / 3 := by
          have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
        have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
          nlinarith only [hsq, norm_nonneg torusAntiE0]
        have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
        have hroof_q : archRoofY (torusLocalChart4D q) =
            (1 + 8 * archHeight * (euc4ToEuc2Prod q).1 0) • rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0 := by
          unfold archRoofY torusLocalChart4D; rw [hinv_q.1, hinv_q.2.1]
          simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
            add_zero, neg_neg]
          have hpi := Real.two_le_pi
          rw [Real.arcsin_sin (by linarith only [(abs_le.mp hα_abs).1, hR_le, hpi])
            (by linarith only [(abs_le.mp hα_abs).2, hR_le, hpi])]
        rw [← hEq, hroof_q] at heq32
        set α := (euc4ToEuc2Prod q).1 0; set β := (euc4ToEuc2Prod q).1 1
        have hsplit : (1 + 8 * archHeight * α) • rotAngle2D β torusBaseE0 - torusBaseE0 =
            (8 * archHeight * α) • rotAngle2D β torusBaseE0 + (rotAngle2D β torusBaseE0 - torusBaseE0) := by
          rw [add_smul, one_smul]; abel
        rw [hsplit] at heq32
        have ht1 : ‖(8 * archHeight * α) • rotAngle2D β torusBaseE0‖ ≤ 8 * (R_tube / 3) := by
          rw [norm_smul, hφ1, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num),
            abs_of_pos (by linarith only [archHeight_bounds.1])]
          nlinarith only [archHeight_bounds.1, archHeight_bounds.2, hα_abs, abs_nonneg α]
        have ht2 : ‖rotAngle2D β torusBaseE0 - torusBaseE0‖ ≤ R_tube / 3 := by
          have hsq : ‖rotAngle2D β torusBaseE0 - torusBaseE0‖ ^ 2 ≤ (R_tube / 3) ^ 2 := by
            rw [euc2_norm_sq_expand]
            simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
              mul_one, mul_zero, sub_zero, add_zero]
            have hcs := Real.cos_sq_add_sin_sq β
            have hcos := Real.one_sub_sq_div_two_le_cos (x := β)
            have hβ2 : β ^ 2 ≤ (R_tube / 3) ^ 2 := by rw [← sq_abs]; nlinarith only [hβ_abs, abs_nonneg β]
            nlinarith only [hcs, hcos, hβ2]
          nlinarith only [hsq, norm_nonneg (rotAngle2D β torusBaseE0 - torusBaseE0), hR_le, abs_nonneg β, hβ_abs]
        have htri := norm_add_le ((8 * archHeight * α) • rotAngle2D β torusBaseE0) (rotAngle2D β torusBaseE0 - torusBaseE0)
        linarith only [heq32, htri, ht1, ht2, hR_le]
    refine ⟨hinv, fun hlt => ⟨by linarith only [htb.2.2.2.1], ?_⟩⟩
    by_cases hr : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ ∧
        ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ ≤ 9 / 8
    · rw [htb.2.2.2.2.2.1 hr.1 hr.2, hm.2.2.2.2, hpu]
      rw [lt_div_iff₀ (by have := norm_pos_iff.mpr hm.1; rw [hpu] at this; positivity)]
      linarith only [hlt]
    · have hoff : ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ < 7 / 8 ∨
          9 / 8 < ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖ := by
        by_cases h1 : 7 / 8 ≤ ‖(euc4ToEuc2Prod (hArch4D (handleToEuc4 p))).1‖
        · exact Or.inr (lt_of_not_ge fun h2 => hr ⟨h1, h2⟩)
        · exact Or.inl (lt_of_not_ge h1)
      linarith only [htb.2.2.2.2.2.2 hoff]
  have hc_eq : c = archHoleCenter := rfl
  have hr_eq : r = archHoleRadius := rfl
  refine ⟨D, ?_, ?_, ?_, hD_noncore_inj, ?_, ?_, ?_, ?_⟩
  · refine hD_rng.trans ?_
    rintro y ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hDk) | hVk)
    · have hm := hKarch_map _ ⟨p, hp, rfl⟩
      exact Or.inl ⟨_, ⟨htor_sub_W (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1, (hKarch_inv p hp).1⟩, rfl⟩
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      exact Or.inr (hDk_rng_sub k hk)
    · rcases mem_iUnion.mp hVk with ⟨k, hk⟩
      rcases (hVk_sub_Vseam k hk).1 with ⟨_, ⟨w, hw, rfl⟩⟩
      exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hDk) | hVk)
    · have hm := hKarch_map _ ⟨p, hp, rfl⟩
      exact Or.inl (Or.inl ⟨_, (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1, rfl⟩)
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      exact Or.inl (Or.inr (hDk_rng_sub k hk))
    · rcases mem_iUnion.mp hVk with ⟨k, hk⟩
      exact Or.inr (hVk_sub_Vseam k hk).1.1
  · rintro y hyOpen
    have hyRng : y ∈ Set.range D.disc.framing := by rcases hyOpen with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hD_rng hyRng with (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hDk) | hVk
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · have hm := hKarch_map _ ⟨p, hp, rfl⟩
        exact Or.inl ⟨_, ⟨htor_sub_W (archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1).1,
          (hKarch_inv p hp).1, ((hKarch_inv p hp).2 hlt).1, archMap4D_theta0_lt hm.2.1 hm.2.2.1 hm.2.2.2.1,
          ((hKarch_inv p hp).2 hlt).2⟩, rfl⟩
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact False.elim (Set.disjoint_left.mp D.open_disj_bdy hyOpen ⟨q, (hFM_b q).symm⟩)
    · rcases mem_iUnion.mp hDk with ⟨k, ⟨q, hqEq⟩⟩
      by_cases hlt : ‖(q.1 : Euc2)‖ < 1
      · exact Or.inr (hDk_open_sub k ⟨q, mem_ball_zero_iff.mpr hlt, hqEq⟩)
      · have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hlt)
        let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        have hbEq : y = (b_k k).map qa := hqEq.symm.trans ((D_k k).disc.agrees_boundary qa)
        exact Or.inl (hVseam_k k ⟨qa, hbEq.symm⟩).2
    · rcases mem_iUnion.mp hVk with ⟨k, hk⟩
      exact Or.inl (hVk_sub_Vseam k hk).1.2
  · intro p hp hz
    rcases hD_rng ⟨p, rfl⟩ with (⟨_, ⟨q, hq, rfl⟩, hEq⟩ | hDk) | hVk
    · have hm := hKarch_map _ ⟨q, hq, rfl⟩
      have htb := archMap4D_sym_bounds hm.2.1 hm.2.2.1 hm.2.2.2.1
      rw [← hEq] at hz
      have hv0_lt : (torusThickInvV (archMap4D symCs (hArch4D (handleToEuc4 q)))) 0 < -(1 / 6 : ℝ) := by
        linarith only [htb.2.2.2.1]
      exact Set.disjoint_left.mp hZext_torNeg ⟨archMap4D symCs (hArch4D (handleToEuc4 q)), ⟨htb.1, hv0_lt⟩, rfl⟩ hz
    · rcases mem_iUnion.mp hDk with ⟨k, ⟨q, hqEq⟩⟩
      by_cases hql : 1 / 2 ≤ ‖(q.1 : Euc2)‖
      · by_cases hq_lt1 : ‖(q.1 : Euc2)‖ < 1
        · obtain ⟨qq, hqq_eq, hqq_ge, _, hqq_f⟩ := hDk_coord k q
          have hqq_lt1 : ‖(qq.1 : Euc2)‖ < 1 := by
            have hrz_lt : ‖radZoom2D 42 q.1.1‖ < 1 := (radZoom2D_norm_lt_one_iff ha42 _).mpr hq_lt1
            have hfl_lt : ‖flipV0_2D (radZoom2D 42 q.1.1)‖ < 1 := by rwa [norm_flipV0_2D]
            rcases fin2_cases k with rfl | rfl
            · simp only [↓reduceIte] at hqq_f
              rw [hqq_f.1, norm_neg]
              exact (mobiusNeg2D_norm_lt_one_iff (by linarith only [hfl_lt])).mpr hfl_lt
            · simp only [Fin.reduceEq, ↓reduceIte] at hqq_f
              rw [hqq_f.1, norm_neg]
              exact (mobiusPos2D_norm_lt_one_iff (by linarith only [hfl_lt])).mpr hfl_lt
          rw [← hqEq, hqq_eq] at hz
          exact Set.disjoint_left.mp hZext_CBcol ⟨qq, ⟨hqq_ge hql, hqq_lt1⟩, rfl⟩ hz
        · have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hq_lt1)
          let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
          rw [← hqEq, (D_k k).disc.agrees_boundary qa] at hz
          exact Set.disjoint_left.mp hZext_torNeg (hbk_torNeg k ⟨qa, rfl⟩) hz
      · push Not at hql
        have hp'_in : ‖c k + r k • q.1.1‖ ≤ 1 := by
          calc ‖c k + r k • q.1.1‖ ≤ ‖c k‖ + ‖r k • q.1.1‖ := norm_add_le _ _
            _ = ‖c k‖ + r k * ‖(q.1 : Euc2)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
            _ ≤ ‖c k‖ + r k := by nlinarith only [hr0 k, hql]
            _ ≤ 1 := (hc_in k).le
        let p' : StandardHandle := (⟨c k + r k • q.1.1, mem_closedBall_zero_iff.mpr hp'_in⟩, q.2)
        have hdist_lt : ‖(p'.1 : Euc2) - c k‖ < (1 / 2 : ℝ) * r k := by
          change ‖c k + r k • q.1.1 - c k‖ < _
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
          nlinarith only [hr0 k, hql]
        have hDp' : D.disc.framing p' = (D_k k).disc.framing q := by
          rw [← D.disc.extMap_eq p', (hD_exact k (handleToEuc4 p')
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hdist_lt)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.2.2)).self_of_nhds,
            ← (D_k k).disc.extMap_eq q]
          congr 1; unfold affDisc4DInv handleToEuc4
          simp only [p', euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul,
            inv_mul_cancel₀ (hr0 k).ne', one_smul]
        have hp_eq := hD_noncore_inj p p' hp (hqEq.symm.trans hDp'.symm)
        rw [hp_eq, ← hc_eq, ← hr_eq] at hp; linarith only [hp k, hdist_lt]
    · rcases mem_iUnion.mp hVk with ⟨k, hk⟩
      exact (hVk_sub_Vseam k hk).2 hz
  · intro p hp k
    rw [← hc_eq, ← hr_eq]
    rcases fin2_cases k with rfl | rfl
    · have htri := norm_sub_norm_le (p.1 : Euc2) (c 0)
      change (1 / 2 : ℝ) * (1 / 48) ≤ ‖(p.1 : Euc2) - c 0‖; linarith only [htri, hp, hc_norm0]
    · have htri := norm_sub_norm_le (p.1 : Euc2) (c 1)
      change (1 / 2 : ℝ) * (3 / 80) ≤ ‖(p.1 : Euc2) - c 1‖; linarith only [htri, hp, hc_norm1]
  · intro k u hu
    rw [← hc_eq, ← hr_eq] at hu
    have hev4 := hD_exact k (euc2ProdToEuc4 (u, 0))
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu)
      (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
    have hcont0 : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    have hev1 : discCoreMap4D D.disc =ᶠ[𝓝 u] fun x =>
        discCoreMap4D (D_k k).disc ((r k)⁻¹ • (x - c k)) :=
      (hcont0.continuousAt.tendsto.eventually hev4).mono fun x hx => by
        simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hx
    have hw_norm : ‖(r k)⁻¹ • (u - c k)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr0 k), inv_mul_le_iff₀ (hr0 k)]
      linarith only [hu, hr0 k]
    have hrz_norm : ‖radZoom2D 42 ((r k)⁻¹ • (u - c k))‖ ≤ 1 :=
      (radZoom2D_norm_le_one_iff ha42 _).mpr hw_norm
    have hfl_norm : ‖flipV0_2D (radZoom2D 42 ((r k)⁻¹ • (u - c k)))‖ ≤ 1 := by
      rwa [norm_flipV0_2D]
    have hlin_cont : Continuous (fun x : Euc2 => radZoom2D 42 ((r k)⁻¹ • (x - c k))) :=
      (contDiff_radZoom2D ha42).continuous.comp
        (by exact Continuous.const_smul (continuous_id.sub continuous_const) (r k)⁻¹)
    rcases fin2_cases k with rfl | rfl
    · have hev_fl := discCoreMap4D_reparamDiscAuto_ev
        ((D0_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg)
        DiscAuto2D.flipV0 hrz_norm
      have hev_mob := discCoreMap4D_reparamDiscAuto_ev
        (D0_raw.reparamDiscAuto DiscAuto2D.neg) DiscAuto2D.mobiusNeg hfl_norm
      have hmob_norm : ‖mobiusNeg2D (flipV0_2D (radZoom2D 42 ((r 0)⁻¹ • (u - c 0))))‖ ≤ 1 :=
        (mobiusNeg2D_norm_le_one_iff (by linarith only [hfl_norm])).mpr hfl_norm
      have hev_neg := discCoreMap4D_reparamDiscAuto_ev D0_raw DiscAuto2D.neg hmob_norm
      have h1 := hlin_cont.continuousAt.tendsto.eventually hev_fl
      have h2 := (contDiff_flipV0_2D.continuous.comp hlin_cont).continuousAt.tendsto.eventually hev_mob
      have h3 := ((DiscAuto2D.mobiusNeg.contDiffOn_toFun.continuousOn.continuousAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds
          (by change ‖flipV0_2D (radZoom2D 42 ((r 0)⁻¹ • (u - c 0)))‖ < 5 / 4; linarith only [hfl_norm]))).comp
        (contDiff_flipV0_2D.continuous.comp hlin_cont).continuousAt).tendsto.eventually hev_neg
      filter_upwards [hev1, h1, h2, h3] with x hx1 hxf hxm hxn
      simp only [↓reduceIte, ← hc_eq, ← hr_eq]
      rw [hx1]
      change discCoreMap4D D0.disc _ = _
      rw [show discCoreMap4D D0.disc ((r 0)⁻¹ • (x - c 0)) =
            discCoreMap4D D0_pre.disc (radZoom2D 42 ((r 0)⁻¹ • (x - c 0))) from
          congrFun (extSym_radZoom_coreMap_eq D0_pre ha42) _]
      refine (hxf.trans (hxm.trans hxn)).trans ?_
      change C_B.disc.extMap _ = _
      congr 1; simp [flipV4, flipV2, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    · have hev_fl := discCoreMap4D_reparamDiscAuto_ev
        ((D1_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos)
        DiscAuto2D.flipV0 hrz_norm
      have hev_mob := discCoreMap4D_reparamDiscAuto_ev
        (D1_raw.reparamDiscAuto DiscAuto2D.neg) DiscAuto2D.mobiusPos hfl_norm
      have hmob_norm : ‖mobiusPos2D (flipV0_2D (radZoom2D 42 ((r 1)⁻¹ • (u - c 1))))‖ ≤ 1 :=
        (mobiusPos2D_norm_le_one_iff (by linarith only [hfl_norm])).mpr hfl_norm
      have hev_neg := discCoreMap4D_reparamDiscAuto_ev D1_raw DiscAuto2D.neg hmob_norm
      have h1 := hlin_cont.continuousAt.tendsto.eventually hev_fl
      have h2 := (contDiff_flipV0_2D.continuous.comp hlin_cont).continuousAt.tendsto.eventually hev_mob
      have h3 := ((DiscAuto2D.mobiusPos.contDiffOn_toFun.continuousOn.continuousAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds
          (by change ‖flipV0_2D (radZoom2D 42 ((r 1)⁻¹ • (u - c 1)))‖ < 5 / 4; linarith only [hfl_norm]))).comp
        (contDiff_flipV0_2D.continuous.comp hlin_cont).continuousAt).tendsto.eventually hev_neg
      filter_upwards [hev1, h1, h2, h3] with x hx1 hxf hxm hxn
      simp only [Fin.reduceEq, ↓reduceIte, ← hc_eq, ← hr_eq]
      rw [hx1]
      change discCoreMap4D D1.disc _ = _
      rw [show discCoreMap4D D1.disc ((r 1)⁻¹ • (x - c 1)) =
            discCoreMap4D D1_pre.disc (radZoom2D 42 ((r 1)⁻¹ • (x - c 1))) from
          congrFun (extSym_radZoom_coreMap_eq D1_pre ha42) _]
      refine (hxf.trans (hxm.trans hxn)).trans ?_
      change C_B.disc.extMap _ = _
      congr 1; simp [flipV0_4D, flipV4, flipV2, flipV0_2D, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  · intro k p hp
    rw [← hc_eq, ← hr_eq] at hp
    have hq_norm : ‖(r k)⁻¹ • (p.1.1 - c k)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr0 k), inv_mul_le_iff₀ (hr0 k)]
      linarith only [hp, hr0 k]
    let q : StandardHandle := (⟨(r k)⁻¹ • (p.1.1 - c k), mem_closedBall_zero_iff.mpr hq_norm⟩, p.2)
    have hEq : D.disc.framing p = (D_k k).disc.framing q := by
      rw [← D.disc.extMap_eq p, (hD_exact k (handleToEuc4 p)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).self_of_nhds,
        ← (D_k k).disc.extMap_eq q]
      rfl
    rw [hEq]; exact hDk_rng_sub k ⟨q, rfl⟩

end ArchCapCoreExact

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.attachSmoothAnnulus4D_exact
#print axioms Poincare4DModern.Core.torusBendCapThin4D_exact
#print axioms Poincare4DModern.Core.archCapCore4D_exact
