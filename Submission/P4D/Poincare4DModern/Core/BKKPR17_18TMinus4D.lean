import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18MobiusFlip4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 4D Punctured Sphere-Like Grope `T_minus` & Parallel Copies (`BKKPR17_18TMinus4D`)

Implements Section 2.2(b) of Pillar 1B on top of `.olean`-cached `BKKPR17_18MobiusFlip4D`:
- Genuine smooth BKKPR Fig. 17.2 punctured sphere-like grope `puncturedSphereLikeGrope`,
- Embedded meridian cap `linkAnnMeridCap` hitting the `basisB` collar in a unique transverse point,
- `M`-fold strictly pairwise-disjoint parallel copies `puncturedSphereLikeGrope_parallelCopies`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Section 3 — Punctured Sphere-Like Grope `T_minus` & Parallel Copies (BKKPR Fig. 17.2) -/

section PuncturedSphereLikeGropeTMinus

/-- 4D Möbius pair-of-pants coordinate lift `(u, v) ↦ (mobiusPants2D u, v)`. -/
def mobiusPants4D (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (mobiusPants2D (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

lemma mobiusPants4D_contDiffOn :
    ContDiffOn ℝ ∞ mobiusPants4D {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
  euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((contDiffOn_mobiusPants2D.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).prodMk
      euc4SndCLM.contDiff.contDiffOn)

lemma mobiusPants4D_bijective_fderiv {z : Euc4} (hz : (euc4ToEuc2Prod z).1 ≠ 0) :
    Function.Bijective (fderiv ℝ mobiusPants4D z) := by
  let inv4 : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (mobiusPants2DInv (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
  have hopen1 : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ≠ 0} := isOpen_ne.preimage euc4FstCLM.continuous
  have hopen2 : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ≠ torusAntiE0} := isOpen_ne.preimage euc4FstCLM.continuous
  have h1 : DifferentiableAt ℝ mobiusPants4D z :=
    (mobiusPants4D_contDiffOn.contDiffAt (hopen1.mem_nhds hz)).differentiableAt (by simp)
  have hfz : (euc4ToEuc2Prod (mobiusPants4D z)).1 ≠ torusAntiE0 := by
    simpa [mobiusPants4D, euc4ToEuc2Prod_euc2ProdToEuc4] using mobiusPants2D_ne_anti hz
  have h2 : DifferentiableAt ℝ inv4 (mobiusPants4D z) := by
    have hcd : ContDiffOn ℝ ∞ inv4 {w : Euc4 | (euc4ToEuc2Prod w).1 ≠ torusAntiE0} :=
      euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
        ((contDiffOn_mobiusPants2DInv.comp euc4FstCLM.contDiff.contDiffOn fun _ hw => hw).prodMk
          euc4SndCLM.contDiff.contDiffOn)
    exact (hcd.contDiffAt (hopen2.mem_nhds hfz)).differentiableAt (by simp)
  have hcomp : fderiv ℝ inv4 (mobiusPants4D z) ∘L fderiv ℝ mobiusPants4D z = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1]
    have hev : (inv4 ∘ mobiusPants4D) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hopen1.mem_nhds hz) fun w hw => by
        change euc2ProdToEuc4 (mobiusPants2DInv (euc4ToEuc2Prod (mobiusPants4D w)).1, (euc4ToEuc2Prod (mobiusPants4D w)).2) = w
        simp only [mobiusPants4D, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [mobiusPants2D_leftInv hw, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ mobiusPants4D z) := fun v₁ v₂ hv => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hv, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma mobiusPants2D_on_unit_circle {u : Euc2} (hu : ‖u‖ = 1) :
    mobiusPants2D u = torusAntiE0 + (1 / 4 : ℝ) • flipV2 u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hu]; norm_num
  ext i; fin_cases i
  · simp [mobiusPants2D, torusAntiE0, flipV2, hsq]; ring
  · simp [mobiusPants2D, torusAntiE0, flipV2, hsq]; ring

/-- Framed attaching circle `linkAnnMeridBdry` of the meridian disc `‖z - torusAntiE0‖ = 1/4`
on `S.torusMap j ∘ modelLinkingAnnulus4D α ρ`. -/
def linkAnnMeridBdry
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4) :
    FramedDiskBoundary M K := by
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  let f : attachingRegion → M := fun p =>
    S.torusMap j (modelLinkingAnnulus4D α ρ (mobiusPants4D (handleToEuc4 p.1)))
  have hmem_ann : ∀ p : attachingRegion,
      1 / 2 ≤ ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).1‖ ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).2‖ ≤ 1 := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hmp : mobiusPants2D p.1.1.1 = torusAntiE0 + (1 / 4 : ℝ) • flipV2 p.1.1.1 :=
      mobiusPants2D_on_unit_circle hp1
    have hnorm_flip : ‖(1 / 4 : ℝ) • flipV2 p.1.1.1‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV2, hp1, mul_one]
    have hle : ‖mobiusPants2D p.1.1.1‖ ≤ 5 / 4 := by
      rw [hmp]
      calc ‖torusAntiE0 + (1 / 4 : ℝ) • flipV2 p.1.1.1‖
          ≤ ‖torusAntiE0‖ + ‖(1 / 4 : ℝ) • flipV2 p.1.1.1‖ := norm_add_le _ _
        _ = 5 / 4 := by rw [norm_torusAntiE0, hnorm_flip]; norm_num
    have hge : 3 / 4 ≤ ‖mobiusPants2D p.1.1.1‖ := by
      rw [hmp]
      have htri := norm_sub_norm_le torusAntiE0 (-((1 / 4 : ℝ) • flipV2 p.1.1.1))
      rw [sub_neg_eq_add, norm_torusAntiE0, norm_neg, hnorm_flip] at htri
      linarith
    simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨by linarith, by linarith, mem_closedBall_zero_iff.mp p.1.2.2⟩
  have hcont : Continuous f := by
    have h1 : Continuous (fun p : attachingRegion => mobiusPants4D (handleToEuc4 p.1)) := by
      change Continuous (mobiusPants4D ∘ fun p : attachingRegion => handleToEuc4 p.1)
      refine mobiusPants4D_contDiffOn.continuousOn.comp_continuous
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => ?_
      change (euc4ToEuc2Prod (handleToEuc4 p.1)).1 ≠ 0
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
    have h2 : Continuous (fun p : attachingRegion => modelLinkingAnnulus4D α ρ (mobiusPants4D (handleToEuc4 p.1))) := by
      change Continuous (modelLinkingAnnulus4D α ρ ∘ fun p : attachingRegion => mobiusPants4D (handleToEuc4 p.1))
      exact (modelLinkingAnnulus4D_contDiffOn α ρ).continuousOn.comp_continuous h1 fun p => by
        change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).1‖
        linarith [(hmem_ann p).1]
    exact ContinuousOn.comp_continuous (S.contMDiffOn_torusMap j).continuousOn h2 fun p =>
      S.torus_subset_dom j (modelLinkingAnnulus4D_mem_torus hαabs hρ0 hρ32 (hmem_ann p).1 (hmem_ann p).2.1 (hmem_ann p).2.2)
  have hinj : Function.Injective f := fun p₁ p₂ hEq => by
    have htor1 := modelLinkingAnnulus4D_mem_torus hαabs hρ0 hρ32 (hmem_ann p₁).1 (hmem_ann p₁).2.1 (hmem_ann p₁).2.2
    have htor2 := modelLinkingAnnulus4D_mem_torus hαabs hρ0 hρ32 (hmem_ann p₂).1 (hmem_ann p₂).2.1 (hmem_ann p₂).2.2
    have h1 := S.injOn_torus j htor1 htor2 hEq
    have h2 := modelLinkingAnnulus4D_injOn hα0 hα hρ0 hρ (hmem_ann p₁) (hmem_ann p₂) h1
    have hfst := congrArg (fun w => (euc4ToEuc2Prod w).1) h2
    have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) h2
    simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
    have hu : (p₁.1.1 : Euc2) = p₂.1.1.1 := by
      have := congrArg mobiusPants2DInv hfst
      rwa [mobiusPants2D_leftInv (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p₁.2]; norm_num)),
        mobiusPants2D_leftInv (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p₂.2]; norm_num))] at this
    exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hsnd))
  have : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed attachingRegion :=
      (isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  exact
    { map := f
      isEmbedding := (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := by
        have hsub : Set.range f ⊆ S.torusMap j '' modelPuncturedTorus4D := by
          rintro _ ⟨p, rfl⟩
          exact ⟨_, modelLinkingAnnulus4D_mem_torus hαabs hρ0 hρ32 (hmem_ann p).1 (hmem_ann p).2.1 (hmem_ann p).2.2, rfl⟩
        exact S.toThickened.disjoint_K.mono_left (hsub.trans (by
          rw [S.thickening_eq]; exact subset_union_of_subset_right (subset_iUnion (fun i => S.torusMap i '' modelPuncturedTorus4D) j) _)) }

private lemma differentiableAt_chart_comp_of_contMDiffAt
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {x : Euc4} (hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f x) :
    DifferentiableAt ℝ (chartAt Euc4 (f x) ∘ f) x := by
  have hch := (contMDiffAt_iff.mp hcd).2
  simpa [modelWithCornersSelf_coe, Function.comp_def] using
    (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])

private lemma dist_sq_euc2ProdToEuc4 (z : Euc4) (u v : Euc2) :
    dist z (euc2ProdToEuc4 (u, v)) ^ 2 = ‖(euc4ToEuc2Prod z).1 - u‖ ^ 2 + ‖(euc4ToEuc2Prod z).2 - v‖ ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
  simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
    mkEuc2_apply_0, mkEuc2_apply_1]
  ring

private lemma modelLinkingAnnulus4D_anti_zero (α ρ : ℝ) :
    modelLinkingAnnulus4D α ρ (euc2ProdToEuc4 (torusAntiE0, 0)) =
      torusThickMap torusAntiE0 torusAntiE0 ((3 / 4 : ℝ) • torusAntiE0) := by
  have hrot : rotAngle2D Real.pi torusBaseE0 = torusAntiE0 := by
    rw [rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [torusAntiE0, Real.cos_pi, Real.sin_pi]
  dsimp only [modelLinkingAnnulus4D]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusAntiE0, inv_one, one_smul]
  have hv0 : ((0 : Euc2) 0) = 0 := rfl
  have hv1 : ((0 : Euc2) 1) = 0 := rfl
  rw [hv0, hv1]
  have hφ : (1 / 8 : ℝ) * (2 * (1 - 1)) * (Real.sin α + ρ * 0) = 0 := by ring
  have hψ : Real.pi * (1 - 2 * (1 - 1)) - 1 / 8 * ρ * 0 = Real.pi := by ring
  have hrad : (1 : ℝ) - 1 / 4 * (1 - (2 * (1 - 1)) ^ 2) * (1 + 1 / 2 * ρ * 0) = 3 / 4 := by ring
  rw [hφ, hψ, hrad, rotAngle2D_zero, hrot]

/-- Embedded meridian cap `linkAnnMeridCap` (`‖z - torusAntiE0‖ ≤ 1/4`) spanning `linkAnnMeridBdry`
and meeting the inward radial collar of `basisB j` in the UNIQUE point `z = torusAntiE0, v = 0`! -/
def linkAnnMeridCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4) :
    { D : SmoothCap4D (linkAnnMeridBdry S j hα0 hα hρ0 hρ) //
      Set.InjOn D.disc.framing Set.univ ∧
      Set.range D.disc.framing =
        S.torusMap j '' (modelLinkingAnnulus4D α ρ ''
          {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∧
      D.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        S.torusMap j (torusThickMap torusAntiE0 torusAntiE0 ((3 / 4 : ℝ) • torusAntiE0)) ∧
      (∀ (x : ClosedD2) (φ : BoundaryS1) (r : ℝ), 1 / 2 ≤ r → r ≤ 1 →
        D.disc.core x = S.torusMap j (torusThickMap torusAntiE0 φ.1 (r • torusAntiE0)) →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ φ.1 = torusAntiE0 ∧ r = 3 / 4) } := by
  classical
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  -- Smooth map `affMerid (u, v) = (torusAntiE0 + (1/4) • flipV2 u, v)`
  let affMerid : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (torusAntiE0 + (1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let affMeridInv : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((4 : ℝ) • flipV2 ((euc4ToEuc2Prod w).1 - torusAntiE0), (euc4ToEuc2Prod w).2)
  have haff_cd : ContDiff ℝ ∞ affMerid :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const.add ((contDiff_flipV2.comp euc4FstCLM.contDiff).const_smul (1 / 4 : ℝ))).prodMk
        euc4SndCLM.contDiff)
  have haffInv_cd : ContDiff ℝ ∞ affMeridInv :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_flipV2.comp (euc4FstCLM.contDiff.sub contDiff_const)).const_smul (4 : ℝ)).prodMk
        euc4SndCLM.contDiff)
  have haff_left : ∀ z, affMeridInv (affMerid z) = z := fun z => by
    dsimp only [affMeridInv, affMerid]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
    have hsm : flipV2 ((1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1) = (1 / 4 : ℝ) • (euc4ToEuc2Prod z).1 := by
      change flipV2CLM ((1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1) = _
      rw [map_smul]; change (1 / 4 : ℝ) • flipV2 (flipV2 (euc4ToEuc2Prod z).1) = _; rw [flipV2_invol]
    rw [hsm, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have haff_bij : ∀ z, Function.Bijective (fderiv ℝ affMerid z) := fun z => by
    have h1 := (haff_cd.differentiable (by simp)) z
    have h2 := (haffInv_cd.differentiable (by simp)) (affMerid z)
    have hcomp : fderiv ℝ affMeridInv (affMerid z) ∘L fderiv ℝ affMerid z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z h2 h1, show affMeridInv ∘ affMerid = id from funext haff_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ affMerid z) := fun v₁ v₂ hv => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hv, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- By compactness of `K_disc`, there is `δ_m ∈ (0, 1/16]` so `{‖u‖ ≤ 1 + 2*δ_m, ‖v‖ ≤ 1 + 2*δ_m}` maps into `S.torusOpenDom j`!
  let G_loc : Euc4 → Euc4 := modelLinkingAnnulus4D α ρ ∘ affMerid
  have hGloc_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 →
      5 / 8 < ‖(euc4ToEuc2Prod (affMerid z)).1‖ ∧ ‖(euc4ToEuc2Prod (affMerid z)).1‖ < 11 / 8 := fun z hz => by
    simp only [affMerid, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hfn : ‖(1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1‖ ≤ 5 / 16 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV2]; linarith
    constructor
    · have htri := norm_sub_norm_le torusAntiE0 (-((1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1))
      rw [sub_neg_eq_add, norm_torusAntiE0, norm_neg] at htri; linarith
    · exact lt_of_le_of_lt (norm_add_le _ _) (by rw [norm_torusAntiE0]; linarith)
  have hGloc_cd : ContDiffOn ℝ ∞ G_loc {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4} :=
    (modelLinkingAnnulus4D_contDiffOn α ρ).comp haff_cd.contDiffOn fun z hz => by
      change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (affMerid z)).1‖
      linarith [(hGloc_norm z (le_of_lt hz)).1]
  let U_m : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4} ∩ G_loc ⁻¹' S.torusOpenDom j
  have hUm_open : IsOpen U_m :=
    hGloc_cd.continuousOn.isOpen_inter_preimage
      ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous)
      (S.isOpen_torusOpenDom j)
  have hKdisc_sub_Um : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_m := fun z ⟨h1, h2⟩ => by
    refine ⟨by change ‖(euc4ToEuc2Prod z).1‖ < 5 / 4; linarith, S.torus_subset_dom j ?_⟩
    exact modelLinkingAnnulus4D_mem_torus hαabs hρ0 hρ32
      (by linarith [(hGloc_norm z (by linarith)).1])
      (by linarith [(hGloc_norm z (by linarith)).2])
      (by simpa [affMerid, euc4ToEuc2Prod_euc2ProdToEuc4] using h2)
  have hKdisc_cpt : IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    have : CompactSpace StandardHandle := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _); infer_instance
    have hEq : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} = Set.range handleToEuc4 := by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1⟩,
          ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), ?_⟩
        simp [handleToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]
      · rintro ⟨p, rfl⟩
        simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2]
    rw [hEq]; exact isCompact_range isEmbedding_handleToEuc4.continuous
  have hδm_ex : ∃ δ_m > 0, δ_m ≤ 1 / 16 ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_m ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_m} ⊆ U_m := by
    by_cases hne : U_mᶜ.Nonempty
    · have h0_mem : (0 : Euc4) ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
        have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
          apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
        simp [h0p]
      obtain ⟨z₀, hz₀, hmin⟩ := hKdisc_cpt.exists_isMinOn ⟨0, h0_mem⟩
        (Metric.continuous_infDist_pt U_mᶜ).continuousOn
      have hdpos : 0 < Metric.infDist z₀ U_mᶜ :=
        (hUm_open.isClosed_compl.notMem_iff_infDist_pos hne).mp (fun h => h (hKdisc_sub_Um hz₀))
      refine ⟨min (Metric.infDist z₀ U_mᶜ / 8) (1 / 16), lt_min (by positivity) (by norm_num), min_le_right _ _, fun z ⟨h1, h2⟩ => ?_⟩
      let u0 : Euc2 := if ‖(euc4ToEuc2Prod z).1‖ ≤ 1 then (euc4ToEuc2Prod z).1 else ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
      let v0 : Euc2 := if ‖(euc4ToEuc2Prod z).2‖ ≤ 1 then (euc4ToEuc2Prod z).2 else ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2
      let w0 : Euc4 := euc2ProdToEuc4 (u0, v0)
      have hw0_K : w0 ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
        refine ⟨?_, ?_⟩
        · simp only [w0, euc4ToEuc2Prod_euc2ProdToEuc4, u0]; split_ifs with h
          · exact h
          · push Not at h; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
        · simp only [w0, euc4ToEuc2Prod_euc2ProdToEuc4, v0]; split_ifs with h
          · exact h
          · push Not at h; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
      have hdu : ‖(euc4ToEuc2Prod z).1 - u0‖ ≤ 2 * min (Metric.infDist z₀ U_mᶜ / 8) (1 / 16) := by
        dsimp only [u0]; split_ifs with h
        · rw [sub_self, norm_zero]; positivity
        · push Not at h
          have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [h]
          have hsub : (euc4ToEuc2Prod z).1 - ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 =
              ((‖(euc4ToEuc2Prod z).1‖ - 1) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 := by
            rw [sub_mul, one_mul, mul_inv_cancel₀ hpos.ne', sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by linarith only [h]), abs_of_pos hpos,
            mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]; linarith only [h1]
      have hdv : ‖(euc4ToEuc2Prod z).2 - v0‖ ≤ 2 * min (Metric.infDist z₀ U_mᶜ / 8) (1 / 16) := by
        dsimp only [v0]; split_ifs with h
        · rw [sub_self, norm_zero]; positivity
        · push Not at h
          have hpos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith only [h]
          have hsub : (euc4ToEuc2Prod z).2 - ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2 =
              ((‖(euc4ToEuc2Prod z).2‖ - 1) * ‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2 := by
            rw [sub_mul, one_mul, mul_inv_cancel₀ hpos.ne', sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by linarith only [h]), abs_of_pos hpos,
            mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]; linarith only [h2]
      have hdist : dist z w0 < Metric.infDist z₀ U_mᶜ := by
        have hsq : dist z w0 ^ 2 = ‖(euc4ToEuc2Prod z).1 - u0‖ ^ 2 + ‖(euc4ToEuc2Prod z).2 - v0‖ ^ 2 :=
          dist_sq_euc2ProdToEuc4 z u0 v0
        have hle1 : min (Metric.infDist z₀ U_mᶜ / 8) (1 / 16) ≤ Metric.infDist z₀ U_mᶜ / 8 := min_le_left _ _
        have hdu' : ‖(euc4ToEuc2Prod z).1 - u0‖ ≤ Metric.infDist z₀ U_mᶜ / 4 := by linarith only [hdu, hle1]
        have hdv' : ‖(euc4ToEuc2Prod z).2 - v0‖ ≤ Metric.infDist z₀ U_mᶜ / 4 := by linarith only [hdv, hle1]
        nlinarith only [hsq, hdu', hdv', hdpos, dist_nonneg (x := z) (y := w0),
          norm_nonneg ((euc4ToEuc2Prod z).1 - u0), norm_nonneg ((euc4ToEuc2Prod z).2 - v0)]
      by_contra hzU
      have hinf := (hmin hw0_K).trans (Metric.infDist_le_dist_of_mem (x := w0) (show z ∈ U_mᶜ from hzU))
      rw [dist_comm] at hdist; linarith only [hdist, hinf]
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
      exact ⟨1 / 16, by norm_num, le_rfl, by simp [hne]⟩
  let δ_m : ℝ := hδm_ex.choose
  have hδm_pos : 0 < δ_m := hδm_ex.choose_spec.1
  have hδm_le : δ_m ≤ 1 / 16 := hδm_ex.choose_spec.2.1
  have hδm_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_m ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_m} ⊆ U_m :=
    hδm_ex.choose_spec.2.2
  -- Smooth radial saturation `satM u = (1 - smoothTransition ((‖u‖² - (1 + δ_m/2)²) / δ_m)) • u`
  let satM : Euc2 → Euc2 := fun u =>
    (1 - Real.smoothTransition ((‖u‖ ^ 2 - (1 + δ_m / 2) ^ 2) / δ_m)) • u
  have hsatM_cd : ContDiff ℝ ∞ satM := by
    unfold satM
    have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
      have hEq : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := funext euc2_norm_sq_expand
      rw [hEq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((hsq.sub contDiff_const).div_const δ_m))).smul contDiff_id
  have hsatM_id : ∀ u : Euc2, ‖u‖ ≤ 1 + δ_m / 2 → satM u = u := fun u hu => by
    dsimp only [satM]
    have hle : (‖u‖ ^ 2 - (1 + δ_m / 2) ^ 2) / δ_m ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hu, norm_nonneg u, hδm_pos]) hδm_pos.le
    rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero, one_smul]
  have hsatM_bd : ∀ u : Euc2, ‖satM u‖ ≤ 1 + 2 * δ_m := fun u => by
    dsimp only [satM]
    rw [norm_smul, Real.norm_eq_abs]
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - (1 + δ_m / 2) ^ 2) / δ_m)
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - (1 + δ_m / 2) ^ 2) / δ_m)
    rw [abs_of_nonneg (by linarith)]
    by_cases hbig : (1 + 2 * δ_m) ^ 2 ≤ ‖u‖ ^ 2
    · have hge1 : 1 ≤ (‖u‖ ^ 2 - (1 + δ_m / 2) ^ 2) / δ_m := by
        rw [one_le_div hδm_pos]; nlinarith only [hbig, hδm_pos]
      rw [Real.smoothTransition.one_of_one_le hge1]; norm_num; linarith
    · push Not at hbig
      have hlt : ‖u‖ ≤ 1 + 2 * δ_m := by nlinarith only [hbig, norm_nonneg u, hδm_pos]
      nlinarith only [h0, h1, hlt, norm_nonneg u]
  let satM4 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (satM (euc4ToEuc2Prod z).1, satM (euc4ToEuc2Prod z).2)
  have hsatM4_cd : ContDiff ℝ ∞ satM4 :=
    euc2ProdToEuc4CLM.contDiff.comp ((hsatM_cd.comp euc4FstCLM.contDiff).prodMk (hsatM_cd.comp euc4SndCLM.contDiff))
  have hsatM4_Um : ∀ z : Euc4, satM4 z ∈ U_m := fun z =>
    hδm_sub ⟨by simp [satM4, euc4ToEuc2Prod_euc2ProdToEuc4, hsatM_bd],
      by simp [satM4, euc4ToEuc2Prod_euc2ProdToEuc4, hsatM_bd]⟩
  let extM : Euc4 → M := fun z => S.torusMap j (G_loc (satM4 z))
  have hextM_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := by
    intro z
    have hGloc_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_loc (satM4 z) :=
      (hGloc_cd.contDiffAt ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous |>.mem_nhds
        (hsatM4_Um z).1)).contMDiffAt
    have hT_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S.torusMap j) (G_loc (satM4 z)) :=
      (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (hsatM4_Um z).2)
    exact hT_at.comp z (hGloc_at.comp z hsatM4_cd.contMDiff.contMDiffAt)
  have hextM_on_disc : ∀ p : StandardHandle,
      extM (handleToEuc4 p) = S.torusMap j (modelLinkingAnnulus4D α ρ (affMerid (handleToEuc4 p))) := fun p => by
    have hsat : satM4 (handleToEuc4 p) = handleToEuc4 p := by
      dsimp only [satM4]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hsatM_id _ (by linarith only [mem_closedBall_zero_iff.mp p.1.2, hδm_pos]),
          hsatM_id _ (by linarith only [mem_closedBall_zero_iff.mp p.2.2, hδm_pos])]
    change S.torusMap j (G_loc (satM4 (handleToEuc4 p))) = _; rw [hsat]; rfl
  have hAff_bounds : ∀ p : StandardHandle,
      1 / 2 ≤ ‖(euc4ToEuc2Prod (affMerid (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (affMerid (handleToEuc4 p))).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod (affMerid (handleToEuc4 p))).2‖ ≤ 1 := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 5 / 4 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (mem_closedBall_zero_iff.mp p.1.2).trans (by norm_num)
    have hn := hGloc_norm (handleToEuc4 p) hp1
    refine ⟨by linarith only [hn.1], by linarith only [hn.2], ?_⟩
    simp only [affMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact mem_closedBall_zero_iff.mp p.2.2
  have hmem_torus : ∀ p : StandardHandle,
      modelLinkingAnnulus4D α ρ (affMerid (handleToEuc4 p)) ∈ modelPuncturedTorus4D := fun p =>
    modelLinkingAnnulus4D_mem_torus hαabs hρ0 hρ32 (hAff_bounds p).1 (hAff_bounds p).2.1 (hAff_bounds p).2.2
  have hinj_disc : Set.InjOn (fun p : StandardHandle => extM (handleToEuc4 p)) Set.univ := fun p₁ _ p₂ _ hEq => by
    dsimp only at hEq
    rw [hextM_on_disc p₁, hextM_on_disc p₂] at hEq
    have h1 := S.injOn_torus j (hmem_torus p₁) (hmem_torus p₂) hEq
    have h2 := modelLinkingAnnulus4D_injOn hα0 hα hρ0 hρ (hAff_bounds p₁) (hAff_bounds p₂) h1
    have h3 : handleToEuc4 p₁ = handleToEuc4 p₂ := by
      have := congrArg affMeridInv h2; rwa [haff_left, haff_left] at this
    exact isEmbedding_handleToEuc4.injective h3
  let fr : C(StandardHandle, M) := ⟨fun p => extM (handleToEuc4 p), hextM_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  let D_cap : SmoothCap4D (linkAnnMeridBdry S j hα0 hα hρ0 hρ) :=
    { disc :=
        { framing := fr
          agrees_boundary := fun p => by
            change extM (handleToEuc4 p.1) = S.torusMap j (modelLinkingAnnulus4D α ρ (mobiusPants4D (handleToEuc4 p.1)))
            rw [hextM_on_disc p.1]
            congr 2
            simp only [affMerid, mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
              mobiusPants2D_on_unit_circle (mem_sphere_zero_iff_norm.mp p.2)]
          disjoint_K := by
            have hsub : Set.range fr ⊆ S.torusMap j '' modelPuncturedTorus4D := by
              rintro _ ⟨p, rfl⟩; change extM (handleToEuc4 p) ∈ _; rw [hextM_on_disc p]
              exact ⟨_, hmem_torus p, rfl⟩
            exact S.toThickened.disjoint_K.mono_left (hsub.trans (by
              rw [S.thickening_eq]; exact subset_union_of_subset_right (subset_iUnion (fun i => S.torusMap i '' modelPuncturedTorus4D) j) _))
          locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, hinj_disc⟩
          extMap := extM
          contMDiff_extMap := hextM_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := fun p => by
        let z := handleToEuc4 p
        have hz_open : z ∈ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 + δ_m / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1 + δ_m / 2} := by
          simp only [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_ofPred_eq]
          exact ⟨by linarith only [mem_closedBall_zero_iff.mp p.1.2, hδm_pos],
                 by linarith only [mem_closedBall_zero_iff.mp p.2.2, hδm_pos]⟩
        have hopen_loc : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 + δ_m / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1 + δ_m / 2} :=
          ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous).inter
            ((isOpen_lt continuous_norm continuous_const).preimage euc4SndCLM.continuous)
        have hev : (chartAt Euc4 (extM z) ∘ extM) =ᶠ[𝓝 z] (chartAt Euc4 (S.torusMap j (G_loc z)) ∘ S.torusMap j) ∘ G_loc := by
          have hz_sat : satM4 z = z := by
            dsimp only [satM4]; rw [hsatM_id _ hz_open.1.le, hsatM_id _ hz_open.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
          have hEq0 : extM z = S.torusMap j (G_loc z) := by change S.torusMap j (G_loc (satM4 z)) = _; rw [hz_sat]
          refine Filter.eventually_of_mem (hopen_loc.mem_nhds hz_open) fun w hw => ?_
          have hws : satM4 w = w := by
            dsimp only [satM4]; rw [hsatM_id _ hw.1.le, hsatM_id _ hw.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
          change chartAt Euc4 (extM z) (S.torusMap j (G_loc (satM4 w))) = _
          rw [hEq0, hws]; rfl
        rw [hev.fderiv_eq]
        have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (G_loc z)) ∘ S.torusMap j) (G_loc z) :=
          differentiableAt_chart_comp_of_contMDiffAt
            ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (S.torus_subset_dom j (hmem_torus p))))
        have hAnn_diff : DifferentiableAt ℝ (modelLinkingAnnulus4D α ρ) (affMerid z) :=
          ((modelLinkingAnnulus4D_contDiffOn α ρ).contDiffAt
            (((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous).mem_nhds
              (by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (affMerid z)).1‖; linarith only [(hAff_bounds p).1]))).differentiableAt (by simp)
        have hAff_diff : DifferentiableAt ℝ affMerid z := (haff_cd.differentiable (by simp)) z
        rw [fderiv_comp z hT_diff (hAnn_diff.comp z hAff_diff), fderiv_comp z hAnn_diff hAff_diff]
        have h1 := S.bij_fderiv_torusMap j (G_loc z) (S.torus_subset_dom j (hmem_torus p))
        have h2 := modelLinkingAnnulus4D_bijective_fderiv hα0 hα hρ0 hρ
          (hAff_bounds p).1 (hAff_bounds p).2.1 (hAff_bounds p).2.2
        exact h1.comp (h2.comp (haff_bij z))
      open_disj_bdy := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
        have hEq' : fr p = fr q.1 := by
          change S.torusMap j (modelLinkingAnnulus4D α ρ (mobiusPants4D (handleToEuc4 q.1))) = extM (handleToEuc4 p) at hEq
          change extM (handleToEuc4 p) = extM (handleToEuc4 q.1)
          rw [hextM_on_disc q.1]
          have hArg : affMerid (handleToEuc4 q.1) = mobiusPants4D (handleToEuc4 q.1) := by
            simp only [affMerid, mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
              mobiusPants2D_on_unit_circle (mem_sphere_zero_iff_norm.mp q.2)]
          rw [hArg]; exact hEq.symm
        have hpq := hinj_disc (mem_univ _) (mem_univ _) hEq'
        have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        rw [hpq] at hlt; linarith only [hlt, h1] }
  refine ⟨D_cap, hinj_disc, ?_, ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨p, rfl⟩
      change extM (handleToEuc4 p) ∈ _; rw [hextM_on_disc p]
      refine ⟨_, ⟨affMerid (handleToEuc4 p), ⟨?_, ?_⟩, rfl⟩, rfl⟩
      · simp only [affMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), norm_flipV2]
        linarith only [mem_closedBall_zero_iff.mp p.1.2]
      · simp only [affMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact mem_closedBall_zero_iff.mp p.2.2
    · rintro ⟨_, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩
      let u : Euc2 := (4 : ℝ) • flipV2 ((euc4ToEuc2Prod z).1 - torusAntiE0)
      have hu1 : ‖u‖ ≤ 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4), norm_flipV2]
        linarith only [hz1]
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩)
      refine ⟨p, ?_⟩
      change extM (handleToEuc4 p) = _; rw [hextM_on_disc p]
      have hArg : affMerid (handleToEuc4 p) = z := by
        dsimp only [affMerid, handleToEuc4, p, u]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsm : flipV2 ((4 : ℝ) • flipV2 ((euc4ToEuc2Prod z).1 - torusAntiE0)) =
            (4 : ℝ) • ((euc4ToEuc2Prod z).1 - torusAntiE0) := by
          change flipV2CLM ((4 : ℝ) • flipV2 _) = _
          rw [map_smul]; change (4 : ℝ) • flipV2 (flipV2 _) = _; rw [flipV2_invol]
        rw [hsm, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul, add_sub_cancel, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hArg]
  · change extM (handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [hextM_on_disc]
    have hArg : affMerid (handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        euc2ProdToEuc4 (torusAntiE0, 0) := by
      dsimp only [affMerid, handleToEuc4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipV2_zero, smul_zero, add_zero]
    rw [hArg, modelLinkingAnnulus4D_anti_zero]
  · intro x φ r hr1 hr2 hEq
    change extM (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _ at hEq
    rw [hextM_on_disc] at hEq
    have htorR : torusThickMap torusAntiE0 φ.1 (r • torusAntiE0) ∈ modelPuncturedTorus4D := by
      let vR : ClosedD2 := ⟨r • torusAntiE0, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hr1]), norm_torusAntiE0, mul_one]; exact hr2)⟩
      refine ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩, φ), vR), ⟨?_, trivial⟩, rfl⟩
      have hdist : ‖torusAntiE0 - torusBaseE0‖ = 2 := by
        have hsq : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
          rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusAntiE0, torusBaseE0]; norm_num
        nlinarith only [hsq, norm_nonneg (torusAntiE0 - torusBaseE0)]
      change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2
      rw [hdist]; nlinarith only [sq_nonneg ‖(φ : Euc2) - torusBaseE0‖]
    have h1 := S.injOn_torus j (hmem_torus (x, ⟨0, mem_closedBall_self zero_le_one⟩)) htorR hEq
    have hhit := modelLinkingAnnulus4D_core_unique_hit_basisB_collar hα0 hα hρ0 hρ
      (hAff_bounds (x, ⟨0, mem_closedBall_self zero_le_one⟩)).1
      (hAff_bounds (x, ⟨0, mem_closedBall_self zero_le_one⟩)).2.1
      (by simp only [affMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]) hr1 hr2 h1
    refine ⟨Subtype.ext ?_, hhit.2.1, hhit.2.2⟩
    have hu : torusAntiE0 + (1 / 4 : ℝ) • flipV2 x.1 = torusAntiE0 := by
      simpa only [affMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hhit.1
    have h0 : flipV2 x.1 = 0 := by
      have h1 : (1 / 4 : ℝ) • flipV2 x.1 = 0 := add_left_cancel (a := torusAntiE0) (hu.trans (add_zero _).symm)
      have h2 := congrArg ((4 : ℝ) • ·) h1
      rw [smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul, smul_zero] at h2
      exact h2
    have := congrArg flipV2 h0; rwa [flipV2_invol, flipV2_zero] at this

private lemma euc4_eq_sum_single (x : Euc4) :
    x = ∑ j : Fin 4, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  rw [Fin.sum_univ_four]
  fin_cases k <;> simp [EuclideanSpace.single]

private lemma bijective_clm_euc4_iff_det_ne_zero (L : Euc4 →L[ℝ] Euc4) :
    Function.Bijective L ↔
      (Matrix.of fun i j : Fin 4 => L (EuclideanSpace.single j (1 : ℝ)) i).det ≠ 0 := by
  let M4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => L (EuclideanSpace.single j (1 : ℝ)) i
  have hmulVec : ∀ x : Euc4, ∀ i : Fin 4, L x i = (M4.mulVec (fun j => x j)) i := fun x i => by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (L x) = _
    conv_lhs => rw [euc4_eq_sum_single x, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, M4, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · intro hbij hdet0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let x : Euc4 := WithLp.toLp 2 v
    have hx_ne : x ≠ 0 := fun h => hv_ne (funext fun i => congrArg (fun w : Euc4 => w i) h)
    have hLx : L x = 0 := by
      ext i
      rw [hmulVec x i]
      exact congrFun hv_zero i
    exact hx_ne (hbij.1 (hLx.trans (map_zero _).symm))
  · intro hdet_ne
    suffices hinj : Function.Injective L from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    intro x₁ x₂ hEq
    have hsub : M4.mulVec (fun j => (x₁ - x₂) j) = 0 := by
      ext i; rw [← hmulVec (x₁ - x₂) i, map_sub, hEq, sub_self]; rfl
    have hzero : (fun j => (x₁ - x₂) j) = 0 := by
      have h1 := congrArg (M4⁻¹.mulVec) hsub
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    ext i; exact sub_eq_zero.mp (congrFun hzero i)

set_option maxHeartbeats 600000 in
/-- **BKKPR Fig. 17.2 Punctured Sphere-Like Grope `T_minus` (`puncturedSphereLikeGrope`)**:
Given ANY smooth surface stage `S`, puncture index `j`, height-`(a + 1)` child grope `G_A` on
`basisA j` (meeting `S` ONLY along `basisA j` and with open caps disjoint from `S ∪ G_A.body`),
shift parameters `0 < α ≤ gropeShiftBound (a + 1)`, `0 < ρ ≤ min (1/32) (sin α / 4)`, and ANY
open `V_amb` containing the two shifted `basisA` seams and disjoint from `K` and `G_A.openCapsCarrier`,
constructs a literal **`SmoothModelGrope4D (linkAnnMeridBdry S j hα0 hα16 hρ0 hρ) (a + 1)`**
(`T_minus`) whose body is contained in `(S.torusMap j '' linkingAnnulus) ∪ G_A.bodyCarrier ∪ V_amb`,
whose caps/openCaps are subsets of `G_A`'s caps/openCaps, and whose open meridian cap `linkAnnMeridCap`
hits the inward radial collar of `basisB j` in the UNIQUE transverse point `torusAntiE0`! -/
theorem puncturedSphereLikeGrope
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (G_A : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1))
    (hGA_inter_S : SmoothModelGrope4D.bodyCarrier G_A ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisA j).map)
    (hGA_openCaps_disj : Disjoint (SmoothModelGrope4D.openCapsCarrier G_A)
      (S.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier G_A))
    {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ gropeShiftBound (a + 1))
    (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_seam : Set.range (S.toThickened.basisA j).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (hVamb_openCaps : Disjoint V_amb (SmoothModelGrope4D.openCapsCarrier G_A)) :
    have hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
    ∃ T_minus : SmoothModelGrope4D (linkAnnMeridBdry S j hα0 hα16 hρ0 hρ) (a + 1),
      SmoothModelGrope4D.bodyCarrier T_minus ⊆
        (S.torusMap j '' (modelLinkingAnnulus4D α ρ ''
          {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
        SmoothModelGrope4D.bodyCarrier G_A ∪ V_amb ∧
      SmoothModelGrope4D.capsCarrier T_minus ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier T_minus ⊆ SmoothModelGrope4D.openCapsCarrier G_A := by
  classical
  have hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  have hαabs : |α| ≤ gropeShiftBound (a + 1) := by rwa [abs_of_pos hα0]
  have hαabs16 : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα16
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  -- Pair of holes: `k = 0` (`pantsHoleNeg`, `r = 1/6`), `k = 1` (`pantsHolePos32`, `r = 3/10`).
  let c : Fin 2 → Euc2 := ![pantsHoleNeg, pantsHolePos32]
  let r : Fin 2 → ℝ := ![1 / 6, 3 / 10]
  have hr0 : ∀ k : Fin 2, 0 < r k := fun k => by fin_cases k <;> norm_num [r]
  have hc_in : ∀ k : Fin 2, ‖c k‖ + r k < 1 := fun k => by
    fin_cases k
    · change ‖pantsHoleNeg‖ + 1 / 6 < 1
      have hn : ‖pantsHoleNeg‖ = 1 / 3 := by
        have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
        nlinarith only [hsq, norm_nonneg pantsHoleNeg]
      linarith only [hn]
    · change ‖pantsHolePos32‖ + 3 / 10 < 1
      have hn : ‖pantsHolePos32‖ = 1 / 5 := by
        have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
        nlinarith only [hsq, norm_nonneg pantsHolePos32]
      linarith only [hn]
  have hc_disj : Pairwise fun k₁ k₂ : Fin 2 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := fun k₁ k₂ hne => by
    have hdist : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
      have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
      nlinarith only [hsq, norm_nonneg (pantsHoleNeg - pantsHolePos32)]
    fin_cases k₁ <;> fin_cases k₂
    · exact False.elim (hne rfl)
    · change 1 / 6 + 3 / 10 < ‖pantsHoleNeg - pantsHolePos32‖; rw [hdist]; norm_num
    · change 3 / 10 + 1 / 6 < ‖pantsHolePos32 - pantsHoleNeg‖; rw [norm_sub_rev, hdist]; norm_num
    · exact False.elim (hne rfl)
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hp_nz : ∀ p ∈ P_base, (p.1 : Euc2) ≠ 0 := fun p hp =>
    mobiusPants2D_ne_zero_of_outside_pos32 (by have h := hp 1; change (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ at h; linarith)
  have hp_ann : ∀ p ∈ P_base,
      1 / 2 ≤ ‖mobiusPants2D p.1.1‖ ∧ ‖mobiusPants2D p.1.1‖ ≤ 3 / 2 ∧
      1 / 4 ≤ ‖mobiusPants2D p.1.1 - torusAntiE0‖ := fun p hp => by
    have hnz := hp_nz p hp
    refine ⟨(mobiusPants2D_norm_ge_half_iff hnz).mpr (hp 0),
      (mobiusPants2D_norm_le_three_halves_iff hnz).mpr (hp 1), ?_⟩
    rw [mobiusPants2D_dist_anti hnz]
    have hle1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hpos : 0 < ‖(p.1 : Euc2)‖ := norm_pos_iff.mpr hnz
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  let F_base : Euc4 → M := S.torusMap j ∘ modelLinkingAnnulus4D α ρ ∘ mobiusPants4D
  let U_base : Set Euc4 :=
    {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩
      (mobiusPants4D ⁻¹' {w : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod w).1‖}) ∩
      ((modelLinkingAnnulus4D α ρ ∘ mobiusPants4D) ⁻¹' S.torusOpenDom j)
  have hUbase_open : IsOpen U_base := by
    have h1 : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := isOpen_ne.preimage euc4FstCLM.continuous
    have h2 : IsOpen ({z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩
        mobiusPants4D ⁻¹' {w : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod w).1‖}) :=
      mobiusPants4D_contDiffOn.continuousOn.isOpen_inter_preimage h1
        ((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous)
    have hcomp_cont : ContinuousOn (modelLinkingAnnulus4D α ρ ∘ mobiusPants4D)
        ({z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ mobiusPants4D ⁻¹' {w : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod w).1‖}) :=
      (modelLinkingAnnulus4D_contDiffOn α ρ).continuousOn.comp
        (mobiusPants4D_contDiffOn.continuousOn.mono Set.inter_subset_left) fun _ hz => hz.2
    exact hcomp_cont.isOpen_inter_preimage h2 (S.isOpen_torusOpenDom j)
  have hFbase_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base := by
    have hmp : ContDiffOn ℝ ∞ mobiusPants4D U_base :=
      mobiusPants4D_contDiffOn.mono (Set.inter_subset_left.trans Set.inter_subset_left)
    have hann : ContDiffOn ℝ ∞ (modelLinkingAnnulus4D α ρ ∘ mobiusPants4D) U_base :=
      (modelLinkingAnnulus4D_contDiffOn α ρ).comp hmp fun _ hz => hz.1.2
    exact (S.contMDiffOn_torusMap j).comp hann.contMDiffOn fun _ hz => hz.2
  -- Restrict `U_base` to the open set where `fderiv (modelLinkingAnnulus4D α ρ) (mobiusPants4D z)` has nonzero det!
  let detAnn : Euc4 → ℝ := fun z =>
    Matrix.det (Matrix.of fun i j : Fin 4 =>
      fderiv ℝ (modelLinkingAnnulus4D α ρ) (mobiusPants4D z) (EuclideanSpace.single j (1 : ℝ)) i)
  have hdetAnn_cont : ContinuousOn detAnn U_base := by
    have hfd_ann : ContinuousOn (fderiv ℝ (modelLinkingAnnulus4D α ρ)) {w : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod w).1‖} :=
      (modelLinkingAnnulus4D_contDiffOn α ρ).continuousOn_fderiv_of_isOpen
        ((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous) (by simp)
    have hfd_comp : ContinuousOn (fun z => fderiv ℝ (modelLinkingAnnulus4D α ρ) (mobiusPants4D z)) U_base :=
      hfd_ann.comp (mobiusPants4D_contDiffOn.continuousOn.mono (Set.inter_subset_left.trans Set.inter_subset_left))
        fun _ hz => hz.1.2
    have hmat_cont : ContinuousOn (fun z => Matrix.of fun i j : Fin 4 =>
        fderiv ℝ (modelLinkingAnnulus4D α ρ) (mobiusPants4D z) (EuclideanSpace.single j (1 : ℝ)) i) U_base := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (hfd_comp.clm_apply continuousOn_const))
    exact (Continuous.matrix_det continuous_id).comp_continuousOn hmat_cont
  let U_base' : Set Euc4 := U_base ∩ detAnn ⁻¹' {t : ℝ | t ≠ 0}
  have hUbase'_open : IsOpen U_base' := hdetAnn_cont.isOpen_inter_preimage hUbase_open isOpen_ne
  have hFbase_cd' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base' :=
    hFbase_cd.mono Set.inter_subset_left
  have hFbase_bij' : ∀ z ∈ U_base', Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z) := fun z hz => by
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F_base z) ∘ S.torusMap j) (modelLinkingAnnulus4D α ρ (mobiusPants4D z)) :=
      differentiableAt_chart_comp_of_contMDiffAt
        ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.1.2))
    have hAnn_diff : DifferentiableAt ℝ (modelLinkingAnnulus4D α ρ) (mobiusPants4D z) :=
      ((modelLinkingAnnulus4D_contDiffOn α ρ).contDiffAt
        (((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous).mem_nhds hz.1.1.2)).differentiableAt (by simp)
    have hMp_diff : DifferentiableAt ℝ mobiusPants4D z :=
      (mobiusPants4D_contDiffOn.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1.1.1)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z =
        (fderiv ℝ (chartAt Euc4 (F_base z) ∘ S.torusMap j) (modelLinkingAnnulus4D α ρ (mobiusPants4D z))).comp
          ((fderiv ℝ (modelLinkingAnnulus4D α ρ) (mobiusPants4D z)).comp (fderiv ℝ mobiusPants4D z)) := by
      change fderiv ℝ (((chartAt Euc4 (F_base z) ∘ S.torusMap j) ∘ modelLinkingAnnulus4D α ρ) ∘ mobiusPants4D) z = _
      rw [fderiv_comp z (hT_diff.comp (mobiusPants4D z) hAnn_diff) hMp_diff,
        fderiv_comp (mobiusPants4D z) hT_diff hAnn_diff, ContinuousLinearMap.comp_assoc]
    rw [hcomp]
    have h1 := S.bij_fderiv_torusMap j (modelLinkingAnnulus4D α ρ (mobiusPants4D z)) hz.1.2
    have h3 := mobiusPants4D_bijective_fderiv hz.1.1.1
    have h2 : Function.Bijective (fderiv ℝ (modelLinkingAnnulus4D α ρ) (mobiusPants4D z)) :=
      (bijective_clm_euc4_iff_det_ne_zero _).mpr hz.2
    exact h1.comp (h2.comp h3)
  have hMp_bounds : ∀ p ∈ P_base,
      1 / 2 ≤ ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖ ≤ 3 / 2 ∧
      1 / 4 ≤ ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1 - torusAntiE0‖ ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).2‖ ≤ 1 := fun p hp => by
    have ha := hp_ann p hp
    simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨ha.1, ha.2.1, ha.2.2, mem_closedBall_zero_iff.mp p.2.2⟩
  have hFbase_dom : handleToEuc4 '' P_base ⊆ U_base' := fun z hz => by
    rcases hz with ⟨p, hp, rfl⟩
    have hnz := hp_nz p hp
    have hb := hMp_bounds p hp
    have htor := modelLinkingAnnulus4D_mem_torus hαabs16 hρ0 hρ32 hb.1 hb.2.1 hb.2.2.2
    have hU : handleToEuc4 p ∈ U_base :=
      ⟨⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hnz,
        by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p))).1‖; linarith only [hb.1]⟩,
       S.torus_subset_dom j htor⟩
    refine ⟨hU, (bijective_clm_euc4_iff_det_ne_zero _).mp ?_⟩
    exact modelLinkingAnnulus4D_bijective_fderiv hα0 hα16 hρ0 hρ hb.1 hb.2.1 hb.2.2.2
  have hFbase_inj : Set.InjOn F_base (handleToEuc4 '' P_base) := fun z₁ hz₁ z₂ hz₂ hEq => by
    rcases hz₁ with ⟨p₁, hp₁, rfl⟩; rcases hz₂ with ⟨p₂, hp₂, rfl⟩
    have hb₁ := hMp_bounds p₁ hp₁; have hb₂ := hMp_bounds p₂ hp₂
    have ht₁ := modelLinkingAnnulus4D_mem_torus hαabs16 hρ0 hρ32 hb₁.1 hb₁.2.1 hb₁.2.2.2
    have ht₂ := modelLinkingAnnulus4D_mem_torus hαabs16 hρ0 hρ32 hb₂.1 hb₂.2.1 hb₂.2.2.2
    have h1 := S.injOn_torus j ht₁ ht₂ hEq
    have h2 := modelLinkingAnnulus4D_injOn hα0 hα16 hρ0 hρ
      ⟨hb₁.1, hb₁.2.1, hb₁.2.2.2⟩ ⟨hb₂.1, hb₂.2.1, hb₂.2.2.2⟩ h1
    have hfst := congrArg (fun w => (euc4ToEuc2Prod w).1) h2
    have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) h2
    simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
    have hu : (p₁.1 : Euc2) = p₂.1.1 := by
      have := congrArg mobiusPants2DInv hfst
      rwa [mobiusPants2D_leftInv (hp_nz p₁ hp₁), mobiusPants2D_leftInv (hp_nz p₂ hp₂)] at this
    exact congrArg handleToEuc4 (Prod.ext (Subtype.ext hu) (Subtype.ext hsnd))
  have hFbase_sub_ann : F_base '' (handleToEuc4 '' P_base) ⊆
      S.torusMap j '' (modelLinkingAnnulus4D α ρ ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hMp_bounds p hp
    exact ⟨_, ⟨mobiusPants4D (handleToEuc4 p), ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩, rfl⟩, rfl⟩
  have hFbase_sub_S : F_base '' (handleToEuc4 '' P_base) ⊆ S.toThickened.thickening := by
    refine hFbase_sub_ann.trans ?_
    rintro _ ⟨_, ⟨z, ⟨h1, h2, -, h3⟩, rfl⟩, rfl⟩
    rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, modelLinkingAnnulus4D_mem_torus hαabs16 hρ0 hρ32 h1 h2 h3, rfl⟩)
  have hFbase_K : Disjoint (F_base '' (handleToEuc4 '' P_base)) K :=
    S.toThickened.disjoint_K.mono_left hFbase_sub_S
  -- Build the two rotated/flipped/Möbius-reparametrized child gropes `G0` (at `pantsHoleNeg`) and `G1` (at `pantsHolePos32`)!
  have hnegα : |-α| ≤ gropeShiftBound (a + 1) := by rwa [abs_neg]
  have hnegα16 : |-α| ≤ 1 / 16 := (hnegα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  have hsep_pm : 5 * ρ ≤ |-α - α| := by
    have hsin_le_a : Real.sin α ≤ α := Real.sin_le hα0.le
    rw [show -α - α = -(2 * α) by ring, abs_neg, abs_of_pos (by linarith only [hα0])]
    linarith only [hsin_le_a, hρ, hα0]
  have h01 := G_A.subGropeRot_body_disjoint hnegα hαabs hρ0 hρ32 hsep_pm
  rcases hSN : G_A.subGropeRot hnegα hρ0 hρ32 with ⟨G_subNeg, hsubNeg_body, hsubNeg_caps, hsubNeg_open, hsubNeg_inter⟩
  rcases hSP : G_A.subGropeRot hαabs hρ0 hρ32 with ⟨G_subPos, hsubPos_body, hsubPos_caps, hsubPos_open, hsubPos_inter⟩
  rw [hSN, hSP] at h01
  obtain ⟨G_flipNeg, hflipNeg_body, hflipNeg_caps, hflipNeg_open⟩ := SmoothModelGrope4D.flipV G_subNeg
  obtain ⟨G0, hG0_body, hG0_caps, hG0_open⟩ := SmoothModelGrope4D.reparamDiscAuto G_flipNeg DiscAuto2D.mobiusNeg
  obtain ⟨G1, hG1_body, hG1_caps, hG1_open⟩ := SmoothModelGrope4D.reparamDiscAuto G_subPos DiscAuto2D.mobiusPos
  let b0 := (((S.toThickened.basisA j).subDiscRot hnegα16 hρ0 hρ32).flipV).reparamDiscAuto DiscAuto2D.mobiusNeg
  let b1 := ((S.toThickened.basisA j).subDiscRot hαabs16 hρ0 hρ32).reparamDiscAuto DiscAuto2D.mobiusPos
  let b_k : Fin 2 → FramedDiskBoundary M K := fun k => match k with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1
  let G_k : ∀ k : Fin 2, SmoothModelGrope4D (b_k k) (a + 1) := fun k => match k with | ⟨0, _⟩ => G0 | ⟨1, _⟩ => G1
  have hb_k_eq : ∀ (k : Fin 2) (p : attachingRegion),
      (b_k k).map p = F_base (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun k p => by
    fin_cases k
    · dsimp only [Fin.zero_eta, Fin.isValue, b_k, b0, c, r, Matrix.cons_val_zero, F_base, Function.comp_apply,
        FramedDiskBoundary.reparamDiscAuto, FramedDiskBoundary.flipV, FramedDiskBoundary.subDiscRot]
      rw [S.basisA_eq j]
      have hArg : mobiusPants4D (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((1 / 2 : ℝ) • (DiscAuto2D.mobiusNeg.attachingCoord p).1.1.1,
            (DiscAuto2D.mobiusNeg.attachingCoord p).1.2.1) := by
        simp only [mobiusPants4D, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, DiscAuto2D.attachingCoord, DiscAuto2D.mobiusNeg]
        rw [mobiusNeg2D_pants_match (mem_sphere_zero_iff_norm.mp p.2)]
      rw [hArg, modelLinkingAnnulus4D_neg_end hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusNeg.attachingCoord p)]
      congr 2
    · dsimp only [Fin.mk_one, Fin.isValue, b_k, b1, c, r, Matrix.cons_val_one, Matrix.cons_val_zero, F_base,
        Function.comp_apply, FramedDiskBoundary.reparamDiscAuto, FramedDiskBoundary.subDiscRot]
      rw [S.basisA_eq j]
      have hArg : mobiusPants4D (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1)) =
          euc2ProdToEuc4 ((3 / 2 : ℝ) • (DiscAuto2D.mobiusPos.attachingCoord p).1.1.1,
            (DiscAuto2D.mobiusPos.attachingCoord p).1.2.1) := by
        simp only [mobiusPants4D, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, DiscAuto2D.attachingCoord, DiscAuto2D.mobiusPos]
        rw [mobiusPos2D_pants_match (mem_sphere_zero_iff_norm.mp p.2)]
      rw [hArg, modelLinkingAnnulus4D_pos_end hαabs16 hρ0 hρ32 (DiscAuto2D.mobiusPos.attachingCoord p)]
  have hGk_body_eq : (SmoothModelGrope4D.bodyCarrier (G_k 0) = SmoothModelGrope4D.bodyCarrier G_subNeg) ∧
      (SmoothModelGrope4D.bodyCarrier (G_k 1) = SmoothModelGrope4D.bodyCarrier G_subPos) :=
    ⟨hG0_body.trans hflipNeg_body, hG1_body⟩
  have hGk_sub_GA : ∀ k : Fin 2, SmoothModelGrope4D.bodyCarrier (G_k k) ⊆ SmoothModelGrope4D.bodyCarrier G_A ∧
      SmoothModelGrope4D.capsCarrier (G_k k) ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier (G_k k) ⊆ SmoothModelGrope4D.openCapsCarrier G_A := fun k => by
    fin_cases k
    · exact ⟨hGk_body_eq.1 ▸ hsubNeg_body,
        (hG0_caps.trans hflipNeg_caps) ▸ hsubNeg_caps,
        (hG0_open.trans hflipNeg_open) ▸ hsubNeg_open⟩
    · exact ⟨hGk_body_eq.2 ▸ hsubPos_body,
        hG1_caps ▸ hsubPos_caps,
        hG1_open ▸ hsubPos_open⟩
  have hG_pw : Pairwise fun k₁ k₂ : Fin 2 =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_k k₁)) (SmoothModelGrope4D.bodyCarrier (G_k k₂)) := by
    intro k₁ k₂ hne
    fin_cases k₁ <;> fin_cases k₂
    · exact False.elim (hne rfl)
    · rw [hGk_body_eq.1, hGk_body_eq.2]; exact h01
    · rw [hGk_body_eq.2, hGk_body_eq.1]; exact h01.symm
    · exact False.elim (hne rfl)
  have hG_inter_base : ∀ k : Fin 2,
      SmoothModelGrope4D.bodyCarrier (G_k k) ∩ (F_base '' (handleToEuc4 '' P_base)) = Set.range (b_k k).map := fun k => by
    apply Subset.antisymm
    · rintro y ⟨hyG, hyB⟩
      have hy_bA : y ∈ Set.range (S.toThickened.basisA j).map := by
        rw [← hGA_inter_S]; exact ⟨(hGk_sub_GA k).1 hyG, hFbase_sub_S hyB⟩
      fin_cases k
      · have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier G_subNeg ∩ Set.range (S.toThickened.basisA j).map :=
          ⟨hGk_body_eq.1 ▸ hyG, hy_bA⟩
        rw [hsubNeg_inter] at hy0
        change y ∈ Set.range b0.map
        rw [FramedDiskBoundary.range_reparamDiscAuto, FramedDiskBoundary.range_flipV]
        exact hy0
      · have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier G_subPos ∩ Set.range (S.toThickened.basisA j).map :=
          ⟨hGk_body_eq.2 ▸ hyG, hy_bA⟩
        rw [hsubPos_inter] at hy1
        change y ∈ Set.range b1.map
        rw [FramedDiskBoundary.range_reparamDiscAuto]
        exact hy1
    · refine subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_k k)) ?_
      rintro _ ⟨p, rfl⟩
      rw [hb_k_eq k p]
      let u_p : Euc2 := c k + r k • p.1.1.1
      have hup_le : ‖u_p‖ ≤ 1 := by
        dsimp only [u_p]
        calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
          _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hc_in k).le
      let q : StandardHandle := (⟨u_p, mem_closedBall_zero_iff.mpr hup_le⟩, p.1.2)
      refine ⟨handleToEuc4 q, ⟨q, fun l => ?_, rfl⟩, by simp [affDisc4D, handleToEuc4, q, u_p]⟩
      by_cases hlk : l = k
      · subst hlk
        change r l ≤ ‖(c l + r l • p.1.1.1) - c l‖
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l), mem_sphere_zero_iff_norm.mp p.2, mul_one]
      · have hsep := hc_disj hlk
        have htri : ‖c l - c k‖ ≤ ‖u_p - c l‖ + ‖u_p - c k‖ := by
          rw [show c l - c k = (u_p - c k) - (u_p - c l) by abel]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        have hdk : ‖u_p - c k‖ = r k := by
          dsimp [u_p]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        change r l ≤ ‖u_p - c l‖; linarith only [hsep, htri, hdk]
  have hVamb_bk : ∀ k : Fin 2, Set.range (b_k k).map ⊆ V_amb := fun k => by
    fin_cases k
    · change Set.range b0.map ⊆ V_amb
      rw [FramedDiskBoundary.range_reparamDiscAuto, FramedDiskBoundary.range_flipV]
      exact (Set.range_comp_subset_range _ (S.toThickened.basisA j).map).trans hVamb_seam
    · change Set.range b1.map ⊆ V_amb
      rw [FramedDiskBoundary.range_reparamDiscAuto]
      exact (Set.range_comp_subset_range _ (S.toThickened.basisA j).map).trans hVamb_seam
  obtain ⟨T_minus, hT_body, hT_caps, hT_open⟩ := attachHeightAGropesToBase
    (b := linkAnnMeridBdry S j hα0 hα16 hρ0 hρ) (a := a) (m := 2) (by omega)
    c r hr0 hc_in hc_disj F_base U_base' hUbase'_open hFbase_cd' hFbase_bij'
    hFbase_dom hFbase_inj hFbase_K (fun _ => rfl)
    b_k hb_k_eq G_k hG_inter_base hG_pw
    (fun k => (hGA_openCaps_disj.mono_right subset_union_left).mono (hGk_sub_GA k).2.2 hFbase_sub_S)
    (fun k₁ k₂ => (hGA_openCaps_disj.mono_right subset_union_right).mono (hGk_sub_GA k₁).2.2 (hGk_sub_GA k₂).1)
    V_amb hVamb_open hVamb_bk hVamb_K (fun k => hVamb_openCaps.mono_right (hGk_sub_GA k).2.2)
  refine ⟨T_minus, ?_, ?_, ?_⟩
  · refine hT_body.trans (union_subset (union_subset ?_ (iUnion_subset fun k => ?_)) subset_union_right)
    · exact hFbase_sub_ann.trans (subset_union_of_subset_left subset_union_left _)
    · exact (hGk_sub_GA k).1.trans (subset_union_of_subset_left subset_union_right _)
  · rw [hT_caps]; exact iUnion_subset fun k => (hGk_sub_GA k).2.1
  · rw [hT_open]; exact iUnion_subset fun k => (hGk_sub_GA k).2.2

/-- **`M`-Fold Strictly Pairwise-Disjoint Parallel Copies of `T_minus` (`puncturedSphereLikeGrope_parallelCopies`)**:
Given ANY punctured sphere-like grope `T_minus : SmoothModelGrope4D b_link (a + 1)` with meridian cap
`D_merid : SmoothCap4D b_link` (with embedded framing), applies `SmoothModelGrope4D.subGrope` and
`SmoothCap4D.subCap` at `M` separated shifts to obtain `M` **STRICTLY PAIRWISE-DISJOINT** height-`(a + 1)`
parallel copies `T_copy i` and pairwise-disjoint embedded meridian discs `D_copy i`! -/
theorem puncturedSphereLikeGrope_parallelCopies
    {M_man : Type} [MetricSpace M_man] [ChartedSpace Euc4 M_man] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_man]
    {K : Set M_man} {b_link : FramedDiskBoundary M_man K} {a : ℕ}
    (T_minus : SmoothModelGrope4D b_link (a + 1))
    (D_merid : SmoothCap4D b_link)
    (hD_inj : Set.InjOn D_merid.disc.framing Set.univ)
    (M : ℕ) :
    ∃ (α : Fin M → ℝ) (ρ : ℝ) (hα : ∀ i, |α i| ≤ gropeShiftBound (a + 1))
      (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
      (T_copy : ∀ i : Fin M, SmoothModelGrope4D (b_link.subDisc ((hα i).trans (gropeShiftBound_le_200 (a + 1)) |>.trans (by norm_num)) hρ0 hρ32) (a + 1))
      (D_copy : ∀ i : Fin M, SmoothCap4D (b_link.subDisc ((hα i).trans (gropeShiftBound_le_200 (a + 1)) |>.trans (by norm_num)) hρ0 hρ32)),
      (∀ i, SmoothModelGrope4D.bodyCarrier (T_copy i) ⊆ SmoothModelGrope4D.bodyCarrier T_minus) ∧
      (∀ i, SmoothModelGrope4D.capsCarrier (T_copy i) ⊆ SmoothModelGrope4D.capsCarrier T_minus) ∧
      (∀ i, SmoothModelGrope4D.openCapsCarrier (T_copy i) ⊆ SmoothModelGrope4D.openCapsCarrier T_minus) ∧
      (∀ i, Set.range (D_copy i).disc.framing ⊆ Set.range D_merid.disc.framing) ∧
      Pairwise (fun i₁ i₂ =>
        Disjoint (SmoothModelGrope4D.bodyCarrier (T_copy i₁)) (SmoothModelGrope4D.bodyCarrier (T_copy i₂))) ∧
      Pairwise (fun i₁ i₂ =>
        Disjoint (Set.range (D_copy i₁).disc.framing) (Set.range (D_copy i₂).disc.framing)) := by
  let B : ℝ := gropeShiftBound (a + 1)
  have hB_pos : 0 < B := by dsimp [B, gropeShiftBound]; positivity
  let step : ℝ := B / ((M : ℝ) + 1)
  have hstep_pos : 0 < step := div_pos hB_pos (by positivity)
  let α : Fin M → ℝ := fun i => ((i.1 : ℝ) + 1) * step - B / 2
  have hα : ∀ i : Fin M, |α i| ≤ B := fun i => by
    dsimp only [α, step]
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
    have hiM : ((i.1 : ℝ) + 1) ≤ (M : ℝ) + 1 := by
      have : (i.1 : ℝ) < (M : ℝ) := Nat.cast_lt.mpr i.2; linarith
    have hmul_le : ((i.1 : ℝ) + 1) * (B / ((M : ℝ) + 1)) ≤ B := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hmul_pos : 0 ≤ ((i.1 : ℝ) + 1) * (B / ((M : ℝ) + 1)) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let ρ : ℝ := min (step / 6) (1 / 32)
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ32 : ρ ≤ 1 / 32 := min_le_right _ _
  have hsep : ∀ {i₁ i₂ : Fin M}, i₁ ≠ i₂ → 5 * ρ ≤ |α i₁ - α i₂| := fun {i₁ i₂} hne => by
    have hneN : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
    have hdiff : α i₁ - α i₂ = ((i₁.1 : ℝ) - (i₂.1 : ℝ)) * step := by dsimp only [α]; ring
    rw [hdiff, abs_mul, abs_of_pos hstep_pos]
    have hge1 : (1 : ℝ) ≤ |(i₁.1 : ℝ) - (i₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hneN with hlt | hgt
      · have : (i₁.1 : ℝ) + 1 ≤ (i₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (i₂.1 : ℝ) + 1 ≤ (i₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hρ_le : ρ ≤ step / 6 := min_le_left _ _
    nlinarith only [hge1, hρ_le, hstep_pos]
  refine ⟨α, ρ, hα, hρ0, hρ32,
    fun i => (SmoothModelGrope4D.subGrope T_minus (hα i) hρ0 hρ32).1,
    fun i => D_merid.subCap (((hα i).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) hρ0 hρ32,
    fun i => (SmoothModelGrope4D.subGrope T_minus (hα i) hρ0 hρ32).2.1,
    fun i => (SmoothModelGrope4D.subGrope T_minus (hα i) hρ0 hρ32).2.2.1,
    fun i => (SmoothModelGrope4D.subGrope T_minus (hα i) hρ0 hρ32).2.2.2.1,
    fun i => D_merid.subCap_range_subset _ hρ0 hρ32,
    fun i₁ i₂ hne => SmoothModelGrope4D.subGrope_body_disjoint T_minus (hα i₁) (hα i₂) hρ0 hρ32 (hsep hne),
    fun i₁ i₂ hne => ?_⟩
  dsimp only
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  have hEqH := hD_inj (mem_univ _) (mem_univ _) hEq.symm
  have hy : Real.sin (α i₁) + ρ * (p₁.2 : Euc2) 1 = Real.sin (α i₂) + ρ * (p₂.2 : Euc2) 1 := by
    have := congrArg (fun q : StandardHandle => (q.2 : Euc2) 1) hEqH
    simpa [Matrix.cons_val_one] using this
  have hw1 : |(p₁.2 : Euc2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
  have hw2 : |(p₂.2 : Euc2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.2.2)
  have h1 : |(Real.sin (α i₁) + ρ * (p₁.2 : Euc2) 1) - Real.sin (α i₁)| ≤ 2 * ρ := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw1, hρ0]
  have h2 : |(Real.sin (α i₂) + ρ * (p₂.2 : Euc2) 1) - Real.sin (α i₂)| ≤ 2 * ρ := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw2, hρ0]
  exact sin_band_disjoint
    (((hα i₁).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num))
    (((hα i₂).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num))
    hρ0 (hsep hne) h1 (hy ▸ h2)

end PuncturedSphereLikeGropeTMinus

end Poincare4DModern.Core



