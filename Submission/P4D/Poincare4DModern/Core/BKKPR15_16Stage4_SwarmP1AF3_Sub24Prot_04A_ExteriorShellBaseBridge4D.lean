/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02C1_HalfwayStage1Raw4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01_FramingBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_04_GuardedNeckMeridians4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_81_AdaptiveDonorRims4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protective Route — Module 04A: Exterior Normal-Shell Seam-Crossing & Retained-Base Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04A_ExteriorShellBaseBridge4D`)

Uses `Sub24ProtStage1HalfwayNeck.outer_collar_eq` (`‖v‖ < 9/8`) together with compiled
`ChildBAnn_01A_BaseTurnModel4D` + `ChildBAnn_01_FramingBridge4D` + `Cdx25B2_02_AnnulusSeam4D` +
`BKKPR15_16Stage3DiscAvoidingArcs4D` to construct regular embedded 4D framed tubes
(`Cdx25B2RegularAnnulus M`) sliding an exterior normal-shell meridian rim strictly on the
Stage-1 torus side (`1/4 < ‖q‖ < 1/4 + 1/1024`, `1 < ‖v‖ < 9/8`) smoothly across the Stage-1
seam `‖q‖ = 1/4` in ONE single chart `(S1.B.base k).F (S1.ρ k)` and across the retained Whitney
base `A_ret°` to a flat outward vertical meridian cylinder at any prescribed donor pole `z_pole`:

1. `sub24Prot_04A_reverse_annulus`: involution `‖u‖ ↦ 5/2 - ‖u‖` reversing any `Cdx25B2RegularAnnulus M`.
2. `sub24Prot_04A_outer_collar_inv_eq`: exact inverse `sub24Prot_collarQInv` of `outer_collar_eq`
   identifying `(S1.B.base k).F (S1.ρ k) (u, v)` with `(S1.t k).torusMap j (torusChordMap (q, v))`
   across both sides of the seam `‖u - u_j‖ = δ_j` (`‖q‖ = 1/4`) for all `‖v‖ < 9/8`.
3. `sub24Prot_04A_euc_vertical_to_vertical_bridge`: pure Euclidean 4D regular annulus joining
   `childBAnn_model_framingBridge4D` (`01A`) and `childBAnn_model_exitTurn4D` (`01B`) inside ANY
   prescribed exterior radial band `[R_lo, R_hi] ⊂ (1, ∞)`.
4. `sub24Prot_04A_exterior_seam_to_pole_factory`: universal multi-band factory on `(S1.B.base k).F (S1.ρ k)`
   producing regular 4D tubes from the torus-side seam collar (`1/4 < ‖q‖ < 1/4 + 1/1024`) to a
   vertical meridian cylinder at `z_pole` inside ANY sub-band `[R_lo, R_hi] ⊂ (1, 1 + ε_ext)`,
   100% avoiding `⋃ m, S1.T m`, `stage3WhitneyObstacle`, `v0AllCapBdy Qv`, `M_A1/M_B1`, and any
   closed obstacle `Z_ext`, staying inside `interior (S1.B.N k)` (`HasControlDiameter`), and
   **automatically pairwise disjoint in 4D for disjoint radial bands**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Annulus Reversal Involution (`‖u‖ ↦ 5/2 - ‖u‖`) -/

section AnnulusReverse

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth radial reversal involution `‖u‖ ↦ 5/2 - ‖u‖` on `{1/2 < ‖u‖ < 2} × Euc 2`. -/
def sub24Prot_revAnnMap (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  euc2ProdToEuc4 ((((5 / 2 : ℝ) - ‖u‖) * ‖u‖⁻¹) • u, (euc4ToEuc2Prod z).2)

private lemma sub24Prot_revAnnMap_norm {z : Euc4}
    (h1 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖) (h2 : ‖(euc4ToEuc2Prod z).1‖ < 2) :
    ‖(euc4ToEuc2Prod (sub24Prot_revAnnMap z)).1‖ = 5 / 2 - ‖(euc4ToEuc2Prod z).1‖ := by
  have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hpos : 0 < 5 / 2 - ‖(euc4ToEuc2Prod z).1‖ := by linarith
  unfold sub24Prot_revAnnMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hpos.le (inv_nonneg.mpr hu0.le)),
    mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]

private lemma sub24Prot_revAnnMap_snd (z : Euc4) :
    (euc4ToEuc2Prod (sub24Prot_revAnnMap z)).2 = (euc4ToEuc2Prod z).2 := by
  simp [sub24Prot_revAnnMap, euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma sub24Prot_revAnnMap_invol {z : Euc4}
    (h1 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖) (h2 : ‖(euc4ToEuc2Prod z).1‖ < 2) :
    sub24Prot_revAnnMap (sub24Prot_revAnnMap z) = z := by
  have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hpos : 0 < 5 / 2 - ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hn := sub24Prot_revAnnMap_norm h1 h2
  have hs := sub24Prot_revAnnMap_snd z
  have hfst : ∀ x : Euc4, (euc4ToEuc2Prod (sub24Prot_revAnnMap x)).1 =
      ((5 / 2 - ‖(euc4ToEuc2Prod x).1‖) * ‖(euc4ToEuc2Prod x).1‖⁻¹) • (euc4ToEuc2Prod x).1 := fun x => by
    dsimp only [sub24Prot_revAnnMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have h_eq : euc4ToEuc2Prod (sub24Prot_revAnnMap (sub24Prot_revAnnMap z)) = euc4ToEuc2Prod z := by
    apply Prod.ext
    · rw [hfst, hn, hfst, smul_smul]
      have hc : (5 / 2 - (5 / 2 - ‖(euc4ToEuc2Prod z).1‖)) * (5 / 2 - ‖(euc4ToEuc2Prod z).1‖)⁻¹ *
          ((5 / 2 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) = 1 := by
        have h1' : (5 / 2 - (5 / 2 - ‖(euc4ToEuc2Prod z).1‖)) = ‖(euc4ToEuc2Prod z).1‖ := by ring
        rw [h1', mul_assoc, ← mul_assoc _ (5 / 2 - ‖(euc4ToEuc2Prod z).1‖),
          inv_mul_cancel₀ hpos.ne', one_mul, mul_inv_cancel₀ hu0.ne']
      rw [hc, one_smul]
    · rw [sub24Prot_revAnnMap_snd, hs]
  calc sub24Prot_revAnnMap (sub24Prot_revAnnMap z)
      = euc2ProdToEuc4 (euc4ToEuc2Prod (sub24Prot_revAnnMap (sub24Prot_revAnnMap z))) :=
        (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
    _ = euc2ProdToEuc4 (euc4ToEuc2Prod z) := congrArg euc2ProdToEuc4 h_eq
    _ = z := euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma sub24Prot_revAnnMap_contDiffOn :
    ContDiffOn ℝ ∞ sub24Prot_revAnnMap
      {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 2} := by
  intro z hz
  have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith [hz.1])
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
    euc4FstCLM.contDiff.contDiffAt.norm ℝ hne
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc4 => ((5 / 2 : ℝ) - ‖euc4FstCLM x‖) * ‖euc4FstCLM x‖⁻¹) z :=
    (contDiffAt_const.sub hnorm).mul (hnorm.inv (norm_ne_zero_iff.mpr hne))
  have hcd : ContDiffAt ℝ ∞ sub24Prot_revAnnMap z :=
    euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      ((hsc.smul euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
  exact hcd.contDiffWithinAt

/-- Reverse any `Cdx25B2RegularAnnulus M` via `‖u‖ ↦ 5/2 - ‖u‖`, swapping its `s = 1` and `s = 3/2`
boundary faces while preserving its closed image identically and sending `cdx25B_openAnnulus`
(`1 ≤ ‖u‖ < 3/2`) onto `{1 < ‖u‖ ≤ 3/2}`. -/
theorem sub24Prot_04A_reverse_annulus (A : Cdx25B2RegularAnnulus M) :
    ∃ A_rev : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion,
        A_rev.F (handleToEuc4 q.1) = A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      (∀ q : attachingRegion,
        A_rev.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A.F (handleToEuc4 q.1)) ∧
      A_rev.F '' cdx25B_annulus = A.F '' cdx25B_annulus ∧
      A_rev.F '' cdx25B_openAnnulus =
        A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} := by
  let U_r : Set Euc4 := {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 2}
  have hUr_open : IsOpen U_r :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
  have hMaps : MapsTo sub24Prot_revAnnMap U_r U_r := fun z hz => by
    have hn := sub24Prot_revAnnMap_norm hz.1 hz.2
    exact ⟨by linarith [hn, hz.2], by linarith [hn, hz.1]⟩
  have hBij : ∀ z ∈ U_r, Function.Bijective (fderiv ℝ sub24Prot_revAnnMap z) := fun z hz => by
    have hcd1 : ContDiffAt ℝ ∞ sub24Prot_revAnnMap z :=
      sub24Prot_revAnnMap_contDiffOn.contDiffAt (hUr_open.mem_nhds hz)
    have hcd2 : ContDiffAt ℝ ∞ sub24Prot_revAnnMap (sub24Prot_revAnnMap z) :=
      sub24Prot_revAnnMap_contDiffOn.contDiffAt (hUr_open.mem_nhds (hMaps hz))
    have hev : sub24Prot_revAnnMap ∘ sub24Prot_revAnnMap =ᶠ[𝓝 z] id := by
      filter_upwards [hUr_open.mem_nhds hz] with x hx
      exact sub24Prot_revAnnMap_invol hx.1 hx.2
    have hcomp : (fderiv ℝ sub24Prot_revAnnMap (sub24Prot_revAnnMap z)).comp
        (fderiv ℝ sub24Prot_revAnnMap z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hcd2.differentiableAt (by simp)) (hcd1.differentiableAt (by simp)),
        hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ sub24Prot_revAnnMap z) := fun a b hab => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hab, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hAnn_U : cdx25B_annulus ⊆ U_r := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  have hMapsAnn : MapsTo sub24Prot_revAnnMap cdx25B_annulus cdx25B_annulus := fun z hz => by
    have hn := sub24Prot_revAnnMap_norm (hAnn_U hz).1 (hAnn_U hz).2
    refine ⟨by linarith [hz.2.1],
      by change _ ≤ (3 / 2 : ℝ); linarith [hz.1], ?_⟩
    rw [sub24Prot_revAnnMap_snd]; exact hz.2.2
  obtain ⟨hW_open, hW_cd, hW_bij⟩ :=
    cdx25B2_precomp_regular hUr_open A.hU A.hcd A.hbij sub24Prot_revAnnMap_contDiffOn hBij
  let A_rev : Cdx25B2RegularAnnulus M := {
    U := U_r ∩ sub24Prot_revAnnMap ⁻¹' A.U
    F := A.F ∘ sub24Prot_revAnnMap
    hU := hW_open
    hSub := fun z hz => ⟨hAnn_U hz, A.hSub (hMapsAnn hz)⟩
    hcd := hW_cd
    hbij := hW_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => by
      have h1 := A.hinj (hMapsAnn hz₁) (hMapsAnn hz₂) hEq
      have h2 := congrArg sub24Prot_revAnnMap h1
      rwa [sub24Prot_revAnnMap_invol (hAnn_U hz₁).1 (hAnn_U hz₁).2,
        sub24Prot_revAnnMap_invol (hAnn_U hz₂).1 (hAnn_U hz₂).2] at h2 }
  refine ⟨A_rev, ?_, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change A.F (sub24Prot_revAnnMap (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))) = _
    dsimp only [sub24Prot_revAnnMap]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    norm_num
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    change A.F (sub24Prot_revAnnMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) =
      A.F (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))
    dsimp only [sub24Prot_revAnnMap]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, h32, smul_smul]
    have hc : (5 / 2 - 3 / 2 : ℝ) * (3 / 2)⁻¹ * (3 / 2) = 1 := by norm_num
    rw [hc, one_smul]
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨sub24Prot_revAnnMap z, hMapsAnn hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨sub24Prot_revAnnMap z, hMapsAnn hz, ?_⟩
      change A.F (sub24Prot_revAnnMap (sub24Prot_revAnnMap z)) = A.F z
      rw [sub24Prot_revAnnMap_invol (hAnn_U hz).1 (hAnn_U hz).2]
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have hza : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
      have hn := sub24Prot_revAnnMap_norm (hAnn_U hza).1 (hAnn_U hza).2
      exact ⟨sub24Prot_revAnnMap z, ⟨hMapsAnn hza, by linarith [hz.2.1]⟩, rfl⟩
    · rintro ⟨z, ⟨hza, hzgt⟩, rfl⟩
      have hn := sub24Prot_revAnnMap_norm (hAnn_U hza).1 (hAnn_U hza).2
      refine ⟨sub24Prot_revAnnMap z, ⟨by linarith [hza.2.1],
        by change _ < (3 / 2 : ℝ); linarith, by rw [sub24Prot_revAnnMap_snd]; exact hza.2.2⟩, ?_⟩
      change A.F (sub24Prot_revAnnMap (sub24Prot_revAnnMap z)) = A.F z
      rw [sub24Prot_revAnnMap_invol (hAnn_U hza).1 (hAnn_U hza).2]

end AnnulusReverse

/-! ## Section 2: Exact Inverse of `Sub24ProtStage1HalfwayNeck.outer_collar_eq` -/

section OuterCollarInverse

/-- Exact algebraic inverse `u ↦ q` of `q ↦ u_j + δ_j • swarmNeckU b_q q` across the Stage-1 seam
`‖u - u_j‖ = δ_j` (`‖q‖ = 1/4`). -/
def sub24Prot_collarQInv (b_q : Bool) (u_j : Euc 2) (δ_j : ℝ) (u : Euc 2) : Euc 2 :=
  let w := δ_j⁻¹ • (u - u_j)
  (((3 - ‖w‖) / 8) * ‖w‖⁻¹) • tgReflX2D b_q w

lemma sub24Prot_collarQInv_norm (b_q : Bool) {u_j u : Euc 2} {δ_j : ℝ}
    (hδ0 : 0 < δ_j) (hlo : 0 < ‖u - u_j‖) (hhi : ‖u - u_j‖ < 3 * δ_j) :
    ‖sub24Prot_collarQInv b_q u_j δ_j u‖ = (3 - ‖u - u_j‖ / δ_j) / 8 := by
  let w := δ_j⁻¹ • (u - u_j)
  have hw : ‖w‖ = ‖u - u_j‖ / δ_j := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le), div_eq_inv_mul]
  have hw0 : 0 < ‖w‖ := by rw [hw]; exact div_pos hlo hδ0
  have hw3 : ‖w‖ < 3 := by rw [hw]; exact (div_lt_iff₀ hδ0).mpr hhi
  unfold sub24Prot_collarQInv
  change ‖(((3 - ‖w‖) / 8) * ‖w‖⁻¹) • tgReflX2D b_q w‖ = _
  rw [norm_smul, tgReflX2D_norm,
    Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hw0.le)),
    mul_assoc, inv_mul_cancel₀ hw0.ne', mul_one, hw]

lemma sub24Prot_collarQInv_rightInv (b_q : Bool) {u_j u : Euc 2} {δ_j : ℝ}
    (hδ0 : 0 < δ_j) (hlo : 0 < ‖u - u_j‖) (hhi : ‖u - u_j‖ < 3 * δ_j) :
    u_j + δ_j • swarmNeckU b_q (sub24Prot_collarQInv b_q u_j δ_j u) = u := by
  let w := δ_j⁻¹ • (u - u_j)
  have hw : ‖w‖ = ‖u - u_j‖ / δ_j := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le), div_eq_inv_mul]
  have hw0 : 0 < ‖w‖ := by rw [hw]; exact div_pos hlo hδ0
  have hw3 : ‖w‖ < 3 := by rw [hw]; exact (div_lt_iff₀ hδ0).mpr hhi
  have hnq := sub24Prot_collarQInv_norm b_q hδ0 hlo hhi
  have hq0 : 0 < (3 - ‖u - u_j‖ / δ_j) / 8 := by rw [← hw]; linarith
  have hsw : swarmNeckU b_q (sub24Prot_collarQInv b_q u_j δ_j u) = w := by
    unfold swarmNeckU
    rw [hnq]
    unfold sub24Prot_collarQInv
    change tgReflX2D b_q
      (((3 - 8 * ((3 - ‖u - u_j‖ / δ_j) / 8)) * ((3 - ‖u - u_j‖ / δ_j) / 8)⁻¹) •
        ((((3 - ‖w‖) / 8) * ‖w‖⁻¹) • tgReflX2D b_q w)) = w
    rw [smul_smul, map_smul, tgReflX2D_invol, ← hw]
    have hc : (3 - 8 * ((3 - ‖w‖) / 8)) * ((3 - ‖w‖) / 8)⁻¹ * ((3 - ‖w‖) / 8 * ‖w‖⁻¹) = 1 := by
      have hpos : (3 - ‖w‖) / 8 ≠ 0 := by linarith
      field_simp [hpos, hw0.ne']; ring
    rw [hc, one_smul]
  rw [hsw]
  dsimp only [w]
  rw [smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul, add_sub_cancel]

/-- **Single-Chart Seam Identity (`sub24Prot_04A_outer_collar_inv_eq`)**:
On the two-sided base collar `(1 - 1/128) * δ_j < ‖u - u_j‖ < (1 + 1/128) * δ_j` and `‖v‖ < 9/8`,
`(S1.B.base k).F (S1.ρ k) (u, v)` equals `(S1.t k).torusMap j (torusChordMap (q_inv u, v))`
identically, with `1/4 < ‖q_inv u‖ < 1/4 + 1/1024` on the torus side `‖u - u_j‖ < δ_j`. -/
theorem sub24Prot_04A_outer_collar_inv_eq
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ b_q : Bool, ∀ (u v : Euc 2),
      (1 - 1 / 128 : ℝ) * (S1.δ k).1 j < ‖u - (S1.C k).u j‖ →
      ‖u - (S1.C k).u j‖ < (1 + 1 / 128 : ℝ) * (S1.δ k).1 j →
      ‖v‖ < 9 / 8 →
      let q := sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u
      (1 / 4 - 1 / 1024 : ℝ) < ‖q‖ ∧ ‖q‖ < 1 / 4 + 1 / 1024 ∧
      (‖u - (S1.C k).u j‖ < (S1.δ k).1 j ↔ 1 / 4 < ‖q‖) ∧
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) =
        (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4 (q, v))) := by
  obtain ⟨b_q, hEq⟩ := hHalfway.outer_collar_eq k j hpar
  have hδ0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  refine ⟨b_q, fun u v hlo hhi hv => ?_⟩
  intro q
  have hu0 : 0 < ‖u - (S1.C k).u j‖ := by nlinarith
  have hu3 : ‖u - (S1.C k).u j‖ < 3 * (S1.δ k).1 j := by nlinarith
  have hnq : ‖q‖ = (3 - ‖u - (S1.C k).u j‖ / (S1.δ k).1 j) / 8 :=
    sub24Prot_collarQInv_norm b_q hδ0 hu0 hu3
  have hdiv_lo : (1 - 1 / 128 : ℝ) < ‖u - (S1.C k).u j‖ / (S1.δ k).1 j :=
    (lt_div_iff₀ hδ0).mpr hlo
  have hdiv_hi : ‖u - (S1.C k).u j‖ / (S1.δ k).1 j < (1 + 1 / 128 : ℝ) :=
    (div_lt_iff₀ hδ0).mpr hhi
  have hq_lo : (1 / 4 - 1 / 1024 : ℝ) < ‖q‖ := by rw [hnq]; linarith
  have hq_hi : ‖q‖ < 1 / 4 + 1 / 1024 := by rw [hnq]; linarith
  have hiff : ‖u - (S1.C k).u j‖ < (S1.δ k).1 j ↔ 1 / 4 < ‖q‖ := by
    rw [hnq, ← div_lt_one hδ0]; constructor <;> intro h <;> linarith
  have hinv := sub24Prot_collarQInv_rightInv b_q hδ0 hu0 hu3
  have hmatch := hEq q v hq_lo hq_hi hv
  change (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4 (q, v))) =
    (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 ((S1.C k).u j + (S1.δ k).1 j • swarmNeckU b_q q, v)) at hmatch
  rw [hinv] at hmatch
  exact ⟨hq_lo, hq_hi, hiff, hmatch.symm⟩

end OuterCollarInverse

/-! ## Section 3: Pure Euclidean Vertical-to-Vertical Multi-Band Exterior Bridge -/

section EucVerticalBridge

/-- **Euclidean Multi-Band Vertical-to-Vertical Exterior Bridge (`sub24Prot_04A_euc_vertical_to_vertical_bridge`)**:
Given any smooth 2D strip diffeomorphism `Ψ : SmoothEucDiffeo 2`, `y : ℝ`, `d > 0`, `ρ_pole > 0`,
`δ_loc > 0`, normal flip `flipW : Bool`, and ANY prescribed exterior radial band `1 < R_lo < R_hi`,
builds a single regular embedded 4D annulus `A_euc : Cdx25B2RegularAnnulus Euc4` going from:
- `s = 1` (exit side near `Ψ(-1/4, y)`): `(a_exit + δ_out • tgReflY2D flipW ξ, R_lo • θ)`, to
- `s = 3/2` (pole side at `Ψ(1/4, y)`): `(Ψ(1/4, y) + ρ_pole • tgReflY2D flipW ξ, R_hi • θ)`,
staying inside `(closedBall (Ψ(1/4, y)) ρ_pole ∪ Ψ '' {|p 0| ≤ 1/4 + d, |p 1 - y| ≤ d}) × {R_lo ≤ ‖v‖ ≤ R_hi}`! -/
theorem sub24Prot_04A_euc_vertical_to_vertical_bridge
    (Ψ : SmoothEucDiffeo 2) (y : ℝ) {d ρ_pole δ_loc R_lo R_hi : ℝ}
    (hd : 0 < d) (hρ : 0 < ρ_pole) (hδloc : 0 < δ_loc)
    (hRlo1 : 1 < R_lo) (hRlt : R_lo < R_hi) (flipW : Bool) :
    let a_pt := Ψ.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y])
    let b_pt := Ψ.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y])
    ∃ (a_exit : Euc 2) (δ_out : ℝ) (A_euc : Cdx25B2RegularAnnulus Euc4),
      0 < δ_out ∧
      a_exit ∈ Metric.ball a_pt δ_loc ∧
      Metric.closedBall a_exit δ_out ⊆ Metric.ball a_pt δ_loc ∧
      (∀ q : attachingRegion,
        A_euc.F (handleToEuc4 q.1) =
          euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_lo • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (b_pt + ρ_pole • tgReflY2D flipW q.1.2.1, R_hi • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        (euc4ToEuc2Prod (A_euc.F z)).1 ∈
          Metric.closedBall b_pt ρ_pole ∪
            (Ψ.toEquiv '' {p : Euc 2 | |p 0| ≤ 1 / 4 + d ∧ |p 1 - y| ≤ d}) ∧
        R_lo ≤ ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ∧
        ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_hi) := by
  intro a_pt b_pt
  let e_band : ℝ := (R_hi - R_lo) / 6
  let R_base : ℝ := R_lo + e_band
  have he0 : 0 < e_band := by dsimp only [e_band]; linarith
  have hRbase_lo : 1 < R_base - e_band / 2 := by dsimp only [R_base, e_band]; linarith
  have hRbase_hi : R_base + 2 * (e_band / 2) < R_hi := by dsimp only [R_base, e_band]; linarith
  obtain ⟨Ψ_adj, δ_w, _, _, _, U_1, Φ₁, hδw0, hδw_le, _, _, _, _, hΨa_adj, _, hdet,
    hU1_open, hU1_sub, hΦ1_cd, hΦ1_bij, hΦ1_inj, hCol1, hCol32, hC1, hC2⟩ :=
    childBAnn_model_framingBridge4D Ψ y (d := d / 2) (ρ_punc := ρ_pole) (R_base := R_base)
      (R_top := R_hi) (ε_band := e_band / 2) (half_pos hd) hρ (half_pos he0) hRbase_lo hRbase_hi flipW
  have hδw_e : δ_w ≤ e_band / 8 := (hδw_le.trans (min_le_right _ _)).trans (by linarith)
  have hΦ1_out (q : attachingRegion) :
      Φ₁ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y + δ_w * q.1.2.1 1]),
          (R_base - δ_w * q.1.2.1 0) • q.1.1.1) := by
    have h := hCol32 (3 / 2) (by linarith) le_rfl q
    simpa only [sub_self, mul_zero, sub_zero] using h
  -- Compact vertical seam segment `K₁` lies in the open `d`-box preimage `O_band`:
  let K₁ : Set (Euc 2) := {v : Euc 2 | v 0 = -(1 / 4 : ℝ) ∧ |v 1 - y| ≤ δ_w}
  let O_band : Set (Euc 2) := (Ψ.toEquiv.symm ∘ Ψ_adj.toEquiv) ⁻¹'
    {p : Euc 2 | |p 0| < 1 / 4 + d ∧ |p 1 - y| < d}
  have hO_open : IsOpen O_band :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs)
        continuous_const)).preimage (Ψ.contDiff_invFun.continuous.comp Ψ_adj.contDiff_toFun.continuous)
  have hK1_comp : IsCompact K₁ := by
    have hcl : IsClosed K₁ :=
      (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs)
          continuous_const)
    refine (isCompact_closedBall (0 : Euc 2) (1 + |y| + δ_w)).of_isClosed_subset hcl fun v hv => ?_
    rw [mem_closedBall_zero_iff]
    have hv0 : |v 0| = 1 / 4 := by rw [hv.1]; norm_num
    have hv1 : |v 1| ≤ |y| + δ_w := by
      have h := abs_add_le (v 1 - y) y; rw [sub_add_cancel] at h; linarith [hv.2]
    have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, hv0, hv1, sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1),
      norm_nonneg v, abs_nonneg y, hδw0]
  have hK1_sub : K₁ ⊆ O_band := fun v hv => by
    let t : ℝ := (v 1 - y) / δ_w
    have ht1 : |t| ≤ 1 := by
      dsimp only [t]; rw [abs_div, abs_of_pos hδw0, div_le_one hδw0]; exact hv.2
    let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he0' : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
      nlinarith only [hsq, norm_nonneg e0]
    let wv : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), t]
    have hwv : ‖wv‖ ≤ 1 := by
      have hsq : ‖wv‖ ^ 2 = t ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [wv]
      nlinarith only [hsq, ht1, sq_abs t, abs_nonneg t, norm_nonneg wv]
    let q : attachingRegion := ⟨(⟨e0, mem_closedBall_zero_iff.mpr he0'.le⟩,
      ⟨wv, mem_closedBall_zero_iff.mpr hwv⟩), mem_sphere_zero_iff_norm.mpr he0'⟩
    let zq : Euc4 := euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)
    have hzq : zq ∈ cdx25B_annulus := cdx25B2_param_mem (by norm_num) le_rfl q
    have hzq_ge : 9 / 8 ≤ ‖(euc4ToEuc2Prod zq).1‖ := by
      rw [show (euc4ToEuc2Prod zq).1 = (3 / 2 : ℝ) • e0 by simp [zq, q, euc4ToEuc2Prod_euc2ProdToEuc4],
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), he0']; norm_num
    have hΦ1_eq : Φ₁ zq = euc2ProdToEuc4 (Ψ_adj.toEquiv v, R_base • e0) := by
      have hv_eq : WithLp.toLp 2 ![-(1 / 4 : ℝ), y + δ_w * q.1.2.1 1] = v := by
        ext i; fin_cases i
        · exact hv.1.symm
        · change y + δ_w * ((v 1 - y) / δ_w) = v 1; field_simp [hδw0.ne']; ring
      have h1 := hΦ1_out q
      rw [hv_eq] at h1
      simpa [zq, q, wv] using h1
    obtain ⟨p, ⟨hp0, hp1⟩, hp_eq⟩ := (hC2 zq hzq hzq_ge).1
    simp only [hΦ1_eq, euc4ToEuc2Prod_euc2ProdToEuc4] at hp_eq
    change |(Ψ.toEquiv.symm (Ψ_adj.toEquiv v)) 0| < 1 / 4 + d ∧
      |(Ψ.toEquiv.symm (Ψ_adj.toEquiv v)) 1 - y| < d
    rw [← hp_eq, Ψ.toEquiv.symm_apply_apply]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ρ_band, hρband0, hρband⟩ := hK1_comp.exists_thickening_subset_open hO_open hK1_sub
  obtain ⟨ρ_loc, hρloc0, hρloc⟩ := Metric.continuousAt_iff.mp
    Ψ_adj.contDiff_toFun.continuous.continuousAt (δ_loc / 2) (half_pos hδloc)
  let d_exit : ℝ := min (ρ_band / 2) (ρ_loc / 2)
  have hdexit0 : 0 < d_exit := lt_min (half_pos hρband0) (half_pos hρloc0)
  have hRgap : R_lo + 2 * δ_w < R_base := by dsimp only [R_base]; linarith [he0, hδw_e]
  obtain ⟨p_turn, δ_out, U_2, Φ₂, hpt0, hpt1, hδout0, hδout_le, hU2_open, hU2_sub, hΦ2_cd,
    hΦ2_bij, hΦ2_inj, hBdy1_2, hBdy32_2, hRange2⟩ :=
    childBAnn_model_exitTurn4D Ψ_adj y hdexit0 hδw0 hRlo1 hRgap (by positivity : (0 : ℝ) < δ_loc / 4) flipW hdet
  let a_exit : Euc 2 := Ψ_adj.toEquiv p_turn
  have ha_exit_ball : a_exit ∈ Metric.ball a_pt (δ_loc / 2) := by
    dsimp only [a_exit, a_pt]
    rw [Metric.mem_ball, ← hΨa_adj]
    refine hρloc ?_
    rw [dist_eq_norm]
    have hsq : ‖p_turn - WithLp.toLp 2 ![-(1 / 4 : ℝ), y]‖ ^ 2 = (p_turn 0 + 1 / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [hpt1, sub_neg_eq_add]
    have hle : d_exit ≤ ρ_loc / 2 := min_le_right _ _
    nlinarith only [hsq, hpt0, hle, hdexit0, hρloc0, sq_abs (p_turn 0 + 1 / 4),
      abs_nonneg (p_turn 0 + 1 / 4), norm_nonneg (p_turn - WithLp.toLp 2 ![-(1 / 4 : ℝ), y])]
  have hδout_loc : δ_out ≤ δ_loc / 4 := hδout_le.trans (min_le_right _ _)
  have hExitBall_sub : Metric.closedBall a_exit δ_out ⊆ Metric.ball a_pt δ_loc := fun u hu => by
    rw [Metric.mem_ball]
    calc dist u a_pt ≤ dist u a_exit + dist a_exit a_pt := dist_triangle _ _ _
      _ < δ_out + δ_loc / 2 := add_lt_add_of_le_of_lt (Metric.mem_closedBall.mp hu) (Metric.mem_ball.mp ha_exit_ball)
      _ < δ_loc := by linarith
  let Ann1 : Cdx25B2RegularAnnulus Euc4 := {
    U := U_1, F := Φ₁, hU := hU1_open, hSub := hU1_sub,
    hcd := contMDiffOn_iff_contDiffOn.mpr hΦ1_cd,
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hΦ1_bij z hz,
    hinj := hΦ1_inj }
  let Ann2 : Cdx25B2RegularAnnulus Euc4 := {
    U := U_2, F := Φ₂, hU := hU2_open, hSub := hU2_sub,
    hcd := contMDiffOn_iff_contDiffOn.mpr hΦ2_cd,
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hΦ2_bij z hz,
    hinj := hΦ2_inj }
  let V_room : Set Euc4 :=
    {z : Euc4 | |(Ψ.toEquiv.symm (euc4ToEuc2Prod z).1) 0| < 1 / 4 + d ∧
      |(Ψ.toEquiv.symm (euc4ToEuc2Prod z).1) 1 - y| < d ∧
      R_lo < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < R_hi}
  have hVroom_open : IsOpen V_room :=
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (Ψ.contDiff_invFun.continuous.comp euc4FstCLM.continuous)).abs continuous_const).inter
      ((isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (Ψ.contDiff_invFun.continuous.comp euc4FstCLM.continuous)).sub continuous_const).abs)
        continuous_const).inter
        ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const))))
  have hSeam : ∀ q : attachingRegion,
      Ann1.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Ann2.F (handleToEuc4 q.1) := fun q =>
    (hΦ1_out q).trans (hBdy1_2 q).symm
  have hDisj : Disjoint (Ann1.F '' cdx25B_openAnnulus) (Ann2.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz₁a : z₁ ∈ cdx25B_annulus := ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    have hr2 := hRange2 z₂ hz₂
    by_cases hle : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 9 / 8
    · have h1 := (hC1 z₁ hz₁a hle).2.1
      change Φ₂ z₂ = Φ₁ z₁ at hEq
      rw [← hEq] at h1
      linarith [hr2.2.2.2.2.1]
    · have h1 := (hC2 z₁ hz₁a (le_of_not_ge hle)).2.2.2 hz₁.2.1
      change Φ₂ z₂ = Φ₁ z₁ at hEq
      rw [← hEq] at h1
      linarith [hr2.2.1]
  have hRoom : ∀ q : attachingRegion, Ann2.F (handleToEuc4 q.1) ∈ V_room := fun q => by
    change Φ₂ (handleToEuc4 q.1) ∈ V_room
    rw [hBdy1_2 q]
    have hq0 : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hq1 : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hvK : (WithLp.toLp 2 ![-(1 / 4 : ℝ), y + δ_w * q.1.2.1 1] : Euc 2) ∈ K₁ := by
      refine ⟨rfl, ?_⟩
      change |y + δ_w * q.1.2.1 1 - y| ≤ δ_w
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hδw0]
      exact mul_le_of_le_one_right hδw0.le hq1
    have hvO := hK1_sub hvK
    have hnormv : ‖(R_base - δ_w * q.1.2.1 0) • q.1.1.1‖ = R_base - δ_w * q.1.2.1 0 := by
      have hpos : 0 < R_base - δ_w * q.1.2.1 0 := by
        have := (abs_le.mp hq0).2; dsimp only [R_base]; nlinarith [he0, hδw_e, hRlo1]
      rw [norm_smul, Real.norm_of_nonneg hpos.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hvO.1
    · simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hvO.2
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnormv]
      have := (abs_le.mp hq0).2; dsimp only [R_base]; nlinarith [he0, hδw_e]
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnormv]
      have := (abs_le.mp hq0).1; dsimp only [R_base, e_band]; nlinarith [he0, hδw_e]
  obtain ⟨A_join, hJ_in, hJ_out, hJ_sub, _⟩ :=
    cdx25B2_join_annuli Ann1 Ann2 hVroom_open hSeam hDisj hRoom
  obtain ⟨A_rev, hRev_in, hRev_out, hRev_img, _⟩ := sub24Prot_04A_reverse_annulus A_join
  refine ⟨a_exit, δ_out, A_rev, hδout0, Metric.ball_subset_ball (by linarith) ha_exit_ball, hExitBall_sub, ?_, ?_, ?_⟩
  · intro q; rw [hRev_in q, hJ_out q]; exact hBdy32_2 q
  · intro q
    rw [hRev_out q, hJ_in q]
    have h1 := hCol1 1 le_rfl (by norm_num) q
    simp only [one_smul, sub_self, mul_zero, sub_zero] at h1
    exact h1
  · intro z hz
    have hmem : A_rev.F z ∈ (Ann1.F '' cdx25B_annulus ∪ V_room) ∪ Ann2.F '' cdx25B_annulus :=
      hJ_sub (hRev_img ▸ ⟨z, hz, rfl⟩)
    rcases hmem with (⟨w, hw, hEq⟩ | hV) | ⟨w, hw, hEq⟩
    · rw [← hEq]
      by_cases hle : ‖(euc4ToEuc2Prod w).1‖ ≤ 9 / 8
      · obtain ⟨hx, hrlo, hrhi⟩ := hC1 w hw hle
        exact ⟨Or.inl hx, by linarith [hrlo, he0, hδw0], hrhi⟩
      · obtain ⟨⟨p, ⟨hp0, hp1⟩, hp_eq⟩, hrlo, hrhi, _⟩ := hC2 w hw (le_of_not_ge hle)
        refine ⟨Or.inr ⟨p, ⟨by linarith, by linarith⟩, hp_eq⟩, ?_, ?_⟩
        · linarith [hrlo, he0, hδw0]
        · linarith [hrhi, he0, hδw_e]
    · refine ⟨Or.inr ⟨Ψ.toEquiv.symm (euc4ToEuc2Prod (A_rev.F z)).1,
        ⟨hV.1.le, hV.2.1.le⟩, Ψ.toEquiv.apply_symm_apply _⟩, hV.2.2.1.le, hV.2.2.2.le⟩
    · rw [← hEq]
      obtain ⟨hu0lo, hu0hi, hu1, hrlo, hrhi, _⟩ := hRange2 w hw
      set uv := Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Φ₂ w)).1
      let v0 : Euc 2 := WithLp.toLp 2 ![-(1 / 4 : ℝ), uv 1]
      have hdist : dist uv v0 < ρ_band := by
        rw [dist_eq_norm]
        have hsq : ‖uv - v0‖ ^ 2 = (uv 0 + 1 / 4) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v0, sub_neg_eq_add]
        have hle : d_exit ≤ ρ_band / 2 := min_le_left _ _
        nlinarith only [hsq, hu0lo, hu0hi, hle, hdexit0, hρband0, norm_nonneg (uv - v0)]
      have huvO := hρband (Metric.mem_thickening_iff.mpr ⟨v0, ⟨rfl, hu1⟩, hdist⟩)
      have hpsi : Ψ_adj.toEquiv uv = (euc4ToEuc2Prod (Φ₂ w)).1 := Ψ_adj.toEquiv.apply_symm_apply _
      refine ⟨Or.inr ⟨Ψ.toEquiv.symm (euc4ToEuc2Prod (Φ₂ w)).1, ?_,
        Ψ.toEquiv.apply_symm_apply _⟩, hrlo, ?_⟩
      · change |(Ψ.toEquiv.symm (Ψ_adj.toEquiv uv)) 0| < 1 / 4 + d ∧
          |(Ψ.toEquiv.symm (Ψ_adj.toEquiv uv)) 1 - y| < d at huvO
        rw [hpsi] at huvO; exact ⟨huvO.1.le, huvO.2.le⟩
      · linarith [hrhi, hδw_e, he0]

end EucVerticalBridge

/-! ## Section 4: Lifted Multi-Band Exterior Seam-to-Pole Tube Factory on `(S1.B.base k).F (S1.ρ k)` -/

section LiftedBaseFactory

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

private lemma norm_euc4_sq_split_04A (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring

private lemma sub24Prot_04A_torusChordMap_mem_modelPunc {q v : Euc 2}
    (hq_lo : 1 / 4 ≤ ‖q‖) (hq_hi : ‖q‖ < 1) (hv : ‖v‖ ≤ 1) :
    torusChordMap (euc2ProdToEuc4 (q, v)) ∈ modelPuncturedTorus4D := by
  have hq0 : |q 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans (by linarith only [hq_hi])
  have hq1 : |q 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans (by linarith only [hq_hi])
  let θ : BoundaryS1 := ⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩
  let φ : BoundaryS1 := ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩
  let v' : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv⟩
  refine ⟨((θ, φ), v'), ⟨?_, trivial⟩, ?_⟩
  · change (1 / 16 : ℝ) ≤ ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
    rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
    have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]; nlinarith only [hq_lo]
  · unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma sub24Prot_04A_mem_torusChordOpenDom_of_lt {θ φ : BoundaryS1} {v : ClosedD2}
    (hsq : ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 < 1) :
    let w := torusThickMap θ.1 φ.1 v.1
    w ∈ torusChordOpenDom ∧
      ‖(euc4ToEuc2Prod (torusChordInv w)).1‖ ^ 2 =
        ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
      (euc4ToEuc2Prod (torusChordInv w)).2 = v.1 := by
  intro w
  have hθ1 : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hφ1 : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
  have hv1 : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hv0 : |v.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv1).trans_lt (by norm_num)
  have hv1' : |v.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv1).trans_lt (by norm_num)
  obtain ⟨k1, k2, k3, hdom⟩ := torusThickInv_leftInverse_open hθ1 hφ1 hv0 hv1'
  have hpos_coord : ∀ u : Euc 2, ‖u‖ = 1 → ‖u - torusBaseE0‖ ^ 2 < 2 → 0 < u 0 := fun u hu hlt => by
    have h1 : ‖u - torusBaseE0‖ ^ 2 = (u 0 - 1) ^ 2 + (u 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusBaseE0, Real.norm_eq_abs, sq_abs]
    have h2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      have hsq' := EuclideanSpace.norm_sq_eq u; rw [hu, Fin.sum_univ_two] at hsq'
      simpa [Real.norm_eq_abs, sq_abs] using hsq'.symm
    nlinarith
  have hθ_lt : ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 < 2 := by
    nlinarith [hsq, sq_nonneg ‖(φ : Euc 2) - torusBaseE0‖]
  have hφ_lt : ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 < 2 := by
    nlinarith [hsq, sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
  have hw_cd : w ∈ torusChordOpenDom :=
    ⟨hdom,
      by rw [k1]; linarith [hpos_coord θ.1 hθ1 hθ_lt],
      by rw [k2]; linarith [hpos_coord φ.1 hφ1 hφ_lt]⟩
  have hfst := torusChordInv_fst_norm_sq hw_cd
  rw [k1, k2] at hfst
  have hsnd : (euc4ToEuc2Prod (torusChordInv w)).2 = v.1 := by
    unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
  exact ⟨hw_cd, hfst, hsnd⟩

/-- **Universal Multi-Band Exterior Seam-to-Pole Tube Factory (`sub24Prot_04A_exterior_seam_to_pole_factory`)**:
Given `S1`, `hHalfway`, `sep`, `hClear_car`, partner `.parallelTorus` `(k, j)`, a strict retained
donor pole `z_pole ∈ OpenD2` (`∀ i, δ_i < ‖z_pole - u_i‖`, `W_k.core z_pole ≠ Qv.Q.q k`), and ANY
closed obstacle `Z_ext` disjoint from `S1.B.swarmRetainedBase S1.ρ k ∪ ((S1.t k).torusMap j '' modelPuncturedTorus4D)`,
returns ONE shared open regular injective domain `V_B`, seam reflection `b_q`, and uniform
`ε_ext ∈ (0, 1/8)` such that for **EVERY** prescribed radial sub-band `1 < R_lo < R_hi < 1 + ε_ext`,
every small `ρ_pole ∈ (0, ρ_pole_max]`, and every `flipW : Bool`, there is a regular 4D annulus
`A : Cdx25B2RegularAnnulus M` whose:
- `s = 1` face sits strictly on the **torus side** of the Stage-1 seam (`1/4 < ‖q_inv u‖ < 1/4 + 1/1024`,
  identified identically via `hHalfway.outer_collar_eq` with `(S1.t k).torusMap j ∘ torusChordMap`),
- `s = 3/2` face is the flat vertical outward meridian cylinder `(S1.B.base k).F (S1.ρ k) (z_pole + ρ_pole • tgReflY2D flipW ξ, R_hi • θ)`,
- entire image lies inside `Φ_B '' (V_B ∩ {R_lo ≤ ‖v‖ ≤ R_hi}) ∩ interior (S1.B.N k)`,
- entire image is 100% disjoint from `⋃ m, S1.T m`, `stage3WhitneyObstacle`, `v0AllCapBdy Qv`,
  `⋃ m, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core`, and `Z_ext`, and
- any two tubes built by this factory with disjoint radial bands (`R_hi₁ < R_lo₂`) are
  **automatically pairwise disjoint in 4D**! -/
theorem sub24Prot_04A_exterior_seam_to_pole_factory
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear_car : P1AStage4Stage1Clear ε Z_extra S1)
    (hNeckSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (z_pole : ClosedD2) (hz_open : ‖z_pole.1‖ < 1)
    (hz_ret : ∀ i : Fin (S1.C k).g, (S1.δ k).1 i < ‖z_pole.1 - (S1.C k).u i‖)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_base : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z_ext)
    (hZext_tor : Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_ext) :
    let Φ_B := (S1.B.base k).F (S1.ρ k)
    ∃ (b_q : Bool) (V_B : Set Euc4) (ε_ext ρ_pole_max : ℝ),
      IsOpen V_B ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_B V_B ∧
      (∀ z ∈ V_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_B z) ∘ Φ_B) z)) ∧
      Set.InjOn Φ_B V_B ∧
      0 < ε_ext ∧ ε_ext < 1 / 8 ∧ 0 < ρ_pole_max ∧
      ∀ {R_lo R_hi ρ_pole : ℝ} (flipW : Bool),
        1 < R_lo → R_lo < R_hi → R_hi < 1 + ε_ext →
        0 < ρ_pole → ρ_pole ≤ ρ_pole_max →
        ∃ (a_exit : Euc 2) (δ_out : ℝ) (A : Cdx25B2RegularAnnulus M),
          0 < δ_out ∧
          (∀ u ∈ Metric.closedBall a_exit δ_out,
            (1 - 1 / 128 : ℝ) * (S1.δ k).1 j < ‖u - (S1.C k).u j‖ ∧
            ‖u - (S1.C k).u j‖ < (S1.δ k).1 j ∧
            1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u‖ ∧
            ‖sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u‖ < 1 / 4 + 1 / 1024) ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D flipW q.1.2.1
            A.F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            A.F (handleToEuc4 q.1) = (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u_q, R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 (z_pole.1 + ρ_pole • tgReflY2D flipW q.1.2.1, R_hi • q.1.1.1))) ∧
          A.F '' cdx25B_annulus ⊆
            Φ_B '' (V_B ∩ {w : Euc4 | R_lo ≤ ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ R_hi}) ∧
          A.F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            (A.F '' cdx25B_annulus) ∧
          Disjoint (A.F '' cdx25B_annulus)
            ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
              stage3WhitneyObstacle P Qv.Q.S.F' ∪
              v0AllCapBdy Qv ∪
              (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
              Z_ext) := by
  classical
  intro Φ_B
  obtain ⟨b_q, hCollar⟩ := sub24Prot_04A_outer_collar_inv_eq hHalfway k j hpar
  have hδ0 : ∀ i : Fin (S1.C k).g, 0 < (S1.δ k).1 i := (S1.C k).size_pos (S1.δ k)
  have hδj0 : 0 < (S1.δ k).1 j := hδ0 j
  have hChartOK := (S1.B.base k).chartOK (S1.ρ k)
  -- Step 1: Open injective neighborhood `V_B = thickening r₀ K_ret` of `K_ret` via `r2b_injOn_open_nhds_of_compact`.
  let K_ret : Set Euc4 :=
    handleToEuc4 '' {p : StandardHandle | ∀ i : Fin (S1.C k).g, (S1.δ k).1 i ≤ ‖(p.1 : Euc 2) - (S1.C k).u i‖}
  have hKret_cpt : IsCompact K_ret := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hcl : IsClosed {p : StandardHandle | ∀ i : Fin (S1.C k).g, (S1.δ k).1 i ≤ ‖(p.1 : Euc 2) - (S1.C k).u i‖} := by
      rw [show {p : StandardHandle | ∀ i : Fin (S1.C k).g, (S1.δ k).1 i ≤ ‖(p.1 : Euc 2) - (S1.C k).u i‖} =
          ⋂ i : Fin (S1.C k).g, {p : StandardHandle | (S1.δ k).1 i ≤ ‖(p.1 : Euc 2) - (S1.C k).u i‖} by
        ext p; simp]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    have hcont_h : Continuous handleToEuc4 :=
      euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact hcl.isCompact.image hcont_h
  obtain ⟨r₀_raw, hr₀raw0, hr₀raw_sub, hr₀raw_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hChartOK.1 hKret_cpt hChartOK.2.2.2.1
      hChartOK.2.1 hChartOK.2.2.1 hChartOK.2.2.2.2.1
  have hO_N : IsOpen (Metric.thickening r₀_raw K_ret ∩ Φ_B ⁻¹' interior (S1.B.N k)) :=
    (hChartOK.2.1.mono hr₀raw_sub).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening isOpen_interior
  obtain ⟨r_N, hrN0, hrN_sub⟩ := hKret_cpt.exists_thickening_subset_open hO_N fun z hz =>
    ⟨Metric.self_subset_thickening hr₀raw0 K_ret hz, S1.B.base_sub k (S1.ρ k) ⟨z, hz, rfl⟩⟩
  let r₀ : ℝ := min r_N r₀_raw
  have hr₀0 : 0 < r₀ := lt_min hrN0 hr₀raw0
  have hr₀_sub : Metric.thickening r₀ K_ret ⊆ (S1.B.base k).UF (S1.ρ k) :=
    (Metric.thickening_mono (min_le_right _ _) _).trans hr₀raw_sub
  have hr₀_inj : Set.InjOn Φ_B (Metric.thickening r₀ K_ret) :=
    hr₀raw_inj.mono (Metric.thickening_mono (min_le_right _ _) _)
  have hr₀_N : ∀ z ∈ Metric.thickening r₀ K_ret, Φ_B z ∈ interior (S1.B.N k) :=
    fun z hz => (hrN_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2
  let V_B : Set Euc4 := Metric.thickening r₀ K_ret
  have hVB_open : IsOpen V_B := Metric.isOpen_thickening
  have hVB_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_B V_B := hChartOK.2.1.mono hr₀_sub
  have hVB_bij : ∀ z ∈ V_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_B z) ∘ Φ_B) z) :=
    fun z hz => hChartOK.2.2.1 z (hr₀_sub hz)
  -- Step 2: Choose seam split `η_split` and inward margin `η_seam` so `K_near` maps into `V_B`.
  let η_split : ℝ := min (1 / 2048 : ℝ) (r₀ / (32 * (S1.δ k).1 j))
  have hηsplit0 : 0 < η_split := lt_min (by norm_num) (by positivity)
  have hηsplit_le : η_split ≤ 1 / 2048 := min_le_left _ _
  have hηsplit_r0 : 8 * η_split * (S1.δ k).1 j ≤ r₀ / 4 := by
    have h1 : η_split ≤ r₀ / (32 * (S1.δ k).1 j) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (S1.δ k).1 j)).mp h1
    linarith
  let η_seam : ℝ := 4 * η_split
  have hηseam0 : 0 < η_seam := by dsimp only [η_seam]; positivity
  have hηseam_lt : η_seam < 1 / 128 := by dsimp only [η_seam]; linarith
  have hηseam_r0 : η_seam * (S1.δ k).1 j ≤ r₀ / 8 := by dsimp only [η_seam]; linarith
  -- Step 3: Build smooth 2D strip diffeo `Ψ` from torus-side seam point `a_seam` to `z_pole.1`.
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
    nlinarith only [hsq, norm_nonneg e0]
  let a_seam : Euc 2 := (S1.C k).u j + ((1 - η_seam / 2) * (S1.δ k).1 j) • e0
  have ha_dist_j : ‖a_seam - (S1.C k).u j‖ = (1 - η_seam / 2) * (S1.δ k).1 j := by
    dsimp only [a_seam]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by nlinarith), he0_norm, mul_one]
  have ha_open : a_seam ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]
    calc ‖a_seam‖ ≤ ‖(S1.C k).u j‖ + ‖((1 - η_seam / 2) * (S1.δ k).1 j) • e0‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖ + (1 - η_seam / 2) * (S1.δ k).1 j := by
          rw [norm_smul, Real.norm_of_nonneg (by nlinarith), he0_norm, mul_one]
      _ < ‖(S1.C k).u j‖ + (S1.δ k).1 j := by nlinarith
      _ < 1 := (S1.C k).size_in (S1.δ k) j
  have ha_ne_z : a_seam ≠ z_pole.1 := fun h => by
    have h1 := hz_ret j; rw [← h, ha_dist_j] at h1; nlinarith
  let r_disc (i : Fin (S1.C k).g) : ℝ :=
    if i = j then (1 - η_seam) * (S1.δ k).1 j else (S1.δ k).1 i
  have hrdisc0 (i : Fin (S1.C k).g) : 0 < r_disc i := by
    dsimp only [r_disc]; split_ifs with h
    · nlinarith
    · exact hδ0 i
  have hrdisc_le (i : Fin (S1.C k).g) : r_disc i ≤ (S1.δ k).1 i := by
    dsimp only [r_disc]; split_ifs with h
    · subst h; nlinarith
    · exact le_rfl
  let D : Fin (S1.C k).g → EmbeddedDisc2D :=
    fun i => EmbeddedDisc2D.ofRoundBall ((S1.C k).u i) (hrdisc0 i)
  have hD_eq (i : Fin (S1.C k).g) : (D i).disc = Metric.closedBall ((S1.C k).u i) (r_disc i) := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖((S1.C k).u i + r_disc i • u) - (S1.C k).u i‖ ≤ r_disc i
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrdisc0 i).le]
      exact mul_le_of_le_one_right (hrdisc0 i).le (mem_closedBall_zero_iff.mp hu)
    · intro hx
      refine ⟨(r_disc i)⁻¹ • (x - (S1.C k).u i), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrdisc0 i).le),
          inv_mul_le_iff₀ (hrdisc0 i), mul_one]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      · change (S1.C k).u i + r_disc i • ((r_disc i)⁻¹ • (x - (S1.C k).u i)) = x
        rw [smul_smul, mul_inv_cancel₀ (hrdisc0 i).ne', one_smul, add_sub_cancel]
  have hD_sub : ∀ i, (D i).disc ⊆ OpenD2 := fun i x hx => by
    rw [hD_eq] at hx
    rw [OpenD2, mem_ball_zero_iff]
    have h1 : ‖x - (S1.C k).u i‖ ≤ (S1.δ k).1 i :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx : ‖x - (S1.C k).u i‖ ≤ r_disc i).trans (hrdisc_le i)
    have htri := norm_add_le (x - (S1.C k).u i) ((S1.C k).u i)
    rw [sub_add_cancel] at htri
    linarith [(S1.C k).size_in (S1.δ k) i]
  have hD_pw : Pairwise fun i₁ i₂ => Disjoint (D i₁).disc (D i₂).disc := fun i₁ i₂ hne => by
    dsimp only; rw [hD_eq, hD_eq, Set.disjoint_left]
    intro x hx1 hx2
    have h1 : ‖x - (S1.C k).u i₁‖ ≤ (S1.δ k).1 i₁ :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx1 : _ ≤ r_disc i₁).trans (hrdisc_le i₁)
    have h2 : ‖x - (S1.C k).u i₂‖ ≤ (S1.δ k).1 i₂ :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx2 : _ ≤ r_disc i₂).trans (hrdisc_le i₂)
    have hgap := (S1.C k).size_gap (S1.δ k) hne
    have htri := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u i₁) x ((S1.C k).u i₂)
    rw [norm_sub_rev ((S1.C k).u i₁) x] at htri
    linarith
  have hD_ab : ∀ i, a_seam ∉ (D i).disc ∧ z_pole.1 ∉ (D i).disc := fun i => by
    rw [hD_eq]; constructor
    · intro hm
      have h1 : ‖a_seam - (S1.C k).u i‖ ≤ r_disc i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hm
      by_cases hij : i = j
      · subst hij; rw [ha_dist_j] at h1; dsimp only [r_disc] at h1; simp only [↓reduceIte] at h1; nlinarith
      · have hgap := (S1.C k).size_gap (S1.δ k) hij
        have htri := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u i) a_seam ((S1.C k).u j)
        rw [norm_sub_rev ((S1.C k).u i) a_seam, ha_dist_j] at htri
        have hle := hrdisc_le i
        nlinarith
    · intro hm
      have h1 : ‖z_pole.1 - (S1.C k).u i‖ ≤ (S1.δ k).1 i :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hm : _ ≤ r_disc i).trans (hrdisc_le i)
      linarith [hz_ret i]
  obtain ⟨Ψ_homeo, y_arc, d_strip, hd0, hΨ_cd, hΨ_symm_cd, _, hΨ_a, hΨ_b, hΨ_box⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 a_seam z_pole.1 ha_ne_z ha_open
      (mem_ball_zero_iff.mpr hz_open) Set.finite_empty (notMem_empty _) (notMem_empty _)
      D hD_sub hD_pw hD_ab (fun _ => disjoint_empty _)
  let Ψ : SmoothEucDiffeo 2 := {
    toEquiv := Ψ_homeo.toEquiv
    contDiff_toFun := hΨ_cd
    contDiff_invFun := hΨ_symm_cd }
  -- Step 4: Compact strip `K_strip` and pole ball `closedBall z_pole.1 ρ_pole_max` inside `K_strip`.
  let Box2 : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ 1 / 4 + d_strip ∧ |p 1 - y_arc| ≤ d_strip}
  let K_strip : Set (Euc 2) := Ψ.toEquiv '' Box2
  have hBox2_cpt : IsCompact Box2 := by
    have hcl : IsClosed Box2 :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs)
          continuous_const)
    refine (isCompact_closedBall (0 : Euc 2) (1 + |y_arc| + 2 * d_strip)).of_isClosed_subset hcl fun p hp => ?_
    rw [mem_closedBall_zero_iff]
    have hp1 : |p 1| ≤ |y_arc| + d_strip := by
      have h := abs_add_le (p 1 - y_arc) y_arc; rw [sub_add_cancel] at h; linarith [hp.2]
    have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, hp.1, hp1, sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1),
      norm_nonneg p, abs_nonneg y_arc, hd0]
  have hKstrip_cpt : IsCompact K_strip := hBox2_cpt.image Ψ.contDiff_toFun.continuous
  have hKstrip_props : ∀ u ∈ K_strip,
      ‖u‖ < 1 ∧ (∀ i : Fin (S1.C k).g, r_disc i < ‖u - (S1.C k).u i‖) := by
    rintro u ⟨p, ⟨hp0, hp1⟩, rfl⟩
    obtain ⟨hopen, _, hnotD⟩ := hΨ_box p hp0 hp1
    refine ⟨mem_ball_zero_iff.mp hopen, fun i => ?_⟩
    by_contra hle; push Not at hle
    exact hnotD i (by rw [hD_eq, Metric.mem_closedBall, dist_eq_norm]; exact hle)
  -- Pick `ρ_pole_max > 0` so `closedBall z_pole.1 ρ_pole_max ⊆ K_strip`:
  have hPole_open : IsOpen (Ψ.toEquiv '' {p : Euc 2 | |p 0| < 1 / 4 + d_strip ∧ |p 1 - y_arc| < d_strip}) := by
    have hEq : Ψ.toEquiv '' {p : Euc 2 | |p 0| < 1 / 4 + d_strip ∧ |p 1 - y_arc| < d_strip} =
        Ψ.toEquiv.symm ⁻¹' {p : Euc 2 | |p 0| < 1 / 4 + d_strip ∧ |p 1 - y_arc| < d_strip} := by
      ext u; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hu; exact ⟨Ψ.toEquiv.symm u, hu, Ψ.toEquiv.apply_symm_apply u⟩
    rw [hEq]
    exact ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs)
        continuous_const)).preimage Ψ.contDiff_invFun.continuous
  have hz_mem_open : z_pole.1 ∈ Ψ.toEquiv '' {p : Euc 2 | |p 0| < 1 / 4 + d_strip ∧ |p 1 - y_arc| < d_strip} :=
    ⟨WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc],
      ⟨by change |(1 / 4 : ℝ)| < 1 / 4 + d_strip; rw [abs_of_pos (by norm_num)]; linarith,
       by change |y_arc - y_arc| < d_strip; simpa using hd0⟩, hΨ_b⟩
  obtain ⟨ρ_pole_b, hρpb0, hρpb_sub⟩ := Metric.isOpen_iff.mp hPole_open z_pole.1 hz_mem_open
  let ρ_pole_max : ℝ := ρ_pole_b / 2
  have hρpmax0 : 0 < ρ_pole_max := half_pos hρpb0
  have hPoleBall_sub : Metric.closedBall z_pole.1 ρ_pole_max ⊆ K_strip := fun u hu => by
    obtain ⟨p, ⟨hp0, hp1⟩, rfl⟩ := hρpb_sub (Metric.closedBall_subset_ball (half_lt_self hρpb0) hu)
    exact ⟨p, ⟨hp0.le, hp1.le⟩, rfl⟩
  -- Step 5: Every `(u, v) ∈ K_strip × ClosedD2` lies in `V_B`, `interior (S1.B.N k)`? Wait: prove
  -- membership in `V_B`, `interior (S1.B.N k)`, and avoidance of `Z_other ∪ (torusMap j '' K_far)`!
  have hKstrip_mem_VB : ∀ u ∈ K_strip, ∀ v : Euc 2, ‖v‖ ≤ 1 + min (r₀ / 4) (1 / 16) →
      euc2ProdToEuc4 (u, v) ∈ V_B := fun u hu v hv => by
    obtain ⟨hu1, hdisc⟩ := hKstrip_props u hu
    let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv₀_le : ‖v₀‖ ≤ 1 := by
      dsimp only [v₀]; split_ifs with h
      · exact h
      · have hp : 0 < ‖v‖ := by linarith
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hv_dist : ‖v - v₀‖ ≤ min (r₀ / 4) (1 / 16) := by
      dsimp only [v₀]; split_ifs with h
      · rw [sub_self, norm_zero]; exact le_min (by positivity) (by norm_num)
      · have hp : 0 < ‖v‖ := by linarith
        have h1lt : 1 < ‖v‖ := lt_of_not_ge h
        rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
          Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1lt.le),
          sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
        linarith
    by_cases huj : (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖
    · have hp_ret : euc2ProdToEuc4 (u, v₀) ∈ K_ret :=
        ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ⟨v₀, mem_closedBall_zero_iff.mpr hv₀_le⟩),
          fun i => by
            by_cases hij : i = j
            · subst hij; exact huj
            · have hi := hdisc i; dsimp only [r_disc] at hi; simp only [hij, ↓reduceIte] at hi; exact hi.le, rfl⟩
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v₀), hp_ret, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀)‖ ^ 2 = ‖v - v₀‖ ^ 2 := by
        rw [show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀) = euc2ProdToEuc4 (0, v - v₀) by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
        rw [norm_euc4_sq_split_04A, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero, zero_pow two_ne_zero, zero_add]
      have hle : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀)‖ ≤ r₀ / 4 := by
        have h1 : ‖v - v₀‖ ≤ r₀ / 4 := hv_dist.trans (min_le_left _ _)
        nlinarith only [hsq, h1, norm_nonneg (v - v₀), norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀))]
      linarith
    · push Not at huj
      have hj_gt := hdisc j; dsimp only [r_disc] at hj_gt; simp only [↓reduceIte] at hj_gt
      have hpos_uj : 0 < ‖u - (S1.C k).u j‖ := by nlinarith
      let u₀ : Euc 2 := (S1.C k).u j + ((S1.δ k).1 j * ‖u - (S1.C k).u j‖⁻¹) • (u - (S1.C k).u j)
      have hu0_j : ‖u₀ - (S1.C k).u j‖ = (S1.δ k).1 j := by
        dsimp only [u₀]; rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hδj0.le (inv_nonneg.mpr hpos_uj.le)),
          mul_assoc, inv_mul_cancel₀ hpos_uj.ne', mul_one]
      have hu0_1 : ‖u₀‖ ≤ 1 := by
        calc ‖u₀‖ ≤ ‖(S1.C k).u j‖ + ‖u₀ - (S1.C k).u j‖ := by
              have h := norm_add_le ((S1.C k).u j) (u₀ - (S1.C k).u j); rwa [add_sub_cancel] at h
          _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by rw [hu0_j]
          _ ≤ 1 := ((S1.C k).size_in (S1.δ k) j).le
      have hu0_ret : ∀ i : Fin (S1.C k).g, (S1.δ k).1 i ≤ ‖u₀ - (S1.C k).u i‖ := fun i => by
        by_cases hij : i = j
        · subst hij; exact hu0_j.ge
        · have hgap := (S1.C k).size_gap (S1.δ k) hij
          have htri := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u i) u₀ ((S1.C k).u j)
          rw [norm_sub_rev ((S1.C k).u i) u₀, hu0_j] at htri; linarith
      have hu_dist : ‖u - u₀‖ ≤ r₀ / 8 := by
        have hsub : u - u₀ = (1 - (S1.δ k).1 j * ‖u - (S1.C k).u j‖⁻¹) • (u - (S1.C k).u j) := by
          dsimp only [u₀]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
          rw [sub_nonpos, le_mul_inv_iff₀ hpos_uj, one_mul]; exact huj.le)]
        have hmul : -((1 - (S1.δ k).1 j * ‖u - (S1.C k).u j‖⁻¹) * ‖u - (S1.C k).u j‖) =
            (S1.δ k).1 j - ‖u - (S1.C k).u j‖ := by field_simp [hpos_uj.ne']; ring
        rw [neg_sub, show ((S1.δ k).1 j * ‖u - (S1.C k).u j‖⁻¹ - 1) * ‖u - (S1.C k).u j‖ =
          (S1.δ k).1 j - ‖u - (S1.C k).u j‖ by field_simp [hpos_uj.ne']]
        nlinarith [hj_gt, hηseam_r0]
      have hp_ret : euc2ProdToEuc4 (u₀, v₀) ∈ K_ret :=
        ⟨(⟨u₀, mem_closedBall_zero_iff.mpr hu0_1⟩, ⟨v₀, mem_closedBall_zero_iff.mpr hv₀_le⟩), hu0_ret, rfl⟩
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, v₀), hp_ret, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u₀, v₀)‖ ^ 2 = ‖u - u₀‖ ^ 2 + ‖v - v₀‖ ^ 2 := by
        rw [show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u₀, v₀) = euc2ProdToEuc4 (u - u₀, v - v₀) by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
        rw [norm_euc4_sq_split_04A, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hv_le : ‖v - v₀‖ ≤ r₀ / 4 := hv_dist.trans (min_le_left _ _)
      nlinarith only [hsq, hu_dist, hv_le, norm_nonneg (u - u₀), norm_nonneg (v - v₀),
        norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u₀, v₀)), hr₀0]
  -- Step 6: Define `K_far` on `modelPuncturedTorus4D` and closed obstacle `Z_all_other` disjoint from
  -- `Φ_B '' (K_strip × ClosedD2)`!
  let X_tor := BoundaryS1 × BoundaryS1 × ClosedD2
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let tMap : X_tor → Euc4 := fun p => torusThickMap p.1.1 p.2.1.1 p.2.2.1
  have htMap_cont : Continuous tMap := by
    unfold tMap torusThickMap
    refine euc2ProdToEuc4CLM.continuous.comp ?_
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).smul
        (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  let K_far_pre : Set X_tor :=
    {p : X_tor | (1 / 4 + η_split : ℝ) ^ 2 ≤
      ‖(p.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(p.2.1 : Euc 2) - torusBaseE0‖ ^ 2}
  have hKfar_pre_cpt : IsCompact K_far_pre :=
    (isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub continuous_const).norm.pow 2))).isCompact
  let K_far : Set Euc4 := tMap '' K_far_pre
  have hKfar_sub : K_far ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨⟨θ, φ, v⟩, hp, rfl⟩
    refine ⟨((θ, φ), v), ⟨?_, trivial⟩, rfl⟩
    change (1 / 4 + η_split : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hp
    change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
    nlinarith only [hp, hηsplit0]
  have hKfar_img_cl : IsClosed ((S1.t k).torusMap j '' K_far) :=
    ((hKfar_pre_cpt.image htMap_cont).image_of_continuousOn
      (((S1.t k).htor_cd j).continuousOn.mono (hKfar_sub.trans ((S1.t k).htor_dom j)))).isClosed
  let Z_forS1 : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (S1.T m.1).stage.toThickened.thickening
  let Z_otherTor : Set M := ⋃ i : {i : Fin (S1.C k).g // i ≠ j}, (S1.t k).torusMap i.1 '' modelPuncturedTorus4D
  let Z_M1 : Set M := ⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core
  let Z_closed : Set M :=
    Z_forS1 ∪ Z_otherTor ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv ∪ Z_M1 ∪ Z_ext ∪
      ((S1.t k).torusMap j '' K_far)
  have hZforS1_cl : IsClosed Z_forS1 :=
    ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed
  have hZotherTor_cl : IsClosed Z_otherTor :=
    isClosed_iUnion_of_finite fun i =>
      (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd i.1).continuousOn.mono ((S1.t k).htor_dom i.1))).isClosed
  have hZM1_cl : IsClosed Z_M1 := by
    dsimp only [Z_M1]; rw [Set.iUnion_union_distrib]
    exact (((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hZclosed_cl : IsClosed Z_closed :=
    (((((hZforS1_cl.union hZotherTor_cl).union Qv.Q.S.isClosed_obstacleW).union
      (v0AllCapBdy_isClosed Qv)).union hZM1_cl).union hZext_cl).union hKfar_img_cl
  -- Every point of `Φ_B '' (K_strip × ClosedD2)` avoids `Z_closed`!
  have hRet_disj_capBdy : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv) :=
    (hClear_car.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps outCaps).trans hCar)
  have hNeck_disj_capBdy : Disjoint ((S1.t k).torusMap j '' cdx24Neck516Domain) (v0AllCapBdy Qv) :=
    (cdx24P2_strictNeck_disj_extra S1 hNeckSplit k j hpar).mono_right
      ((cdx24P2_allCapBdy_sub_outCaps outCaps).trans hCar)
  have hBase_sub_S1 : S1.B.swarmRetainedBase S1.ρ k ⊆ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]; exact subset_union_left
  have hTor_sub_S1 : (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]
    exact (subset_iUnion (fun i => (S1.t k).torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right
  have hStrip_clear_Z : ∀ u ∈ K_strip, ∀ v : Euc 2, ‖v‖ ≤ 1 →
      Φ_B (euc2ProdToEuc4 (u, v)) ∉ Z_closed := fun u hu v hv hmem => by
    obtain ⟨hu1, hdisc⟩ := hKstrip_props u hu
    have hZ_common : ∀ y ∈ (S1.T k).stage.toThickened.thickening,
        y ∈ Z_forS1 ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_M1 → False := by
      intro y hy hbad
      rcases hbad with (hfor | hK) | hM1
      · rcases mem_iUnion.mp hfor with ⟨⟨m, hmk⟩, hm⟩
        exact Set.disjoint_left.mp (S1.stage1_pw hmk.symm) hy hm
      · exact Set.disjoint_left.mp (S1.T k).stage.toThickened.disjoint_K hy hK
      · rcases mem_iUnion.mp hM1 with ⟨m, hm⟩
        rw [S1.stage1_thickening_eq] at hy
        rcases hy with hbase | htor
        · exact Set.disjoint_left.mp (sep.hM1_clear_retBase m k) hbase hm
        · rcases mem_iUnion.mp htor with ⟨i, hi⟩
          exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m k i) hi (hm.imp_right Or.inr)
    by_cases huj : (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖
    · have hret : Φ_B (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
        ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩,
          ⟨v, mem_closedBall_zero_iff.mpr hv⟩), fun i => by
            by_cases hij : i = j
            · subst hij; exact huj
            · have hi := hdisc i; dsimp only [r_disc] at hi; simp only [hij, ↓reduceIte] at hi; exact hi.le, rfl⟩, rfl⟩
      rcases hmem with (((((hfor | hoth) | hK) | hBdy) | hM1) | hZ) | hFar
      · exact hZ_common _ (hBase_sub_S1 hret) (Or.inl (Or.inl hfor))
      · rcases mem_iUnion.mp hoth with ⟨⟨i, hij⟩, hi⟩
        have hseam : Φ_B (euc2ProdToEuc4 (u, v)) ∈ Φ_B '' (handleToEuc4 ''
            {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k).u i‖ = (S1.δ k).1 i}) := by
          rw [← (S1.t k).hbase_inter_torus i]; exact ⟨hret, hi⟩
        rcases hseam with ⟨z', ⟨p', hp', rfl⟩, hEq⟩
        have hz_ret' : euc2ProdToEuc4 (u, v) ∈ K_ret :=
          ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), fun i' => by
            by_cases hi' : i' = j
            · subst hi'; exact huj
            · have hi'' := hdisc i'; dsimp only [r_disc] at hi''; simp only [hi', ↓reduceIte] at hi''; exact hi''.le, rfl⟩
        have hp_ret' : handleToEuc4 p' ∈ K_ret := by
          refine ⟨p', fun l => ?_, rfl⟩
          by_cases hli : l = i
          · subst hli; exact hp'.ge
          · have hgap := (S1.C k).size_gap (S1.δ k) hli
            have htri := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u l) p'.1.1 ((S1.C k).u i)
            rw [norm_sub_rev ((S1.C k).u l) p'.1.1, hp'] at htri; linarith
        have hzeq := hChartOK.2.2.2.2.1 hp_ret' hz_ret' hEq
        have hfst : p'.1.1 = u := by
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).1) hzeq
        have hi_gt := hdisc i; dsimp only [r_disc] at hi_gt; simp only [hij, ↓reduceIte] at hi_gt
        rw [← hfst, hp'] at hi_gt; linarith
      · exact hZ_common _ (hBase_sub_S1 hret) (Or.inl (Or.inr hK))
      · exact Set.disjoint_left.mp hRet_disj_capBdy hret hBdy
      · exact hZ_common _ (hBase_sub_S1 hret) (Or.inr hM1)
      · exact Set.disjoint_left.mp hZext_base hret hZ
      · rcases hFar with ⟨w, ⟨⟨θ, φ, vw⟩, hfar, rfl⟩, hEq⟩
        have hw_mod : tMap (θ, φ, vw) ∈ modelPuncturedTorus4D := hKfar_sub ⟨(θ, φ, vw), hfar, rfl⟩
        have hseam : Φ_B (euc2ProdToEuc4 (u, v)) ∈ Φ_B '' (handleToEuc4 ''
            {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j}) := by
          rw [← (S1.t k).hbase_inter_torus j]; exact ⟨hret, ⟨_, hw_mod, hEq⟩⟩
        rcases hseam with ⟨_, ⟨p', hp', rfl⟩, hEq'⟩
        let s' : BoundaryS1 := ⟨((S1.δ k).1 j)⁻¹ • (p'.1.1 - (S1.C k).u j), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδj0.le),
            hp', inv_mul_cancel₀ hδj0.ne']⟩
        let q' : attachingRegion := ⟨(⟨s'.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s'.2).le⟩, p'.2), s'.2⟩
        have hsg := (S1.t k).hseam_glue j q'
        have hpa : (S1.C k).u j + (S1.δ k).1 j • s'.1 = p'.1.1 := by
          dsimp only [s']; rw [smul_smul, mul_inv_cancel₀ hδj0.ne', one_smul, add_sub_cancel]
        have hqq : (⟨(S1.C k).u j + (S1.δ k).1 j • q'.1.1.1, by rw [hpa]; exact p'.1.2⟩, q'.1.2) = p' :=
          Prod.ext (Subtype.ext hpa) rfl
        rw [hqq] at hsg
        let sp := (S1.t k).seamParam j s'
        have hsp_mem : torusThickMap sp.1.1.1 sp.1.2.1 p'.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((sp.1.1, sp.1.2), p'.2), ⟨sp.2.ge, trivial⟩, rfl⟩
        have hteq : (S1.t k).torusMap j (torusThickMap sp.1.1.1 sp.1.2.1 p'.2.1) =
            (S1.t k).torusMap j (tMap (θ, φ, vw)) := hsg.symm.trans (hEq'.trans hEq.symm)
        have hweq := (S1.t k).htor_inj j hsp_mem hw_mod hteq
        have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
          (mem_sphere_zero_iff_norm.mp sp.1.2.2) (mem_closedBall_zero_iff.mp p'.2.2)
        have h2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp vw.2)
        have hθeq : sp.1.1.1 = θ.1 := by rw [← h1.1, hweq, h2.1]
        have hφeq : sp.1.2.1 = φ.1 := by rw [← h1.2.1, hweq, h2.2.1]
        have hbdry : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
        rw [hθeq, hφeq] at hbdry
        change (1 / 4 + η_split : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hfar
        nlinarith only [hbdry, hfar, hηsplit0]
    · push Not at huj
      have hj_gt := hdisc j; dsimp only [r_disc] at hj_gt; simp only [↓reduceIte] at hj_gt
      have hlo128 : (1 - 1 / 128 : ℝ) * (S1.δ k).1 j < ‖u - (S1.C k).u j‖ := by nlinarith
      have hhi128 : ‖u - (S1.C k).u j‖ < (1 + 1 / 128 : ℝ) * (S1.δ k).1 j := by nlinarith
      obtain ⟨hq_lo, hq_hi, hiff, hcol_eq⟩ := hCollar u v hlo128 hhi128 (by linarith)
      set q := sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u
      have hq_gt : 1 / 4 < ‖q‖ := hiff.mp huj
      have hq_mem : torusChordMap (euc2ProdToEuc4 (q, v)) ∈ modelPuncturedTorus4D :=
        sub24Prot_04A_torusChordMap_mem_modelPunc hq_gt.le (by linarith) hv
      have htor_mem : Φ_B (euc2ProdToEuc4 (u, v)) ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D :=
        ⟨_, hq_mem, hcol_eq.symm⟩
      rcases hmem with (((((hfor | hoth) | hK) | hBdy) | hM1) | hZ) | hFar
      · exact hZ_common _ (hTor_sub_S1 htor_mem) (Or.inl (Or.inl hfor))
      · rcases mem_iUnion.mp hoth with ⟨⟨i, hij⟩, hi⟩
        exact Set.disjoint_left.mp ((S1.t k).htor_pw hij.symm) htor_mem hi
      · exact hZ_common _ (hTor_sub_S1 htor_mem) (Or.inl (Or.inr hK))
      · have hcd_q := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        have hq_neck : torusChordMap (euc2ProdToEuc4 (q, v)) ∈ cdx24Neck516Domain := by
          refine ⟨hq_mem, hcd_q.1, ?_⟩
          rw [hcd_q.2, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
        exact Set.disjoint_left.mp hNeck_disj_capBdy ⟨_, hq_neck, hcol_eq.symm⟩ hBdy
      · exact hZ_common _ (hTor_sub_S1 htor_mem) (Or.inr hM1)
      · exact Set.disjoint_left.mp hZext_tor htor_mem hZ
      · rcases hFar with ⟨w, ⟨⟨θ, φ, vw⟩, hfar, rfl⟩, hEq⟩
        have hw_mod : tMap (θ, φ, vw) ∈ modelPuncturedTorus4D := hKfar_sub ⟨(θ, φ, vw), hfar, rfl⟩
        have hweq := (S1.t k).htor_inj j hq_mem hw_mod (hcol_eq.symm.trans hEq.symm)
        have hcd := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp vw.2)
        have hsq := torusChordInv_fst_norm_sq (hweq ▸ hcd.1)
        rw [h1.1, h1.2.1, ← hweq, hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4] at hsq
        have hnq := sub24Prot_collarQInv_norm b_q hδj0 (by nlinarith) (by nlinarith)
        have hq_small : ‖q‖ < 1 / 4 + η_split / 2 := by
          rw [hnq]
          have hdiv : 1 - η_seam < ‖u - (S1.C k).u j‖ / (S1.δ k).1 j := (lt_div_iff₀ hδj0).mpr hj_gt
          dsimp only [η_seam] at hdiv; linarith
        change (1 / 4 + η_split : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hfar
        nlinarith only [hsq, hq_small, hfar, hηsplit0, norm_nonneg q]
  -- Step 7: Shrink `ε_ext` via compactness of `K_strip × ClosedD2` inside `V_B ∩ Φ_B ⁻¹' Z_closedᶜ`.
  let K_prod : Set Euc4 := euc2ProdToEuc4 '' (K_strip ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKprod_cpt : IsCompact K_prod :=
    (hKstrip_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hOpen_safe : IsOpen (V_B ∩ Φ_B ⁻¹' Z_closedᶜ) :=
    hVB_cd.continuousOn.isOpen_inter_preimage hVB_open hZclosed_cl.isOpen_compl
  have hKprod_sub : K_prod ⊆ V_B ∩ Φ_B ⁻¹' Z_closedᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    exact ⟨hKstrip_mem_VB u hu v (by linarith [lt_min (show (0 : ℝ) < r₀ / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 16)]),
      hStrip_clear_Z u hu v hv1⟩
  obtain ⟨r_Z, hrZ0, hrZ_sub⟩ := hKprod_cpt.exists_thickening_subset_open hOpen_safe hKprod_sub
  let ε_ext : ℝ := min (r_Z / 2) (min (r₀ / 4) (1 / 16))
  have hεext0 : 0 < ε_ext := lt_min (half_pos hrZ0) (lt_min (by positivity) (by norm_num))
  have hεext_lt : ε_ext < 1 / 8 :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hKstrip_safe : ∀ u ∈ K_strip, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_ext →
      euc2ProdToEuc4 (u, v) ∈ V_B ∧
      Φ_B (euc2ProdToEuc4 (u, v)) ∈ interior (S1.B.N k) ∧
      Φ_B (euc2ProdToEuc4 (u, v)) ∉ Z_closed ∧
      Φ_B (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ k ∧
      Φ_B (euc2ProdToEuc4 (u, v)) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := fun u hu v hv1 hv2 => by
    have hVBm : euc2ProdToEuc4 (u, v) ∈ V_B :=
      hKstrip_mem_VB u hu v (hv2.trans (by linarith [min_le_right (r_Z / 2) (min (r₀ / 4) (1 / 16))]))
    have hNm : Φ_B (euc2ProdToEuc4 (u, v)) ∈ interior (S1.B.N k) := hr₀_N _ hVBm
    have hvpos : 0 < ‖v‖ := by linarith
    let v₀ : Euc 2 := ‖v‖⁻¹ • v
    have hv₀1 : ‖v₀‖ = 1 := by
      dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
    have hvdist : ‖v - v₀‖ ≤ ε_ext := by
      dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hv1.le),
        sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
    have hZm : Φ_B (euc2ProdToEuc4 (u, v)) ∉ Z_closed := by
      have hmem : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_Z K_prod := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v₀),
          ⟨(u, v₀), ⟨hu, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀)‖ ^ 2 = ‖v - v₀‖ ^ 2 := by
          rw [show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀) = euc2ProdToEuc4 (0, v - v₀) by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
          rw [norm_euc4_sq_split_04A, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero, zero_pow two_ne_zero, zero_add]
        have hle : ε_ext ≤ r_Z / 2 := min_le_left _ _
        nlinarith only [hsq, hvdist, hle, hrZ0, norm_nonneg (v - v₀),
          norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀))]
      exact (hrZ_sub hmem).2
    have hNotRet : Φ_B (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ k := by
      rintro ⟨z', hz', hEq⟩
      have hzeq := hr₀_inj (Metric.self_subset_thickening hr₀0 K_ret hz') hVBm hEq
      rcases hz' with ⟨p', _, rfl⟩
      have hsnd : p'.2.1 = v := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).2) hzeq
      have hle1 : ‖p'.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p'.2.2
      rw [hsnd] at hle1; linarith
    have hNotTor : Φ_B (euc2ProdToEuc4 (u, v)) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
      rintro ⟨w, ⟨⟨⟨θ, φ⟩, vw⟩, ⟨hp, _⟩, rfl⟩, hEq⟩
      by_cases hfar : (1 / 4 + η_split : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      · exact hZm (Or.inr ⟨tMap (θ, φ, vw), ⟨(θ, φ, vw), hfar, rfl⟩, hEq⟩)
      · push Not at hfar
        have hlt1 : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 := by
          nlinarith only [hfar, hηsplit0, hηsplit_le]
        obtain ⟨hw_cd, hqsq, hvsnd⟩ := sub24Prot_04A_mem_torusChordOpenDom_of_lt hlt1
        set q := (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 vw.1))).1
        have hq_lo : 1 / 4 ≤ ‖q‖ := by
          change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hp
          nlinarith only [hp, hqsq, norm_nonneg q]
        have hq_hi : ‖q‖ < 1 / 4 + η_split := by nlinarith only [hfar, hqsq, hηsplit0, norm_nonneg q]
        have hw_rec : torusChordMap (euc2ProdToEuc4 (q, vw.1)) = torusThickMap θ.1 φ.1 vw.1 := by
          have h := torusChordMap_torusChordInv hw_cd
          have hpair : euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 vw.1)) = (q, vw.1) :=
            Prod.ext rfl hvsnd
          rwa [← euc2ProdToEuc4_euc4ToEuc2Prod (torusChordInv _), hpair] at h
        obtain ⟨b_q', hcol'⟩ := hHalfway.outer_collar_eq k j hpar
        have hv1' : ‖vw.1‖ ≤ 1 := mem_closedBall_zero_iff.mp vw.2
        have htor_eq : (S1.t k).torusMap j (torusThickMap θ.1 φ.1 vw.1) =
            Φ_B (euc2ProdToEuc4 ((S1.C k).u j + (S1.δ k).1 j • swarmNeckU b_q' q, vw.1)) := by
          rw [← hw_rec]
          exact hcol' q vw.1 (by linarith) (by linarith [hηsplit_le]) (by linarith)
        -- Show `(u_j + δ_j • swarmNeckU b_q' q, vw.1) ∈ V_B`!
        let u_s : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • swarmNeckU b_q' q
        have hns : ‖swarmNeckU b_q' q‖ = 3 - 8 * ‖q‖ := by
          unfold swarmNeckU
          rw [tgReflX2D_norm, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith [hηsplit_le])
            (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ ‖q‖))), mul_assoc,
            inv_mul_cancel₀ (by linarith : ‖q‖ ≠ 0), mul_one]
        have hns_pos : 0 < ‖swarmNeckU b_q' q‖ := by rw [hns]; linarith [hηsplit_le]
        have hus_j : ‖u_s - (S1.C k).u j‖ = (3 - 8 * ‖q‖) * (S1.δ k).1 j := by
          dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, hns, mul_comm]
        let u₀ : Euc 2 := (S1.C k).u j + ((S1.δ k).1 j * ‖swarmNeckU b_q' q‖⁻¹) • swarmNeckU b_q' q
        have hu0_j : ‖u₀ - (S1.C k).u j‖ = (S1.δ k).1 j := by
          dsimp only [u₀]; rw [add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (mul_nonneg hδj0.le (inv_nonneg.mpr hns_pos.le)),
            mul_assoc, inv_mul_cancel₀ hns_pos.ne', mul_one]
        have hu0_1 : ‖u₀‖ ≤ 1 := by
          calc ‖u₀‖ ≤ ‖(S1.C k).u j‖ + ‖u₀ - (S1.C k).u j‖ := by
                have h := norm_add_le ((S1.C k).u j) (u₀ - (S1.C k).u j); rwa [add_sub_cancel] at h
            _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by rw [hu0_j]
            _ ≤ 1 := ((S1.C k).size_in (S1.δ k) j).le
        have hu0_ret : ∀ i : Fin (S1.C k).g, (S1.δ k).1 i ≤ ‖u₀ - (S1.C k).u i‖ := fun i => by
          by_cases hij : i = j
          · subst hij; exact hu0_j.ge
          · have hgap := (S1.C k).size_gap (S1.δ k) hij
            have htri := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u i) u₀ ((S1.C k).u j)
            rw [norm_sub_rev ((S1.C k).u i) u₀, hu0_j] at htri; linarith
        have hus_dist : ‖u_s - u₀‖ < r₀ := by
          have hsub : u_s - u₀ = ((S1.δ k).1 j * (1 - ‖swarmNeckU b_q' q‖⁻¹)) • swarmNeckU b_q' q := by
            dsimp only [u_s, u₀]; module
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδj0]
          have hns_le1 : ‖swarmNeckU b_q' q‖ ≤ 1 := by rw [hns]; linarith
          have hinv_ge1 : 1 ≤ ‖swarmNeckU b_q' q‖⁻¹ := (one_le_inv₀ hns_pos).mpr hns_le1
          rw [abs_of_nonpos (by linarith), neg_sub]
          have heq' : (S1.δ k).1 j * (‖swarmNeckU b_q' q‖⁻¹ - 1) * ‖swarmNeckU b_q' q‖ =
              (S1.δ k).1 j * (1 - ‖swarmNeckU b_q' q‖) := by field_simp [hns_pos.ne']
          rw [heq', hns]; nlinarith [hηsplit_r0, hq_hi, hr₀0]
        have hus_VB : euc2ProdToEuc4 (u_s, vw.1) ∈ V_B := by
          refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, vw.1),
            ⟨(⟨u₀, mem_closedBall_zero_iff.mpr hu0_1⟩, vw), hu0_ret, rfl⟩, ?_⟩
          rw [dist_eq_norm]
          have hsq : ‖euc2ProdToEuc4 (u_s, vw.1) - euc2ProdToEuc4 (u₀, vw.1)‖ ^ 2 = ‖u_s - u₀‖ ^ 2 := by
            rw [show euc2ProdToEuc4 (u_s, vw.1) - euc2ProdToEuc4 (u₀, vw.1) = euc2ProdToEuc4 (u_s - u₀, 0) by
              ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
            rw [norm_euc4_sq_split_04A, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero, zero_pow two_ne_zero, add_zero]
          nlinarith only [hsq, hus_dist, norm_nonneg (u_s - u₀),
            norm_nonneg (euc2ProdToEuc4 (u_s, vw.1) - euc2ProdToEuc4 (u₀, vw.1))]
        have hzeq := hr₀_inj hus_VB hVBm (htor_eq.symm.trans hEq)
        have hsnd : vw.1 = v := by
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).2) hzeq
        rw [hsnd] at hv1'; linarith
    exact ⟨hVBm, hNm, hZm, hNotRet, hNotTor⟩
  -- Step 8: Assemble the universal multi-band factory!
  refine ⟨b_q, V_B, ε_ext, ρ_pole_max, hVB_open, hVB_cd, hVB_bij, hr₀_inj, hεext0, hεext_lt, hρpmax0, ?_⟩
  intro R_lo R_hi ρ_pole flipW hRlo1 hRlt hRhi hρ0 hρle
  let δ_loc : ℝ := (η_seam / 4) * (S1.δ k).1 j
  have hδloc0 : 0 < δ_loc := by dsimp only [δ_loc]; positivity
  obtain ⟨a_exit, δ_out, A_euc, hδout0, ha_exit_ball, hExitBall_sub, hIn, hOut, hRange⟩ :=
    sub24Prot_04A_euc_vertical_to_vertical_bridge Ψ y_arc hd0 hρ0 hδloc0 hRlo1 hRlt flipW
  have hExit_collar : ∀ u ∈ Metric.closedBall a_exit δ_out,
      (1 - 1 / 128 : ℝ) * (S1.δ k).1 j < ‖u - (S1.C k).u j‖ ∧
      ‖u - (S1.C k).u j‖ < (S1.δ k).1 j ∧
      1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u‖ ∧
      ‖sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u‖ < 1 / 4 + 1 / 1024 := fun u hu => by
    have hball : dist u a_seam < δ_loc := by
      have h := hExitBall_sub hu; rw [show Ψ.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]) = a_seam from hΨ_a] at h
      exact Metric.mem_ball.mp h
    rw [dist_eq_norm] at hball
    have htri1 := norm_sub_le_norm_sub_add_norm_sub u a_seam ((S1.C k).u j)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub a_seam u ((S1.C k).u j)
    rw [norm_sub_rev a_seam u] at htri2
    rw [ha_dist_j] at htri1 htri2
    have hlo128 : (1 - 1 / 128 : ℝ) * (S1.δ k).1 j < ‖u - (S1.C k).u j‖ := by
      dsimp only [δ_loc] at hball; nlinarith [hηseam_lt]
    have hhi_j : ‖u - (S1.C k).u j‖ < (S1.δ k).1 j := by
      dsimp only [δ_loc] at hball; nlinarith [hηseam0]
    obtain ⟨_, hq_hi, hiff, _⟩ := hCollar u 0 hlo128 (by nlinarith) (by simp)
    exact ⟨hlo128, hhi_j, hiff.mp hhi_j, hq_hi⟩
  have hAeuc_Kstrip : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_euc.F z)).1 ∈ K_strip ∧
      1 < ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ 1 + ε_ext := fun z hz => by
    obtain ⟨hu, hrlo, hrhi⟩ := hRange z hz
    refine ⟨?_, by linarith, by linarith⟩
    rcases hu with hpole | hbox
    · rw [show Ψ.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]) = z_pole.1 from hΨ_b] at hpole
      exact hPoleBall_sub (Metric.closedBall_subset_closedBall hρle hpole)
    · exact hbox
  have hAeuc_VB : A_euc.F '' cdx25B_annulus ⊆ V_B := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hu, hv1, hv2⟩ := hAeuc_Kstrip z hz
    have h := (hKstrip_safe _ hu _ hv1 hv2).1
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
  let A : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_euc hVB_open hVB_cd hVB_bij hr₀_inj hAeuc_VB
  have hAF_eq : ∀ z, A.F z = Φ_B (A_euc.F z) := fun _ => rfl
  refine ⟨a_exit, δ_out, A, hδout0, hExit_collar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q u_q
    have hin := hIn q
    have hu_mem : u_q ∈ Metric.closedBall a_exit δ_out := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [u_q]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδout0.le, tgReflY2D_norm]
      exact mul_le_of_le_one_right hδout0.le (mem_closedBall_zero_iff.mp q.1.2.2)
    obtain ⟨hlo128, hhi_j, _, _⟩ := hExit_collar u_q hu_mem
    have hRv_lt : ‖R_lo • q.1.1.1‖ < 9 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R_lo),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith
    have hcol := (hCollar u_q (R_lo • q.1.1.1) hlo128 (by nlinarith) hRv_lt).2.2.2
    exact ⟨(hAF_eq _).trans (congrArg Φ_B hin), (hAF_eq _).trans ((congrArg Φ_B hin).trans hcol)⟩
  · intro q
    rw [hAF_eq, hOut q, show Ψ.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]) = z_pole.1 from hΨ_b]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨A_euc.F z, ⟨hAeuc_VB ⟨z, hz, rfl⟩, (hRange z hz).2⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hu, hv1, hv2⟩ := hAeuc_Kstrip z hz
    have h := (hKstrip_safe _ hu _ hv1 hv2).2.1
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
  · exact (S1.B.N_small k).mono (fun y hy => by
      rcases hy with ⟨z, hz, rfl⟩
      obtain ⟨hu, hv1, hv2⟩ := hAeuc_Kstrip z hz
      have h := (hKstrip_safe _ hu _ hv1 hv2).2.1
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h
      exact interior_subset h)
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hbad
    obtain ⟨hu, hv1, hv2⟩ := hAeuc_Kstrip z hz
    obtain ⟨_, _, hZm, hNotRet, hNotTor⟩ := hKstrip_safe _ hu _ hv1 hv2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hZm hNotRet hNotTor
    rcases hbad with (((hS1 | hK) | hBdy) | hM1) | hZ
    · rcases mem_iUnion.mp hS1 with ⟨m, hm⟩
      by_cases hmk : m = k
      · subst hmk; rw [S1.stage1_thickening_eq] at hm
        rcases hm with hbase | htor
        · exact hNotRet hbase
        · rcases mem_iUnion.mp htor with ⟨i, hi⟩
          by_cases hij : i = j
          · subst hij; exact hNotTor hi
          · exact hZm (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩)))))))
      · exact hZm (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨m, hmk⟩, hm⟩)))))))
    · exact hZm (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK)))))
    · exact hZm (Or.inl (Or.inl (Or.inl (Or.inr hBdy))))
    · exact hZm (Or.inl (Or.inl (Or.inr hM1)))
    · exact hZm (Or.inl (Or.inr hZ))

omit [SecondCountableTopology M] in
/-- **Automatic 4D Multi-Tube Pairwise Disjointness (`sub24Prot_04A_disjoint_of_radial_bands`)**:
Any two exterior tubes mapped through the same injective domain `V_B` with disjoint normal radial
bands `R_hi₁ < R_lo₂` are automatically pairwise disjoint in `M`, even if their 2D base arcs cross. -/
lemma sub24Prot_04A_disjoint_of_radial_bands
    {Φ_B : Euc4 → M} {V_B : Set Euc4} (hInj : Set.InjOn Φ_B V_B)
    {A₁ A₂ : Cdx25B2RegularAnnulus M} {R_lo₁ R_hi₁ R_lo₂ R_hi₂ : ℝ} (hSep : R_hi₁ < R_lo₂)
    (h1 : A₁.F '' cdx25B_annulus ⊆
      Φ_B '' (V_B ∩ {w : Euc4 | R_lo₁ ≤ ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ R_hi₁}))
    (h2 : A₂.F '' cdx25B_annulus ⊆
      Φ_B '' (V_B ∩ {w : Euc4 | R_lo₂ ≤ ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ R_hi₂})) :
    Disjoint (A₁.F '' cdx25B_annulus) (A₂.F '' cdx25B_annulus) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rcases h1 hy1 with ⟨w₁, ⟨hw1V, _, hw1hi⟩, hEq1⟩
  rcases h2 hy2 with ⟨w₂, ⟨hw2V, hw2lo, _⟩, hEq2⟩
  have hweq := hInj hw1V hw2V (hEq1.trans hEq2.symm)
  rw [hweq] at hw1hi; linarith

end LiftedBaseFactory

#print axioms sub24Prot_04A_reverse_annulus
#print axioms sub24Prot_04A_outer_collar_inv_eq
#print axioms sub24Prot_04A_euc_vertical_to_vertical_bridge
#print axioms sub24Prot_04A_exterior_seam_to_pole_factory
#print axioms sub24Prot_04A_disjoint_of_radial_bands

end Poincare4DModern.Core

