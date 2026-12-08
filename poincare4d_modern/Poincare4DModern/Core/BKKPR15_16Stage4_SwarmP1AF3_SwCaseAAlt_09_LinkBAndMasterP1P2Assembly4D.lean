/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_08_Stage1ClearOffsetWallBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_05_AutoPullback2DCoreToV3B4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08C_TubeGropeAndBranchClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_03_FramedTwoBankDonorClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02H_CappedDonorsAndKeptFramedExterior4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceiverSplice4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03H_ClosedPositiveBranchEnvelope4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_02_ControlledSupplyTopDown4D

/-!
# `SwCaseAAlt_09`: Link-B Zero-Finiteness Donor Splice, `SwBBPush_05`→`Sub24_08C` Smooth-`ρ` Rim Adapter & Master Positive-Branch `hP1A_v3` Assembly
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_09_LinkBAndMasterP1P2Assembly4D`)

Compact (`≤22 KB`), zero-overlap closing assembly strictly on already-compiled `.olean`s:
1. **`swCaseAAlt09_annulus_precomp_normalScale`** + **`swCaseAAlt09_iter_pure2DCore_reframe_smoothRho`**:
   - Recovers `ContDiff ℝ ∞ ρ_ext` from `SwBBPush_05.swBBPush05_reframe_of_pure2DCore_injChart` across
     `Fin m` disjoint patches (which `SwBBPush_05.swBBPush05_iter_pure2DCore_reframe_fin` omitted),
     while also supporting an arbitrary closed obstacle `wall` across every blending collar.
   - Precomposes ANY `A : Cdx25B2RegularAnnulus M` matching an un-reframed cap `C` at `s = 1` with an
     explicit globally-bijective `C^∞` triangular normal-scaling collar `J(w, v) = (w, σ(w) • v)` so
     `A'` matches `SwBBPush_05`'s reframed `C'` point-for-point at `s = 1`, preserves the `s = 3/2`
     outer rim verbatim, and keeps `A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus` (zero new footprint!).
2. **`swCaseAAlt09_zeroFin_cappedReceiverSplice_of_02H`**:
   - Lifts `[Finite (S2BPuncIdx Sel)]` from `CdxAstra25_CappedReceiverSplice4D.cdxAstra25_capped_receiver_splice`
     by feeding `CdxSolUltra_02H.cdxSolUltra_fullTopEnvelope_closed` directly into
     `cdxAstra25_capped_receiver_splice_of_closed` + `cdxAstra25_spliced_body_collision_clearance` for EVERY
     `i : Bool × S2BPuncIdx Sel`.
3. **`swCaseAAlt09_realWallBoxes_clear_LinkB_and_emptyCores`**:
   - Proves `Z_LinkB := (⋃ i, D_thin i) ∪ (⋃ i, (A_ext i).F '' cdx25B_annulus) ∪ Z_emptyCores` is closed
     and disjoint from `v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1`, feeding straight into
     `SwCaseAAlt_08` for uniform (independent of `θ₀`) 4D offset real-wall boxes simultaneously clearing
     ALL `P₁`/`P₂` obstacles, ALL Stage-1 + `.localFill`, ALL Link-B thinned donors & exterior tubes,
     AND ALL zero-puncture original cores (`CdxSolUltra_03H.hCoreAvoid`).
4. **`swCaseAAlt09_halfBranch_of_sub24_08C`** & **`swCaseAAlt09_hP1A_v3_of_positiveHalfBranches`**:
   - Upgrades any positive-puncture (`Sel.P x ≠ ∅`) `Sub24_08C` tube-absorbed height-1 grope (automatically
     accepting `swCaseAAlt09_annulus_precomp_normalScale` tubes matching `SwBBPush_05` reframed caps!) to a
     literal `CdxSolUltraHalfBranch (sep := sep) x` with automatic `swarmGuidePieceRadius` diameter via
     `extra05E_sub25_fullBranch_small`, closing untouched frozen `Poincare4DModern.Core.hP1A_v3` via both
     `CdxSolUltra_03H` and `SwV3BSub32_02`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Triangular Normal-Scaling Annulus Collar & Smooth-`ρ` `SwBBPush_05` Iteration -/

section SmoothRhoAndAnnulusCollar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swCaseAAlt09_fst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swCaseAAlt09_snd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

/-- **Triangular `C^∞` Normal-Scaling Collar on Any `Cdx25B2RegularAnnulus M`**:
Precomposes `A` with the globally-bijective `C^∞` map `J(w, v) = (w, σ(w) • v)` where `σ(w) = ρ(u_p + δ • w)`
near `‖w‖ = 1` and `σ(w) = 1` on `‖w‖ ≥ 5/4`, matching `SwBBPush_05`'s reframed `C'` point-for-point at `s = 1`,
preserving the `s = 3/2` outer rim verbatim, and keeping `A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus`! -/
theorem swCaseAAlt09_annulus_precomp_normalScale
    (A : Cdx25B2RegularAnnulus M)
    {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_bd : ∀ u : Euc 2, 0 < ρ u ∧ ρ u ≤ 1)
    (u_p : Euc 2) (δ : ℝ) :
    ∃ A' : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion,
        A'.F (handleToEuc4 q.1) = A.F (euc2ProdToEuc4 (q.1.1.1, ρ (u_p + δ • q.1.1.1) • q.1.2.1))) ∧
      (∀ q : attachingRegion,
        A'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus ∧
      A'.F '' cdx25B_openAnnulus ⊆ A.F '' cdx25B_openAnnulus ∧
      A'.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
        A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} := by
  let χ : Euc 2 → ℝ := swBBPush03RadCut (17 / 16) (5 / 4)
  let σ : Euc 2 → ℝ := fun w => (1 - χ w) + χ w * ρ (u_p + δ • w)
  have hχ_cd : ContDiff ℝ ∞ χ := swBBPush03RadCut_contDiff (17 / 16) (5 / 4)
  have hσ_cd : ContDiff ℝ ∞ σ :=
    (contDiff_const.sub hχ_cd).add
      (hχ_cd.mul (hρ_cd.comp (contDiff_const.add (contDiff_id.const_smul δ))))
  have hσ_bd : ∀ w : Euc 2, 0 < σ w ∧ σ w ≤ 1 := fun w => by
    have hχb := swBBPush03RadCut_bounds (17 / 16) (5 / 4) w
    have hρb := hρ_bd (u_p + δ • w)
    refine ⟨?_, ?_⟩
    · by_cases h0 : χ w = 0
      · dsimp only [σ]; rw [h0]; norm_num
      · have hpos : 0 < χ w := lt_of_le_of_ne hχb.1 (Ne.symm h0)
        dsimp only [σ]; nlinarith [hχb.2, hρb.1]
    · dsimp only [σ]; nlinarith [hχb.1, hρb.2]
  let J : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, σ (euc4FstCLM z) • euc4SndCLM z)
  let Jinv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, (σ (euc4FstCLM z))⁻¹ • euc4SndCLM z)
  have hJ_cd : ContDiff ℝ ∞ J :=
    euc2ProdToEuc4CLM.contDiff.comp
      (euc4FstCLM.contDiff.prodMk ((hσ_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hJinv_cd : ContDiff ℝ ∞ Jinv :=
    euc2ProdToEuc4CLM.contDiff.comp
      (euc4FstCLM.contDiff.prodMk
        (((hσ_cd.comp euc4FstCLM.contDiff).inv (fun z => (hσ_bd (euc4FstCLM z)).1.ne')).smul
          euc4SndCLM.contDiff))
  have hJinv_J : ∀ z : Euc4, Jinv (J z) = z := fun z => by
    dsimp only [Jinv, J]
    rw [swCaseAAlt09_fst, swCaseAAlt09_snd, smul_smul,
      inv_mul_cancel₀ (hσ_bd (euc4FstCLM z)).1.ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hJ_Jinv : ∀ z : Euc4, J (Jinv z) = z := fun z => by
    dsimp only [J, Jinv]
    rw [swCaseAAlt09_fst, swCaseAAlt09_snd, smul_smul,
      mul_inv_cancel₀ (hσ_bd (euc4FstCLM z)).1.ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hJ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ J z) := fun z => by
    have hL : (fderiv ℝ Jinv (J z)).comp (fderiv ℝ J z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hJinv_cd.differentiable (by simp) (J z)) (hJ_cd.differentiable (by simp) z),
        show Jinv ∘ J = id from funext hJinv_J, fderiv_id]
    have hR : (fderiv ℝ J z).comp (fderiv ℝ Jinv (J z)) = ContinuousLinearMap.id ℝ Euc4 := by
      have hd1 : DifferentiableAt ℝ J (Jinv (J z)) := by
        rw [hJinv_J z]; exact hJ_cd.differentiable (by simp) z
      have hcomp := fderiv_comp (J z) hd1 (hJinv_cd.differentiable (by simp) (J z))
      rw [hJinv_J z, show J ∘ Jinv = id from funext hJ_Jinv, fderiv_id] at hcomp
      exact hcomp.symm
    refine ⟨fun v₁ v₂ hv => ?_, fun w => ⟨fderiv ℝ Jinv (J z) w, ?_⟩⟩
    · have h1 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₁) hL
      have h2 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₂) hL
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hv, h2]
    · have h1 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f w) hR
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
  have hJ_ann : ∀ z ∈ cdx25B_annulus, J z ∈ cdx25B_annulus := fun z hz => by
    have hσb := hσ_bd (euc4FstCLM z)
    refine ⟨?_, ?_, ?_⟩
    · change 1 ≤ ‖euc4FstCLM (J z)‖; dsimp only [J]; rw [swCaseAAlt09_fst]; exact hz.1
    · change ‖euc4FstCLM (J z)‖ ≤ 3 / 2; dsimp only [J]; rw [swCaseAAlt09_fst]; exact hz.2.1
    · change ‖euc4SndCLM (J z)‖ ≤ 1; dsimp only [J]
      rw [swCaseAAlt09_snd, norm_smul, Real.norm_of_nonneg hσb.1.le]
      nlinarith [hz.2.2, norm_nonneg (euc4SndCLM z)]
  have hJ_openAnn : ∀ z ∈ cdx25B_openAnnulus, J z ∈ cdx25B_openAnnulus := fun z hz => by
    have hσb := hσ_bd (euc4FstCLM z)
    refine ⟨?_, ?_, ?_⟩
    · change 1 ≤ ‖euc4FstCLM (J z)‖; dsimp only [J]; rw [swCaseAAlt09_fst]; exact hz.1
    · change ‖euc4FstCLM (J z)‖ < 3 / 2; dsimp only [J]; rw [swCaseAAlt09_fst]; exact hz.2.1
    · change ‖euc4SndCLM (J z)‖ ≤ 1; dsimp only [J]
      rw [swCaseAAlt09_snd, norm_smul, Real.norm_of_nonneg hσb.1.le]
      nlinarith [hz.2.2, norm_nonneg (euc4SndCLM z)]
  have hJ_gt1 : ∀ z ∈ {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖},
      J z ∈ {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} := fun z hz => by
    refine ⟨hJ_ann z hz.1, ?_⟩
    change 1 < ‖euc4FstCLM (J z)‖; dsimp only [J]; rw [swCaseAAlt09_fst]; exact hz.2
  obtain ⟨hW_open, hW_cd, hW_bij⟩ :=
    cdx25B2_precomp_regular isOpen_univ A.hU A.hcd A.hbij hJ_cd.contDiffOn (fun z _ => hJ_bij z)
  let A' : Cdx25B2RegularAnnulus M :=
    { U := Set.univ ∩ J ⁻¹' A.U
      F := A.F ∘ J
      hU := hW_open
      hSub := fun z hz => ⟨trivial, A.hSub (hJ_ann z hz)⟩
      hcd := hW_cd
      hbij := hW_bij
      hinj := fun z₁ hz₁ z₂ hz₂ hEq => by
        have hJeq := A.hinj (hJ_ann z₁ hz₁) (hJ_ann z₂ hz₂) hEq
        rw [← hJinv_J z₁, hJeq, hJinv_J z₂] }
  refine ⟨A', ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hχ1 : χ q.1.1.1 = 1 :=
      swBBPush03RadCut_one_of_le (by norm_num) (by norm_num) (by rw [hq1]; norm_num)
    change A.F (J (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))) = _
    dsimp only [J, σ]
    rw [swCaseAAlt09_fst, swCaseAAlt09_snd, hχ1, sub_self, zero_add, one_mul]
  · intro q
    have hq32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hχ0 : χ ((3 / 2 : ℝ) • q.1.1.1) = 0 :=
      swBBPush03RadCut_zero_of_ge (by norm_num) (by norm_num) (by rw [hq32]; norm_num)
    change A.F (J (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    dsimp only [J, σ]
    rw [swCaseAAlt09_fst, swCaseAAlt09_snd, hχ0, sub_zero, zero_mul, add_zero, one_smul]
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨J z, hJ_ann z hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨J z, hJ_openAnn z hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨J z, hJ_gt1 z hz, rfl⟩

/-- **Smooth-`ρ` Multi-Patch Pure-2D-Core Reframing (`swCaseAAlt09_iter_pure2DCore_reframe_smoothRho`)**:
Iterates `SwBBPush_05.swBBPush05_reframe_of_pure2DCore_injChart` across `Fin m` disjoint interior balls
while exposing **`ContDiff ℝ ∞ ρ_ext`** (for `swCaseAAlt09_annulus_precomp_normalScale`) AND preserving
blending-collar clearance against ANY closed obstacle `wall`! -/
theorem swCaseAAlt09_iter_pure2DCore_reframe_smoothRho
    {K : Set M} (hK_cl : IsClosed K) {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {R_bdy : ℝ} (hRb1 : R_bdy < 1) {wall : Set M} (hwall_cl : IsClosed wall)
    (m : ℕ) (c : Fin m → Euc 2) (D R_mid R_out : Fin m → ℝ)
    (hD0 : ∀ i, 0 < D i) (hDR : ∀ i, D i < R_mid i) (hRo : ∀ i, R_mid i < R_out i)
    (hR_in : ∀ i, ‖c i‖ + R_out i < R_bdy)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_out i₁ + R_out i₂ < ‖c i₁ - c i₂‖)
    (U_wall : Fin m → Set Euc4) (F_wall : Fin m → Euc4 → M)
    (hUw_open : ∀ i, IsOpen (U_wall i))
    (hFw_cd : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_wall i) (U_wall i))
    (hFw_bij : ∀ i, ∀ z ∈ U_wall i, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_wall i z) ∘ F_wall i) z))
    (hFw_inj : ∀ i, Set.InjOn (F_wall i) (U_wall i))
    (hcore_in : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i → euc2ProdToEuc4 (u, 0) ∈ U_wall i)
    (hcore_eq : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      F_wall i (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)))
    (hwall_collar : ∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) →
      C.disc.core u ∉ wall) :
    ∃ (C' : SmoothCap4D b) (sgn_n : Fin m → ℝ) (scale : Fin m → Euc 2 → ℝ) (ρ_ext : Euc 2 → ℝ),
      (∀ i, sgn_n i = 1 ∨ sgn_n i = -1) ∧
      (∀ i u, 0 < scale i u ∧ scale i u ≤ 1) ∧
      ContDiff ℝ ∞ ρ_ext ∧
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) =
          F_wall i (euc2ProdToEuc4 (u.1,
            WithLp.toLp 2 ![sgn_n i * (scale i u.1 * v.1 0), scale i u.1 * v.1 1]))) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) ∉ wall) ∧
      (∀ (u : ClosedD2), (∀ i : Fin m, R_mid i ≤ ‖u.1 - c i‖) → ∀ v : ClosedD2,
        ∃ v' : ClosedD2, C'.disc.framing (u, v) = C.disc.framing (u, v')) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_out i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) := by
  induction m with
  | zero =>
    refine ⟨C, Fin.elim0, Fin.elim0, fun _ => 1, fun i => i.elim0, fun i => i.elim0,
      contDiff_const, fun _ => ⟨zero_lt_one, le_refl 1⟩, fun _ _ => rfl, fun _ => rfl,
      fun i => i.elim0, fun i => i.elim0, fun u _ v => ⟨v, rfl⟩, fun z _ => ?_⟩
    rw [one_smul]; exact congrArg C.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  | succ m ih =>
    let cs : Fin m → Fin (m + 1) := Fin.castSucc
    have hcs_inj : Function.Injective cs := Fin.castSucc_injective m
    obtain ⟨C_prev, sgn_prev, scale_prev, ρ_prev, hsgn_p, hsc_p, hρp_cd, hρp_bd, hρp_bdy,
      hcore_p, halign_p, hcol_p, hout_p, hext_p⟩ :=
      ih (c ∘ cs) (D ∘ cs) (R_mid ∘ cs) (R_out ∘ cs)
        (fun j => hD0 (cs j)) (fun j => hDR (cs j)) (fun j => hRo (cs j)) (fun j => hR_in (cs j))
        (fun j₁ j₂ hne => hc_disj (fun h => hne (hcs_inj h)))
        (U_wall ∘ cs) (F_wall ∘ cs)
        (fun j => hUw_open (cs j)) (fun j => hFw_cd (cs j)) (fun j => hFw_bij (cs j))
        (fun j => hFw_inj (cs j)) (fun j => hcore_in (cs j)) (fun j => hcore_eq (cs j))
        (fun j => hwall_collar (cs j))
    let last : Fin (m + 1) := Fin.last m
    have hj_out_last : ∀ (j : Fin m) (u : Euc 2), ‖u - c (cs j)‖ ≤ R_mid (cs j) →
        R_out last ≤ ‖u - c last‖ := by
      intro j u hu
      have hdisj := hc_disj (Fin.castSucc_ne_last j)
      have htri := norm_add_le (c (cs j) - u) (u - c last)
      rw [sub_add_sub_cancel, norm_sub_rev (c (cs j)) u] at htri
      linarith [hRo (cs j)]
    have hcore_last_eq : ∀ u : Euc 2, ‖u - c last‖ < R_out last →
        F_wall last (euc2ProdToEuc4 (u, 0)) = C_prev.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
      intro u hu
      have hu_lt1 : ‖u‖ < 1 := by
        have h1 := norm_add_le (u - c last) (c last); rw [sub_add_cancel] at h1
        linarith [hR_in last]
      let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩
      have h1 : C_prev.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
        change C_prev.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) =
          C.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩))
        rw [C_prev.disc.extMap_eq, C.disc.extMap_eq]; exact hcore_p uD
      rw [h1]; exact hcore_eq last u hu
    obtain ⟨C', sgn_last, ε_last, ρ_last, hsgn_l, hεl0, hεl1, hρl_cd, hρl_bd, hρl_bdy,
      hcore_l, halign_l, hcol_l, hout_l, hext_l⟩ :=
      swBBPush05_reframe_of_pure2DCore_injChart hK_cl C_prev
        (hD0 last) (hDR last) (hRo last) (hR_in last) hRb1
        (hUw_open last) (hFw_cd last) (hFw_bij last) (hFw_inj last)
        (hcore_in last) hcore_last_eq hwall_cl
        (fun u hu => by rw [hcore_p u]; exact hwall_collar last u hu)
    have hρl_pos : ∀ u : Euc 2, 0 < ρ_last u := fun u => lt_of_lt_of_le hεl0 (hρl_bd u).1
    let sgn' : Fin (m + 1) → ℝ := Fin.lastCases sgn_last sgn_prev
    let scale' : Fin (m + 1) → Euc 2 → ℝ :=
      Fin.lastCases (fun _ => ε_last) (fun j u => scale_prev j u * ρ_last u)
    let ρ' : Euc 2 → ℝ := fun u => ρ_prev u * ρ_last u
    refine ⟨C', sgn', scale', ρ',
      Fin.lastCases hsgn_l hsgn_p,
      Fin.lastCases (fun _ => ⟨hεl0, hεl1⟩)
        (fun j u => ⟨mul_pos (hsc_p j u).1 (hρl_pos u), by nlinarith [(hsc_p j u).1, (hsc_p j u).2, (hρl_bd u).2]⟩),
      hρp_cd.mul hρl_cd,
      fun u => ⟨mul_pos (hρp_bd u).1 (hρl_pos u), by nlinarith [(hρp_bd u).1, (hρp_bd u).2, (hρl_bd u).2]⟩,
      fun u hu => by dsimp only [ρ']; rw [hρp_bdy u hu, hρl_bdy u hu, mul_one],
      fun u => (hcore_l u).trans (hcore_p u), ?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases (fun u hu v => halign_l u hu v) (fun j u hu v => ?_)
      have hge_last : R_out last ≤ ‖u.1 - c last‖ :=
        hj_out_last j u.1 (le_trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) (hDR (cs j)).le)
      let v_sc : ClosedD2 := ⟨ρ_last u.1 • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρl_pos u.1).le]
        nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, (hρl_bd u.1).2]⟩
      rw [← C'.disc.extMap_eq (u, v), hext_l (handleToEuc4 (u, v)) (by rw [swCaseAAlt09_fst]; exact hge_last),
        swCaseAAlt09_fst, swCaseAAlt09_snd]
      change C_prev.disc.extMap (handleToEuc4 (u, v_sc)) = _
      rw [C_prev.disc.extMap_eq, halign_p j u hu v_sc]
      congr 1; congr 1; congr 1
      ext k; fin_cases k
      · simp only [Matrix.cons_val_zero, v_sc, PiLp.smul_apply, smul_eq_mul, sgn', scale',
          Fin.lastCases_castSucc]; ring
      · simp only [Matrix.cons_val_one, v_sc, PiLp.smul_apply, smul_eq_mul, scale',
          Fin.lastCases_castSucc]; ring
    · refine Fin.lastCases (fun u hu v => hcol_l u hu v) (fun j u hu v => ?_)
      have hge_last : R_out last ≤ ‖u.1 - c last‖ :=
        hj_out_last j u.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1)
      let v_sc : ClosedD2 := ⟨ρ_last u.1 • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρl_pos u.1).le]
        nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, (hρl_bd u.1).2]⟩
      rw [← C'.disc.extMap_eq (u, v), hext_l (handleToEuc4 (u, v)) (by rw [swCaseAAlt09_fst]; exact hge_last),
        swCaseAAlt09_fst, swCaseAAlt09_snd]
      change C_prev.disc.extMap (handleToEuc4 (u, v_sc)) ∉ wall
      rw [C_prev.disc.extMap_eq]; exact hcol_p j u hu v_sc
    · intro u hu v
      obtain ⟨v₁, hv₁⟩ := hout_l u (hu last) v
      obtain ⟨v₂, hv₂⟩ := hout_p u (fun j => hu (cs j)) v₁
      exact ⟨v₂, hv₁.trans hv₂⟩
    · intro z hz
      rw [hext_l z (hz last),
        hext_p _ (fun j => by rw [swCaseAAlt09_fst]; exact hz (cs j)),
        swCaseAAlt09_fst, swCaseAAlt09_snd, smul_smul]

end SmoothRhoAndAnnulusCollar

/-! ## Section 2: Zero-Finiteness Spliced Donor Bank (`CdxSolUltra_02H` + `CdxAstra25`) & Link-B / Empty-Core-Clear `SwCaseAAlt_08` Wall Boxes -/

section ZeroFinSpliceAndLinkBWallBoxes

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- **Zero-Finiteness Capped Receiver Splice (`swCaseAAlt09_zeroFin_cappedReceiverSplice_of_02H`)**:
Lifts the `[Finite (S2BPuncIdx Sel)]` restriction from `CdxAstra25_CappedReceiverSplice4D.cdxAstra25_capped_receiver_splice`
using `CdxSolUltra_02H.cdxSolUltra_fullTopEnvelope_closed`, producing a regular spliced donor body `L`
(`CdxAstra25CappedSpliceAt R T i`) AND positive top-cap collision clearance (`δ > 0`) for EVERY
`i : Bool × S2BPuncIdx Sel`! -/
theorem swCaseAAlt09_zeroFin_cappedReceiverSplice_of_02H
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (T : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (hMarks : ∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D)
      (cdxAstra25_crossingValues Sel))
    (hCaps : ∀ b, CdxAstra25DonorCaps (R b) (T b))
    (hForeign : CdxAstra25ForeignDonorClear R T)
    (hTopLF : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      Set.range (T i.1 i.2 false).disc.framing ∪ Set.range (T i.1 i.2 true).disc.framing))
    (i : Bool × S2BPuncIdx Sel) :
    CdxAstra25CappedSpliceAt R T i := by
  have hTopEq :
      (⋃ (j : Bool × S2BPuncIdx Sel) (s : Bool), Set.range (T j.1 j.2 s).disc.framing) =
        cdxSolUltra_fullTopEnvelope R T := by
    ext y
    simp only [cdxSolUltra_fullTopEnvelope, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨j, s, hs⟩; cases s
      · exact ⟨j, Or.inl hs⟩
      · exact ⟨j, Or.inr hs⟩
    · rintro ⟨j, h | h⟩
      · exact ⟨j, false, h⟩
      · exact ⟨j, true, h⟩
  have hTopCl : IsClosed (⋃ (j : Bool × S2BPuncIdx Sel) (s : Bool), Set.range (T j.1 j.2 s).disc.framing) := by
    rw [hTopEq]; exact cdxSolUltra_fullTopEnvelope_closed R T hTopLF
  exact cdxAstra25_capped_receiver_splice_of_closed R T hCaps hForeign i
    (cdxAstra25_capped_receiving_collar R T hCaps hForeign hMarks i) hTopCl

/-- Closed union of ALL zero-puncture original cores (`CdxSolUltra_03H.hCoreAvoid` target). -/
def swCaseAAlt09EmptyCores (Sel : Extra05EPunctureSelection G) : Set M :=
  ⋃ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x = ∅},
    Set.range (G.C x.1).disc.core

lemma swCaseAAlt09_isClosed_emptyCores : IsClosed (swCaseAAlt09EmptyCores Sel) := by
  let _ : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hLF : LocallyFinite (fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x = ∅} =>
      Set.range (G.C x.1).disc.core) :=
    (G.lf.comp_injective Subtype.val_injective).subset fun x => (G.C x.1).disc.range_core_subset
  exact hLF.isClosed_iUnion fun x => (isCompact_range (G.C x.1).disc.core.continuous).isClosed

lemma swCaseAAlt09_emptyCores_disj_v6DiffStage1 :
    Disjoint (swCaseAAlt09EmptyCores Sel) (v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1) := by
  rw [Set.disjoint_left]
  rintro y hy ⟨hv6, hns1⟩
  rcases Set.mem_iUnion.mp hy with ⟨x, u, rfl⟩
  by_cases hu : (u : Euc 2) ∈ OpenD2
  · have hmem : (G.C x.1).disc.core u ∈ s2bZopen Qv S1 :=
      Or.inl (Or.inr (Or.inl (Or.inr (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy hv6))))
    exact G.open_disj x.1 u hu hmem
  · have h1 : ‖(u : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
    let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hb : (G.C x.1).disc.core u ∈ Set.range (s2bParBdry x.1).map :=
      ⟨q, ((G.C x.1).disc.agrees_boundary q).symm⟩
    have hs1 : (G.C x.1).disc.core u ∈ (S1.T x.1.1).stage.toThickened.thickening := by
      rcases x.1 with ⟨k, ⟨j | j, h⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j hb
      · exact (S1.T k).stage.toThickened.basisB_subset j hb
    exact hns1 (Or.inl (Set.mem_iUnion.mpr ⟨x.1.1, hs1⟩))

/-- **Universal Offset Real-Wall Boxes Clearing ALL Stage-1, `P₁`, Link-B Donors/Tubes & Empty-Branch Cores**:
Combines `SwCaseAAlt_08` with any `SwPosGenus_03` / `CdxSolUltra_02H` donor bank `(R, A_ext)` and
`swCaseAAlt09EmptyCores Sel`, giving uniform `(α_cut, e_cut, W_flank)` independent of `θ₀` whose full
4D two-flank offset real-wall boxes clear EVERY obstacle of `SwV3BSub32P1Good` + `CdxSolUltra_03H.hCoreAvoid`! -/
theorem swCaseAAlt09_realWallBoxes_clear_LinkB_and_emptyCores
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hExtra : SwM1DonorSepExtra sep)
    (hRet_clear_bdy : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) (v0AllCapBdy Qv))
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (hR_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (A_ext : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hA_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_ext i).F '' cdx25B_annulus))
    (hA_v6 : ∀ i, Disjoint ((A_ext i).F '' cdx25B_annulus) (v6StepDKbB Qv))
    (l_y : Qv.Q.S.κ) :
    let Z_LinkB : Set M :=
      (⋃ i : Bool × S2BPuncIdx Sel,
        (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) ∪
      (⋃ i : Bool × S2BPuncIdx Sel, (A_ext i).F '' cdx25B_annulus) ∪
      swCaseAAlt09EmptyCores Sel
    ∃ (α_cut e_cut W_flank : ℝ),
      0 < α_cut ∧ α_cut ≤ 1 / 200 ∧
      0 < e_cut ∧ e_cut ≤ 1 / 8 ∧
      1 < W_flank ∧ W_flank ≤ 3 / 2 ∧
      ∀ {α' θ₀ e : ℝ},
        0 < α' → α' ≤ α_cut → |e| ≤ min (4 * α') e_cut →
        ∃ δ_r : ℝ, 0 < δ_r ∧ δ_r < 1 / 4 ∧
          ∀ r_u ∈ Set.Icc (1 - δ_r) (1 + δ_r), ∀ w ∈ Set.Icc (-W_flank) W_flank, ∀ n : ClosedD2,
            let θ := Real.arcsin (-(8 * α'));
            let pt := swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]);
            pt ∉ swCaseAAlt06P1WallObstacles sep ∪ (swCaseAAlt08Stage1AndLocalFillObs S1 ∪ Z_LinkB) ∧
            (pt ∈ v6StepDKbB Qv ↔ r_u = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1) := by
  intro Z_LinkB
  have hD_sub : ∀ i : Bool × S2BPuncIdx Sel,
      (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆
        ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D := by
    rintro i _ ⟨z, hz, rfl⟩
    exact ⟨torusNormalScale (1 / 2) z,
      modelPuncturedTorus4D_subset_swarmFullThickTorus4D
        (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  have hD_cl : IsClosed (⋃ i : Bool × S2BPuncIdx Sel,
      (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) := by
    refine (hR_lf.subset hD_sub).isClosed_iUnion fun i => ?_
    have hcont : ContinuousOn (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) modelPuncturedTorus4D :=
      ((R i.1).torus i.2).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono fun _ hz =>
          (modelPuncturedTorus4D_subset_openDom hz).1)
        (fun _ hz => ((R i.1).torus i.2).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))
    exact (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn hcont).isClosed
  have hAnn_cpt : IsCompact cdx25B_annulus := by
    let B : Set (Euc 2 × Euc 2) :=
      {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ×ˢ Metric.closedBall (0 : Euc 2) 1
    have hB1 : IsCompact {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} :=
      (isCompact_closedBall (0 : Euc 2) (3 / 2)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
    have hEq : cdx25B_annulus = euc2ProdToEuc4 '' B := by
      ext z; constructor
      · intro hz
        exact ⟨euc4ToEuc2Prod z, ⟨⟨hz.1, hz.2.1⟩, mem_closedBall_zero_iff.mpr hz.2.2⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨w, hw, rfl⟩
        change 1 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 w)).1‖ ∧ _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨hw.1.1, hw.1.2, mem_closedBall_zero_iff.mp hw.2⟩
    rw [hEq]
    exact (hB1.prod (isCompact_closedBall (0 : Euc 2) 1)).image contDiff_euc2ProdToEuc4.continuous
  have hA_cl : IsClosed (⋃ i : Bool × S2BPuncIdx Sel, (A_ext i).F '' cdx25B_annulus) :=
    hA_lf.isClosed_iUnion fun i =>
      (hAnn_cpt.image_of_continuousOn ((A_ext i).hcd.continuousOn.mono (A_ext i).hSub)).isClosed
  have hZ_cl : IsClosed Z_LinkB := (hD_cl.union hA_cl).union swCaseAAlt09_isClosed_emptyCores
  have hD_v6 : Disjoint (⋃ i : Bool × S2BPuncIdx Sel,
      (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) (v6StepDKbB Qv) :=
    disjoint_iUnion_left.mpr fun i =>
      ((R i.1).properties.2.2.2.2.1 i.2).mono
        ((fun _ ⟨z, hz, rfl⟩ => ⟨torusNormalScale (1 / 2) z,
          torusNormalScale_mem_torus (by norm_num) (by norm_num) hz, rfl⟩) :
          (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆
            ((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D)
        swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy
  have hZ_clear : Disjoint Z_LinkB (v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1) :=
    ((hD_v6.mono_right diff_subset).union_left
      ((disjoint_iUnion_left.mpr hA_v6).mono_right diff_subset)).union_left
      swCaseAAlt09_emptyCores_disj_v6DiffStage1
  exact swCaseAAlt08_universal_stage1_and_P1_clear_offsetWallBox hFull hExtra hRet_clear_bdy l_y hZ_cl hZ_clear

end ZeroFinSpliceAndLinkBWallBoxes

/-! ## Section 3: Positive-Branch `Sub24_08C` Half-Branch Packager & Direct `hP1A_v3` Closure -/

section MasterPositiveBranchAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Automatic `swarmGuidePieceRadius` Packager (`swCaseAAlt09_halfBranch_of_grope1`)**:
Upgrades ANY height-1 grope `H : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1` (e.g., direct output of
`Sub24_08C.sub24_08C_tubeGrope1_of_convexFiberImages` at `R_out = 1/2` fed by `SwBBPush_05` +
`swCaseAAlt09_annulus_precomp_normalScale` + `SwPosGenus_03` / `SwRSplice_01` handles!) to a literal
`CdxSolUltraHalfBranch (sep := sep) x`, deriving `HasControlDiameter r (swarmGuidePieceRadius η_fill)`
automatically from `hBody_small` + `CdxUltra25TopCapGood` via `extra05E_sub25_fullBranch_small`! -/
theorem swCaseAAlt09_halfBranch_of_grope1
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (H : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
    (hSeam : H.bodyCarrier ∩ (S1.T x.1).stage.toThickened.thickening = Set.range (extra05E_sub25_parBdry x).map)
    (hV3B : Sub24V3BStageClearAt H.stage (1 / 2 : ℝ) (v6StepDKbB Qv))
    (hFinA : ∀ i, (H.childA i).disc.doublePoints.Finite)
    (hFinB : ∀ i, (H.childB i).disc.doublePoints.Finite)
    (hGoodA : ∀ i, CdxUltra25TopCapGood (sep := sep) (H.childA i))
    (hGoodB : ∀ i, CdxUltra25TopCapGood (sep := sep) (H.childB i))
    (hBody_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill) H.bodyCarrier)
    (hForeignS1 : ∀ l, x.1 ≠ l → Disjoint H.bodyCarrier (S1.T l).stage.toThickened.thickening)
    (hLocalFill : Disjoint (H.bodyCarrier ∪ H.openCapsCarrier) (s2bLocalFillGropeUnion S1))
    (hOpenS1 : ∀ l, Disjoint H.openCapsCarrier (S1.T l).stage.toThickened.thickening)
    (hOwnCol : Disjoint (H.bodyCarrier ∪ H.openCapsCarrier)
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
    (hForCol : ∀ l, x.1 ≠ l →
      Disjoint (H.bodyCarrier ∪ H.openCapsCarrier) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hExact : ∀ m, Disjoint H.bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hCresc : ∀ m, Disjoint H.bodyCarrier ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) :
    CdxSolUltraHalfBranch (sep := sep) x := by
  have hBodyEq : H.bodyCarrier = H.stage.toThickened.thickening :=
    SwarmV5.swarmGuide_height1_bodyCarrier_eq H
  have hBranchSmall :
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (H.bodyCarrier ∪ H.openCapsCarrier) := by
    let S := H.stage
    let C_top : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → Set M :=
      Sum.elim (fun j₂ => Set.range (H.childA j₂).disc.framing)
        (fun j₂ => Set.range (H.childB j₂).disc.framing)
    have hC_diam : ∀ i, HasControlDiameter r (extra05_r1CapRadius η_fill) (C_top i) := by
      rintro (j₂ | j₂); exact (hGoodA j₂).1; exact (hGoodB j₂).1
    have hBC : ∀ i, (H.bodyCarrier ∩ C_top i).Nonempty := by
      rw [hBodyEq]
      rintro (j₂ | j₂)
      · exact ⟨(S.toThickened.basisA j₂).map extra05E_baseAttPt,
          S.toThickened.basisA_subset j₂ ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (H.childA j₂).disc.agrees_boundary extra05E_baseAttPt⟩⟩
      · exact ⟨(S.toThickened.basisB j₂).map extra05E_baseAttPt,
          S.toThickened.basisB_subset j₂ ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (H.childB j₂).disc.agrees_boundary extra05E_baseAttPt⟩⟩
    refine (extra05E_sub25_fullBranch_small η_fill hBody_small hC_diam hBC).2.mono ?_
    refine union_subset subset_union_left (union_subset ?_ ?_)
    · exact iUnion_subset fun j₂ =>
        (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inl j₂)).trans subset_union_right)
    · exact iUnion_subset fun j₂ =>
        (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inr j₂)).trans subset_union_right)
  exact ⟨H, hSeam, hV3B, hFinA, hFinB, hGoodA, hGoodB, hBody_small, hBranchSmall,
    hForeignS1, hLocalFill, hOpenS1, hOwnCol, hForCol, hExact, hCresc⟩

/-- **Master Positive-Branch `Sub24_08C` → `SwV3BSub32P1Good`/`CdxSolUltra_03H` → Untouched `hP1A_v3` Closure**:
Closes untouched frozen `Poincare4DModern.Core.hP1A_v3` directly from positive-puncture (`Sel.P x ≠ ∅`)
`Sub24_08C` tube-absorbed height-1 gropes (consuming `SwBBPush_05` + `swCaseAAlt09_annulus_precomp_normalScale`
+ `SwPosGenus_03` / `SwCaseAAlt_09` spliced donors + `SwCaseAAlt_08` obstacle-clear real-wall boxes)
without manually constructing ANY zero-puncture branch, ANY `.localFill` branch, or ANY `swarmGuidePieceRadius` bound! -/
theorem swCaseAAlt09_hP1A_v3_of_positiveHalfBranchSupply
    (hPos :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        ∀ (outCaps : Sub24OutwardCaps Qv hLift)
          (probe : Sub24ForeignBaseProbe Qv hLift)
          {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
          (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
            V0Stage1ClearV3_ClosedLoc ε
              ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
                cdxUltra25B_angularReserveUnion Qv) S1 →
            Sub24ProtStage1HalfwayNeck Qv hLift S1 →
            SwM1DonorSepExtra sep →
            ∀ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
              (Sel : Extra05EPunctureSelection G),
              Nonempty (S2BPuncIdx Sel) →
              let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
              let Ipos := {x : I // Sel.P x ≠ ∅}
              ∃ (Hpos : ∀ x : Ipos, SmoothModelGrope4D (extra05E_sub25_parBdry x.1) 1),
                (∀ x : Ipos,
                  (Hpos x).bodyCarrier ∩ (S1.T x.1.1).stage.toThickened.thickening =
                    Set.range (extra05E_sub25_parBdry x.1).map ∧
                  Sub24V3BStageClearAt (Hpos x).stage (1 / 2 : ℝ) (v6StepDKbB Qv) ∧
                  (∀ i, ((Hpos x).childA i).disc.doublePoints.Finite) ∧
                  (∀ i, ((Hpos x).childB i).disc.doublePoints.Finite) ∧
                  (∀ i, CdxUltra25TopCapGood (sep := sep) ((Hpos x).childA i)) ∧
                  (∀ i, CdxUltra25TopCapGood (sep := sep) ((Hpos x).childB i)) ∧
                  HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Hpos x).bodyCarrier ∧
                  (∀ l, x.1.1 ≠ l → Disjoint (Hpos x).bodyCarrier (S1.T l).stage.toThickened.thickening) ∧
                  Disjoint ((Hpos x).bodyCarrier ∪ (Hpos x).openCapsCarrier) (s2bLocalFillGropeUnion S1) ∧
                  (∀ l, Disjoint (Hpos x).openCapsCarrier (S1.T l).stage.toThickened.thickening) ∧
                  Disjoint ((Hpos x).bodyCarrier ∪ (Hpos x).openCapsCarrier)
                    ((Qv.Q.S.outerCollar x.1.1).collarMap '' outerCollarClosedHalf) ∧
                  (∀ l, x.1.1 ≠ l →
                    Disjoint ((Hpos x).bodyCarrier ∪ (Hpos x).openCapsCarrier)
                      (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
                  (∀ m, Disjoint (Hpos x).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
                  (∀ m, Disjoint (Hpos x).bodyCarrier
                    ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))) ∧
                Pairwise (Disjoint on fun x : Ipos => (Hpos x).bodyCarrier) ∧
                (∀ x y : Ipos, x ≠ y → Disjoint (Hpos x).openCapsCarrier (Hpos y).bodyCarrier) ∧
                (∀ y : Ipos, Disjoint (swCaseAAlt09EmptyCores Sel)
                  ((Hpos y).bodyCarrier ∪ (Hpos y).openCapsCarrier))) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine cdxSolUltra_hP1A_v3_of_positiveCoreAvoidSupply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra G Sel hNE
  obtain ⟨Hpos, hOK, hPW, hOpen, hCore⟩ :=
    hPos η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra G Sel hNE
  let Bpos (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) :
      CdxSolUltraHalfBranch (sep := sep) x.1 :=
    swCaseAAlt09_halfBranch_of_grope1 x.1 (Hpos x)
      (hOK x).1 (hOK x).2.1 (hOK x).2.2.1 (hOK x).2.2.2.1 (hOK x).2.2.2.2.1 (hOK x).2.2.2.2.2.1
      (hOK x).2.2.2.2.2.2.1 (hOK x).2.2.2.2.2.2.2.1 (hOK x).2.2.2.2.2.2.2.2.1
      (hOK x).2.2.2.2.2.2.2.2.2.1 (hOK x).2.2.2.2.2.2.2.2.2.2.1
      (hOK x).2.2.2.2.2.2.2.2.2.2.2.1 (hOK x).2.2.2.2.2.2.2.2.2.2.2.2.1
      (hOK x).2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨Bpos, hPW, hOpen, fun x hx y => ?_⟩
  exact (hCore y).mono_left (Set.subset_iUnion
    (fun z : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x = ∅} =>
      Set.range (G.C z.1).disc.core) ⟨x, hx⟩)

end MasterPositiveBranchAssembly

#print axioms swCaseAAlt09_annulus_precomp_normalScale
#print axioms swCaseAAlt09_iter_pure2DCore_reframe_smoothRho
#print axioms swCaseAAlt09_zeroFin_cappedReceiverSplice_of_02H
#print axioms swCaseAAlt09_isClosed_emptyCores
#print axioms swCaseAAlt09_emptyCores_disj_v6DiffStage1
#print axioms swCaseAAlt09_realWallBoxes_clear_LinkB_and_emptyCores
#print axioms swCaseAAlt09_halfBranch_of_grope1
#print axioms swCaseAAlt09_hP1A_v3_of_positiveHalfBranchSupply

end Poincare4DModern.Core
