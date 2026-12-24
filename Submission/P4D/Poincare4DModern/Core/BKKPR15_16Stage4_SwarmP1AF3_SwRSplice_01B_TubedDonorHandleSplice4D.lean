/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01A_CollarRescalerAndSeamGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final-Mile Upstream Splice Part B (`SwRSplice_01B`): Tubed Thinned-Donor Handle Splice
(`BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01B_TubedDonorHandleSplice4D`)
Strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section TubedDonorHandleSplice

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Glues ANY regular incoming exterior-tube annulus `A` onto `T.torusMap ∘ torusNormalScale d`
(`0 < d ≤ 1`), yielding a `C^∞` regular embedded `torusMap : torusOpenDom → M` on `modelPuncturedTorus4D`. -/
theorem swRSplice_glue_annulus_onto_thinDonor_torusMap
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ32 : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ32)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (b_q : Bool)
    (A : Cdx25B2RegularAnnulus M)
    (hOut : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((T.torusMap ∘ torusNormalScale d) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, q.1.2.1)))
    (hDisj_donor : Disjoint (A.F '' cdx25B_openAnnulus)
      ((T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D))
    {V_seam : Set M} (hV_open : IsOpen V_seam)
    (hV_rim : ∀ q : attachingRegion,
      ((T.torusMap ∘ torusNormalScale d) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_seam) :
    let F_donor := T.torusMap ∘ torusNormalScale d
    let D_thin := F_donor '' modelPuncturedTorus4D
    ∃ (torusMap : Euc4 → M) (torusOpenDom : Set Euc4),
      IsOpen torusOpenDom ∧
      modelPuncturedTorus4D ⊆ torusOpenDom ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom ∧
      (∀ z ∈ torusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z)) ∧
      Set.InjOn torusMap modelPuncturedTorus4D ∧
      (∀ p : attachingRegion,
        A.F (handleToEuc4 p.1) =
          torusMap (torusThickMap
            (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.1.1
            (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.2.1
            p.1.2.1)) ∧
      (∃ ε_in : ℝ, 0 < ε_in ∧ ε_in ≤ 1 / 64 ∧
        ∀ q v : Euc 2, 1 / 4 - ε_in < ‖q‖ → ‖q‖ < 1 / 4 + ε_in → ‖v‖ < 1 →
          euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v) ∈ A.U →
          torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusOpenDom ∧
          torusMap (torusChordMap (euc2ProdToEuc4 (q, v))) =
            A.F (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v))) ∧
      (∀ p : attachingRegion, torusMap (torusBasisAMap p) = F_donor (torusBasisAMap p)) ∧
      (∀ p : attachingRegion, torusMap (torusBasisBMap p) = F_donor (torusBasisBMap p)) ∧
      torusMap '' modelPuncturedTorus4D ⊆ A.F '' cdx25B_annulus ∪ V_seam ∪ D_thin ∧
      torusMap '' (modelPuncturedTorus4D \
        (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
          torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}) ⊆
        A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_seam ∪ D_thin := by
  classical
  intro F_donor D_thin
  let H : Euc4 → M := F_donor ∘ torusChordMap
  let R_bq := swRSpliceRefl4D b_q
  let J_in : Euc4 → Euc4 := cdx25B2_radAffine (3 / 2) (2 / 3) ∘ R_bq
  let J_out : Euc4 → Euc4 := cdx25B2_radScale (1 / 4)
  let U_in : Set Euc4 := R_bq ⁻¹' cdx25B2_radAffineDom (2 / 3) ∩ J_in ⁻¹' A.U
  let S_out : Set Euc4 := modelPuncturedTorus4D ∩
    {z | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}
  let K_in : Set Euc4 := cdx25B2_annBand (1 / 2) 1
  let K_out : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let U_donor : Set Euc4 := torusThickOpenDom ∩ torusNormalScale d ⁻¹' T.torusOpenDom
  obtain ⟨hUdon_open, hFdon_cd, hFdon_bij⟩ := cdx25B2_precomp_regular
    isOpen_torusThickOpenDom T.htor_open T.htor_cd T.htor_bij
    (contDiffOn_torusNormalScale d) (fun _ hz => torusNormalScale_bijective_fderiv hd0 hd1 hz)
  have hMod_sub_Udon : modelPuncturedTorus4D ⊆ U_donor := fun z hz =>
    ⟨modelPuncturedTorus4D_subset_openDom hz,
     T.htor_dom_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus hd0 hd1 hz))⟩
  have hFdon_inj : Set.InjOn F_donor modelPuncturedTorus4D := fun x hx y hy hEq =>
    torusNormalScale_injOn hd0 hd1 (modelPuncturedTorus4D_subset_openDom hx)
      (modelPuncturedTorus4D_subset_openDom hy)
      (T.htor_inj_full
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus hd0 hd1 hx))
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus hd0 hd1 hy)) hEq)
  have hJin_data (z : Euc4) (hz : z ∈ K_in) :
      J_in z ∈ cdx25B_annulus ∧ ‖(euc4ToEuc2Prod (J_in z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ + 1 / 2 := by
    have hDz : R_bq z ∈ cdx25B2_radAffineDom (2 / 3) := by
      refine ⟨by rw [swRSpliceRefl4D_fst_norm]; linarith [hz.1], ?_⟩
      rw [swRSpliceRefl4D_fst_norm]; linarith [hz.1]
    have hn := cdx25B2_radAffine_norm (c := 3 / 2) (L := 2 / 3) (by norm_num) hDz
    rw [swRSpliceRefl4D_fst_norm] at hn
    have hne : ‖(euc4ToEuc2Prod (J_in z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ + 1 / 2 := by
      change ‖(euc4ToEuc2Prod (cdx25B2_radAffine (3 / 2) (2 / 3) (R_bq z))).1‖ = _; linarith
    have hs : (euc4ToEuc2Prod (J_in z)).2 = (euc4ToEuc2Prod z).2 := by
      change (euc4ToEuc2Prod (cdx25B2_radAffine (3 / 2) (2 / 3) (R_bq z))).2 = _
      rw [cdx25B2_radAffine_snd, swRSpliceRefl4D_snd]
    exact ⟨⟨by linarith [hz.1], by linarith [hz.2.1], by rw [hs]; exact hz.2.2⟩, hne⟩
  have hJout_fst (z : Euc4) : ‖(euc4ToEuc2Prod (J_out z)).1‖ = (1 / 4 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
    dsimp only [J_out]; rw [cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hJout_snd (z : Euc4) : (euc4ToEuc2Prod (J_out z)).2 = (euc4ToEuc2Prod z).2 := by
    dsimp only [J_out]; rw [cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hJout_mod (z : Euc4) (hz : z ∈ K_out) : torusChordMap (J_out z) ∈ modelPuncturedTorus4D :=
    swRSplice_chord_mem_model (by rw [hJout_fst]; linarith [hz.1])
      (by rw [hJout_fst]; linarith [hz.2.1]) (by rw [hJout_snd]; exact hz.2.2)
  obtain ⟨δ, W_glue, F_glue, hδ0, hδ8, hW_open, hW_in, hW_sub, hFg_cd, hFg_bij,
      hFg_in, hFg_out, hFg_V', hFg_Kout, hFg_inj⟩ :=
    swRSplice_glue_annulus_to_chordSeam T hd0 hd1 b_q A hOut hDisj_donor hV_open hV_rim
  -- Pull back `F_glue` on `U_col` and patch onto `F_donor` on `U_out_tor`.
  let G_col : Euc4 → Euc4 := swRSpliceCollarMap ∘ SwarmV5.torusChordInv
  let U_ch_band : Set Euc4 := SwarmV5.torusChordOpenDom ∩
    {z | (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1‖ ∧
         ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1‖ < 3 / 8 ∧
         ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z)).2‖ < 3 / 2}
  have hUchb_open : IsOpen U_ch_band :=
    SwarmV5.contDiffOn_torusChordInv.continuousOn.isOpen_inter_preimage SwarmV5.isOpen_torusChordOpenDom
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hGcol_cd : ContDiffOn ℝ ∞ G_col U_ch_band :=
    swRSpliceCollarMap_contDiffOn.comp
      (SwarmV5.contDiffOn_torusChordInv.mono inter_subset_left)
      (fun z hz => norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod _).1‖ ≠ 0; linarith [hz.2.1]))
  have hGcol_bij : ∀ z ∈ U_ch_band, Function.Bijective (fderiv ℝ G_col z) := fun z hz => by
    have hne : euc4FstCLM (SwarmV5.torusChordInv z) ≠ 0 :=
      norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod _).1‖ ≠ 0; linarith [hz.2.1])
    have hopen : IsOpen {w : Euc4 | euc4FstCLM w ≠ 0} := isOpen_ne.preimage euc4FstCLM.continuous
    unfold G_col
    rw [fderiv_comp z
      ((swRSpliceCollarMap_contDiffOn.contDiffAt (hopen.mem_nhds hne)).differentiableAt (by simp))
      ((SwarmV5.contDiffOn_torusChordInv.contDiffAt (SwarmV5.isOpen_torusChordOpenDom.mem_nhds hz.1)).differentiableAt (by simp))]
    exact (swRSpliceCollarMap_bijective_fderiv hne).comp
      (SwarmV5.torusChordInv_bijective_fderiv hz.1 (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2]))
  obtain ⟨hUcol_open, hFcol_cd, hFcol_bij⟩ :=
    cdx25B2_precomp_regular hUchb_open hW_open hFg_cd hFg_bij hGcol_cd hGcol_bij
  let U_col : Set Euc4 := U_ch_band ∩ G_col ⁻¹' W_glue
  let U_out_tor : Set Euc4 := U_donor ∩
    {z | (11 / 32 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}
  have hUout_tor_open : IsOpen U_out_tor := by
    have hθ : ContinuousOn torusThickInvTheta U_donor :=
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono inter_subset_left
    have hφ : ContinuousOn torusThickInvPhi U_donor :=
      ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono inter_subset_left
    exact (((hθ.sub continuousOn_const).norm.pow 2).add
      ((hφ.sub continuousOn_const).norm.pow 2)).isOpen_inter_preimage hUdon_open isOpen_Ioi
  have hOverlap : ∀ z ∈ U_col ∩ U_out_tor, F_glue (G_col z) = F_donor z := by
    rintro z ⟨⟨hzB, hzW⟩, hzO⟩
    have hnsq := SwarmV5.torusChordInv_fst_norm_sq hzB.1
    have hO : (11 / 32 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := hzO.2
    have hq_gt : (11 / 32 : ℝ) < ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1‖ := by
      nlinarith [norm_nonneg (euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1, hnsq, hO]
    have hG_eq : G_col z =
        euc2ProdToEuc4 ((4 : ℝ) • (euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1,
          (euc4ToEuc2Prod (SwarmV5.torusChordInv z)).2) := by
      change swRSpliceCollarMap (SwarmV5.torusChordInv z) = _
      unfold swRSpliceCollarMap
      have hq_gt' : (11 / 32 : ℝ) ≤ ‖euc4FstCLM (SwarmV5.torusChordInv z)‖ := hq_gt.le
      rw [swRSpliceScale_eq_four hq_gt']; rfl
    have hGn : (5 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod (G_col z)).1‖ := by
      rw [hG_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    rw [hFg_out (G_col z) hzW (by linarith)]
    change F_donor (torusChordMap (J_out (G_col z))) = F_donor z
    have hJG : J_out (G_col z) = SwarmV5.torusChordInv z := by
      dsimp only [J_out]; rw [hG_eq, cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
      norm_num only; rw [one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hJG, SwarmV5.torusChordMap_torusChordInv hzB.1]
  let torusOpenDom : Set Euc4 := U_col ∪ U_out_tor
  let torusMap : Euc4 → M := fun z => if z ∈ U_out_tor then F_donor z else F_glue (G_col z)
  have hTor_on_out : ∀ z ∈ U_out_tor, torusMap z = F_donor z := fun z hz => by simp [torusMap, hz]
  have hTor_on_col : ∀ z ∈ U_col, torusMap z = F_glue (G_col z) := fun z hz => by
    dsimp only [torusMap]; split_ifs with ho
    · exact (hOverlap z ⟨hz, ho⟩).symm
    · rfl
  have hTor_open : IsOpen torusOpenDom := hUcol_open.union hUout_tor_open
  have hScol_mem_Ucol : ∀ z ∈ modelPuncturedTorus4D,
      ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2 →
      z ∈ U_col ∧ G_col z ∈ K_in ∪ K_out := fun z hz hlt => by
    have hch : z ∈ SwarmV5.torusChordOpenDom :=
      SwarmV5.mem_torusChordOpenDom_of_dist_sq_lt_one (modelPuncturedTorus4D_subset_openDom hz) (by linarith)
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hp, _⟩, rfl⟩
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv
    have hnsq := SwarmV5.torusChordInv_fst_norm_sq hch
    have hp' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hp
    rw [hinv.1, hinv.2.1] at hnsq hlt
    set z0 := torusThickMap θ.1 φ.1 v.1
    have hq_lo : (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z0)).1‖ := by
      nlinarith [norm_nonneg (euc4ToEuc2Prod (SwarmV5.torusChordInv z0)).1, hnsq, hp']
    have hq_hi : ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z0)).1‖ < 3 / 8 := by
      nlinarith [norm_nonneg (euc4ToEuc2Prod (SwarmV5.torusChordInv z0)).1, hnsq, hlt]
    have hv_eq : (euc4ToEuc2Prod (SwarmV5.torusChordInv z0)).2 = v.1 := by
      unfold SwarmV5.torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hinv.2.2]
    have hGn_lo : (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod (G_col z0)).1‖ := by
      change (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod (swRSpliceCollarMap _)).1‖; rw [swRSpliceCollarMap_fst_norm]
      have hmono := swRSpliceScale_mul_strictMono.monotoneOn
        (show (1 / 4 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
        (show _ ∈ Set.Ioi (0 : ℝ) from by change (0 : ℝ) < _; linarith) hq_lo
      rw [swRSpliceScale_eq_two (r := 1 / 4) (by norm_num)] at hmono; linarith
    have hGn_hi : ‖(euc4ToEuc2Prod (G_col z0)).1‖ < 3 / 2 := by
      change ‖(euc4ToEuc2Prod (swRSpliceCollarMap _)).1‖ < 3 / 2; rw [swRSpliceCollarMap_fst_norm]
      have hmono := swRSpliceScale_mul_strictMono
        (show _ ∈ Set.Ioi (0 : ℝ) from by change (0 : ℝ) < _; linarith)
        (show (3 / 8 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) hq_hi
      dsimp only at hmono; rw [swRSpliceScale_eq_four (r := 3 / 8) (by norm_num)] at hmono; linarith
    have hGsnd : ‖(euc4ToEuc2Prod (G_col z0)).2‖ ≤ 1 := by
      change ‖(euc4ToEuc2Prod (swRSpliceCollarMap _)).2‖ ≤ 1; rw [swRSpliceCollarMap_snd, hv_eq]; exact hv
    have hmem : G_col z0 ∈ K_in ∪ K_out := by
      by_cases h1 : ‖(euc4ToEuc2Prod (G_col z0)).1‖ ≤ 1
      · exact Or.inl ⟨hGn_lo, h1, hGsnd⟩
      · exact Or.inr ⟨le_of_not_ge h1, hGn_hi.le, hGsnd⟩
    exact ⟨⟨⟨hch, by linarith, hq_hi, by rw [hv_eq]; linarith⟩, hW_sub hmem⟩, hmem⟩
  have hMod_sub : modelPuncturedTorus4D ⊆ torusOpenDom := fun z hz => by
    by_cases hlt : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2
    · exact Or.inl (hScol_mem_Ucol z hz hlt).1
    · exact Or.inr ⟨hMod_sub_Udon hz, by change (11 / 32 : ℝ) ^ 2 < _; linarith⟩
  have hTor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom := fun z hz => by
    rcases hz with hc | ho
    · exact ((hFcol_cd.contMDiffAt (hUcol_open.mem_nhds hc)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUcol_open.mem_nhds hc) fun y hy => hTor_on_col y hy)).contMDiffWithinAt
    · exact ((hFdon_cd.contMDiffAt (hUdon_open.mem_nhds ho.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUout_tor_open.mem_nhds ho) fun y hy => hTor_on_out y hy)).contMDiffWithinAt
  have hTor_bij : ∀ z ∈ torusOpenDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z) := fun z hz => by
    rcases hz with hc | ho
    · have hev : (chartAt Euc4 (torusMap z) ∘ torusMap) =ᶠ[𝓝 z]
          (chartAt Euc4 (F_glue (G_col z)) ∘ (F_glue ∘ G_col)) := by
        rw [hTor_on_col z hc]
        exact Filter.eventually_of_mem (hUcol_open.mem_nhds hc) fun y hy =>
          congrArg (chartAt Euc4 (F_glue (G_col z))) (hTor_on_col y hy)
      rw [hev.fderiv_eq]; exact hFcol_bij z hc
    · have hev : (chartAt Euc4 (torusMap z) ∘ torusMap) =ᶠ[𝓝 z]
          (chartAt Euc4 (F_donor z) ∘ F_donor) := by
        rw [hTor_on_out z ho]
        exact Filter.eventually_of_mem (hUout_tor_open.mem_nhds ho) fun y hy =>
          congrArg (chartAt Euc4 (F_donor z)) (hTor_on_out y hy)
      rw [hev.fderiv_eq]; exact hFdon_bij z ho.1
  have hCross_disj : ∀ z₁ ∈ modelPuncturedTorus4D,
      ‖torusThickInvTheta z₁ - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z₁ - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2 →
      ∀ z₂ ∈ S_out, torusMap z₁ ≠ torusMap z₂ := fun z₁ hz₁ hlt z₂ hz₂ hEq => by
    obtain ⟨hz₁_col, hz₁_mem⟩ := hScol_mem_Ucol z₁ hz₁ hlt
    have hz₂_ge : (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z₂ - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z₂ - torusBaseE0‖ ^ 2 := hz₂.2
    have hz₂_out : z₂ ∈ U_out_tor := ⟨hMod_sub_Udon hz₂.1, by change (11 / 32 : ℝ) ^ 2 < _; linarith⟩
    rw [hTor_on_col z₁ hz₁_col, hTor_on_out z₂ hz₂_out] at hEq
    set w₁ := G_col z₁
    have hw₁_v : ‖(euc4ToEuc2Prod w₁).2‖ ≤ 1 := by rcases hz₁_mem with h | h <;> exact h.2.2
    have hw₁_lt32 : ‖(euc4ToEuc2Prod w₁).1‖ < 3 / 2 := by
      change ‖(euc4ToEuc2Prod (swRSpliceCollarMap _)).1‖ < 3 / 2
      rw [swRSpliceCollarMap_fst_norm]
      have hmono := swRSpliceScale_mul_strictMono
        (show _ ∈ Set.Ioi (0 : ℝ) from by change (0 : ℝ) < _; linarith [hz₁_col.1.2.1])
        (show (3 / 8 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) hz₁_col.1.2.2.1
      dsimp only at hmono; rw [swRSpliceScale_eq_four (r := 3 / 8) (by norm_num)] at hmono; linarith
    by_cases h1 : ‖(euc4ToEuc2Prod w₁).1‖ < 1
    · by_cases hδ : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1 - δ
      · rw [hFg_in w₁ hz₁_col.2 hδ] at hEq
        have hK1 : w₁ ∈ K_in := hz₁_mem.resolve_right fun hk => (not_le_of_gt h1) hk.1
        have hJ := hJin_data w₁ hK1
        exact Set.disjoint_left.mp hDisj_donor
          ⟨J_in w₁, ⟨hJ.1.1, by linarith [hJ.2, h1], hJ.1.2.2⟩, hEq⟩ ⟨z₂, hz₂.1, rfl⟩
      · have hV : F_glue w₁ ∈ V_seam ∩ (F_donor '' S_out)ᶜ := hFg_V' w₁ (le_of_not_ge hδ) h1.le hw₁_v
        exact hV.2 ⟨z₂, hz₂, hEq.symm⟩
    · have hge1 : 1 ≤ ‖(euc4ToEuc2Prod w₁).1‖ := le_of_not_gt h1
      obtain ⟨w', hw', hFw'⟩ := hFg_Kout w₁ hge1 (by linarith) hw₁_v
      have hz'_mod : torusChordMap (J_out w') ∈ modelPuncturedTorus4D := hJout_mod w' hw'
      have hz'_eq : torusChordMap (J_out w') = z₂ := hFdon_inj hz'_mod hz₂.1 (hFw'.symm.trans hEq)
      have hcd' := SwarmV5.torusChordInv_torusChordMap (w := J_out w')
        (by rw [hJout_fst]; linarith [hw'.2.1]) (by rw [hJout_snd]; linarith [hw'.2.2])
      have hnsq' := SwarmV5.torusChordInv_fst_norm_sq hcd'.1
      rw [hcd'.2, hJout_fst, hz'_eq] at hnsq'
      have hw'_eq32 : ‖(euc4ToEuc2Prod w').1‖ = 3 / 2 := by nlinarith [hw'.1, hw'.2.1, hnsq', hz₂_ge]
      have hFg_w' : F_glue w' = H (J_out w') := hFg_out w' (hW_sub (Or.inr hw')) (by linarith)
      have hw1_eq_w' : w₁ = w' := hFg_inj hz₁_mem (Or.inr hw') (hFw'.trans hFg_w'.symm)
      rw [hw1_eq_w', hw'_eq32] at hw₁_lt32
      linarith
  have hTor_inj : Set.InjOn torusMap modelPuncturedTorus4D := fun z₁ hz₁ z₂ hz₂ hEq => by
    by_cases h1 : ‖torusThickInvTheta z₁ - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z₁ - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2
    · by_cases h2 : ‖torusThickInvTheta z₂ - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z₂ - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2
      · obtain ⟨hc1, hm1⟩ := hScol_mem_Ucol z₁ hz₁ h1
        obtain ⟨hc2, hm2⟩ := hScol_mem_Ucol z₂ hz₂ h2
        rw [hTor_on_col z₁ hc1, hTor_on_col z₂ hc2] at hEq
        have hGeq : G_col z₁ = G_col z₂ := hFg_inj hm1 hm2 hEq
        have hCeq : SwarmV5.torusChordInv z₁ = SwarmV5.torusChordInv z₂ :=
          swRSpliceCollarMap_injOn
            (norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod _).1‖ ≠ 0; linarith [hc1.1.2.1]))
            (norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod _).1‖ ≠ 0; linarith [hc2.1.2.1])) hGeq
        rw [← SwarmV5.torusChordMap_torusChordInv hc1.1.1, ← SwarmV5.torusChordMap_torusChordInv hc2.1.1, hCeq]
      · exact (hCross_disj z₁ hz₁ h1 z₂ ⟨hz₂, le_of_not_gt h2⟩ hEq).elim
    · by_cases h2 : ‖torusThickInvTheta z₂ - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z₂ - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2
      · exact (hCross_disj z₂ hz₂ h2 z₁ ⟨hz₁, le_of_not_gt h1⟩ hEq.symm).elim
      · rw [hTor_on_out z₁ ⟨hMod_sub_Udon hz₁, by change (11 / 32 : ℝ) ^ 2 < _; linarith⟩,
            hTor_on_out z₂ ⟨hMod_sub_Udon hz₂, by change (11 / 32 : ℝ) ^ 2 < _; linarith⟩] at hEq
        exact hFdon_inj hz₁ hz₂ hEq
  have hInward : ∀ q v : Euc 2, 1 / 4 - 1 / 64 < ‖q‖ → ‖q‖ < 1 / 4 + 1 / 64 → ‖v‖ < 3 / 2 →
      euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v) ∈ A.U →
      torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusOpenDom ∧
      torusMap (torusChordMap (euc2ProdToEuc4 (q, v))) =
        A.F (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v)) := by
    intro q v hq_lo hq_hi hv hAU
    have hq_pos : 0 < ‖q‖ := by linarith
    let z := torusChordMap (euc2ProdToEuc4 (q, v))
    have hcd := SwarmV5.torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    have hGz : G_col z = euc2ProdToEuc4 ((2 : ℝ) • q, v) := by
      change swRSpliceCollarMap (SwarmV5.torusChordInv z) = _
      rw [hcd.2]; unfold swRSpliceCollarMap
      have h1 : euc4FstCLM (euc2ProdToEuc4 (q, v)) = q := by ext i; fin_cases i <;> rfl
      have h2 : euc4SndCLM (euc2ProdToEuc4 (q, v)) = v := by ext i; fin_cases i <;> rfl
      rw [h1, h2, swRSpliceScale_eq_two (by linarith)]
    have hR : R_bq (G_col z) = euc2ProdToEuc4 ((2 : ℝ) • tgReflX2D b_q q, v) := by
      rw [hGz, swRSpliceRefl4D_apply]
      have h1 : euc4FstCLM (euc2ProdToEuc4 ((2 : ℝ) • q, v)) = (2 : ℝ) • q := by ext i; fin_cases i <;> rfl
      have h2 : euc4SndCLM (euc2ProdToEuc4 ((2 : ℝ) • q, v)) = v := by ext i; fin_cases i <;> rfl
      rw [h1, h2, map_smul]
    have hR_norm : ‖(euc4ToEuc2Prod (R_bq (G_col z))).1‖ = 2 * ‖q‖ := by
      rw [hR, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm]
    have hJin_eq : J_in (G_col z) =
        euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v) := by
      change cdx25B2_radAffine (3 / 2) (2 / 3) (R_bq (G_col z)) = _
      rw [hR, cdx25B2_radAffine, Function.comp_apply, cdx25B2_radScale_eq]
      unfold collarLinMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), tgReflX2D_norm, smul_smul]
      congr 1; apply Prod.ext
      · congr 1; field_simp [hq_pos.ne']; ring
      · rfl
    have hGz_Uin : G_col z ∈ U_in := by
      refine ⟨⟨by rw [hR_norm]; linarith, ?_⟩, ?_⟩
      · rw [hR_norm]; linarith
      · change J_in (G_col z) ∈ A.U; rw [hJin_eq]; exact hAU
    have hGz_norm : ‖(euc4ToEuc2Prod (G_col z)).1‖ ≤ 1 - δ := by
      rw [hGz, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hδ8]
    have hGz_W : G_col z ∈ W_glue := hW_in (G_col z) hGz_Uin hGz_norm
    have hz_col : z ∈ U_col :=
      ⟨⟨hcd.1, by rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
        by rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
        by rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv⟩, hGz_W⟩
    exact ⟨Or.inl hz_col, by rw [hTor_on_col z hz_col, hFg_in (G_col z) hGz_W hGz_norm]; exact congrArg A.F hJin_eq⟩
  refine ⟨torusMap, torusOpenDom, hTor_open, hMod_sub, hTor_cd, hTor_bij, hTor_inj, ?_,
    ⟨1 / 64, by norm_num, le_rfl, fun q v h1 h2 hv hU => hInward q v h1 h2 (by linarith) hU⟩,
    ?_, ?_, ?_, ?_⟩
  · intro p
    let q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q p.1.1.1
    have hqn : ‖q‖ = 1 / 4 := by
      dsimp only [q]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm,
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    have hvec : euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, p.1.2.1) = handleToEuc4 p.1 := by
      rw [hqn]; dsimp only [q]
      rw [map_smul, tgReflX2D_invol, smul_smul]; norm_num only; rw [one_smul]; rfl
    have hA_mem : handleToEuc4 p.1 ∈ A.U := A.hSub (by
      have := cdx25B2_param_mem (s := 1) le_rfl (by norm_num) p
      simpa [handleToEuc4] using this)
    have hIn := (hInward q p.1.2.1 (by linarith [hqn]) (by linarith [hqn])
      (by linarith [mem_closedBall_zero_iff.mp p.1.2.2]) (hvec.symm ▸ hA_mem)).2
    rw [hvec, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4] at hIn
    exact hIn.symm
  · intro p
    have hA := SwarmV5.torusBasisA_dist_sq_gt_half p
    exact hTor_on_out (torusBasisAMap p)
      ⟨hMod_sub_Udon (torusBasis_mem_and_not_bdry.1 p).1, by change (11 / 32 : ℝ) ^ 2 < _; linarith [hA.2]⟩
  · intro p
    have hB := SwarmV5.torusBasisB_dist_sq_gt_half p
    exact hTor_on_out (torusBasisBMap p)
      ⟨hMod_sub_Udon (torusBasis_mem_and_not_bdry.2 p).1, by change (11 / 32 : ℝ) ^ 2 < _; linarith [hB.2]⟩
  · rintro _ ⟨z, hz, rfl⟩
    by_cases hlt : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2
    · obtain ⟨hz_col, hz_mem⟩ := hScol_mem_Ucol z hz hlt
      rw [hTor_on_col z hz_col]
      set w := G_col z
      have hw_v : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by rcases hz_mem with h | h <;> exact h.2.2
      by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ < 1
      · by_cases hδ : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
        · rw [hFg_in w hz_col.2 hδ]
          have hK1 : w ∈ K_in := hz_mem.resolve_right fun hk => (not_le_of_gt h1) hk.1
          exact Or.inl (Or.inl ⟨J_in w, (hJin_data w hK1).1, rfl⟩)
        · exact Or.inl (Or.inr (hFg_V' w (le_of_not_ge hδ) h1.le hw_v).1)
      · have hge1 : 1 ≤ ‖(euc4ToEuc2Prod w).1‖ := le_of_not_gt h1
        have hle32 : ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 := by rcases hz_mem with h | h <;> linarith [h.2.1]
        obtain ⟨w', hw', hFw'⟩ := hFg_Kout w hge1 hle32 hw_v
        exact Or.inr ⟨torusChordMap (J_out w'), hJout_mod w' hw', hFw'.symm⟩
    · rw [hTor_on_out z ⟨hMod_sub_Udon hz, by change (11 / 32 : ℝ) ^ 2 < _; linarith⟩]
      exact Or.inr ⟨z, hz, rfl⟩
  · rintro _ ⟨z, ⟨hz, hz_nb⟩, rfl⟩
    by_cases hlt : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2
    · obtain ⟨hz_col, hz_mem⟩ := hScol_mem_Ucol z hz hlt
      rw [hTor_on_col z hz_col]
      set w := G_col z
      have hw_v : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by rcases hz_mem with h | h <;> exact h.2.2
      have hgt_14 : (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1‖ := by
        rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hp, _⟩, rfl⟩
        have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        have hnsq := SwarmV5.torusChordInv_fst_norm_sq hz_col.1.1
        rw [hinv.1, hinv.2.1] at hnsq
        have hne : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≠ 1 / 16 := fun hEq =>
          hz_nb ⟨(θ, φ, v), hEq, rfl⟩
        have hgt16 : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 :=
          lt_of_le_of_ne hp hne.symm
        nlinarith [norm_nonneg (euc4ToEuc2Prod (SwarmV5.torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
      have hw_gt_half : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod w).1‖ := by
        change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (swRSpliceCollarMap _)).1‖
        rw [swRSpliceCollarMap_fst_norm]
        have hmono := swRSpliceScale_mul_strictMono
          (show (1 / 4 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
          (show _ ∈ Set.Ioi (0 : ℝ) from by change (0 : ℝ) < _; linarith) hgt_14
        dsimp only at hmono; rw [swRSpliceScale_eq_two (r := 1 / 4) (by norm_num)] at hmono; linarith
      by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ < 1
      · by_cases hδ : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
        · rw [hFg_in w hz_col.2 hδ]
          have hK1 : w ∈ K_in := hz_mem.resolve_right fun hk => (not_le_of_gt h1) hk.1
          have hd := hJin_data w hK1
          exact Or.inl (Or.inl ⟨J_in w, ⟨hd.1, by linarith [hd.2, hw_gt_half]⟩, rfl⟩)
        · exact Or.inl (Or.inr (hFg_V' w (le_of_not_ge hδ) h1.le hw_v).1)
      · have hge1 : 1 ≤ ‖(euc4ToEuc2Prod w).1‖ := le_of_not_gt h1
        have hle32 : ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 := by rcases hz_mem with h | h <;> linarith [h.2.1]
        obtain ⟨w', hw', hFw'⟩ := hFg_Kout w hge1 hle32 hw_v
        exact Or.inr ⟨torusChordMap (J_out w'), hJout_mod w' hw', hFw'.symm⟩
    · rw [hTor_on_out z ⟨hMod_sub_Udon hz, by change (11 / 32 : ℝ) ^ 2 < _; linarith⟩]
      exact Or.inr ⟨z, hz, rfl⟩

end TubedDonorHandleSplice

#print axioms swRSplice_glue_annulus_onto_thinDonor_torusMap

end Poincare4DModern.Core
