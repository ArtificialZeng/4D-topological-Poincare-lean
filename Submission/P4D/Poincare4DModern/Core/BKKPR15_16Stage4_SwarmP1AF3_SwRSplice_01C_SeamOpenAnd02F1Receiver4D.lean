/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01B_TubedDonorHandleSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02F1_EnrichedDonorTubes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final-Mile Upstream Splice Part C (`SwRSplice_01C`): Automatic `hseam_open` / `hbase_inter_torus` & `02F1` Receiver Join
(`BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01C_SeamOpenAnd02F1Receiver4D`)

Provides:
1. `swRSplice_hseam_open_and_inter_of_inwardCollar`: discharges BOTH `hbase_inter_torus` and
   `hseam_open` (via manifold IFT on `torusMap`) for `Sub24_07B` / `SwAlphaBody_03` / `Sub24Seal_05`
   from the inward collar of `SwRSplice_01B.swRSplice_glue_annulus_onto_thinDonor_torusMap`.
2. `swRSplice_join_incoming_onto_02F1_receiver`: joins any incoming exterior tube arriving at
   the inner rim `H (c • tgReflX2D b_q u, v)` of compiled `CdxAstraV3B_02.cdxAstraV3B_donor_receiving_annulus`
   onto the thinned donor's literal chord rim `H ((1/4) • tgReflX2D b_q u, v)` while preserving
   full `D_thin` open-annulus clearance and `hIn_ext` inward extension across `‖u‖ = 1`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Automatic `hseam_open` & `hbase_inter_torus` Adapter -/

section SeamOpenAndInter

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Discharges BOTH `hbase_inter_torus` and `hseam_open` (via manifold IFT on `torusMap` around
the seam point) for `Sub24_07B` / `SwAlphaBody_03` / `Sub24Seal_05`, from the inward collar
output of `swRSplice_glue_annulus_onto_thinDonor_torusMap` whenever `A.F` extends across `‖u‖ = 1`
into the punctured base interior! -/
theorem swRSplice_hseam_open_and_inter_of_inwardCollar
    {g : ℕ} {u : Fin g → Euc 2} {δ : Fin g → ℝ}
    (hδ_pos : ∀ l, 0 < δ l) (hu_in : ∀ l, ‖u l‖ + δ l < 1)
    (j : Fin g) (b_q : Bool)
    {F_base : Euc4 → M} (A : Cdx25B2RegularAnnulus M)
    (hStart : ∀ p : attachingRegion,
      A.F (handleToEuc4 p.1) =
        F_base (handleToEuc4 (⟨u j + δ j • p.1.1.1, by
          rw [mem_closedBall_zero_iff]
          calc ‖u j + δ j • p.1.1.1‖ ≤ ‖u j‖ + ‖δ j • p.1.1.1‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ_pos j).le,
                mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ 1 := (hu_in j).le⟩, p.1.2)))
    (hIn_ext : ∃ ε_b : ℝ, 0 < ε_b ∧
      ∀ z : Euc4, 1 - ε_b < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
        ‖(euc4ToEuc2Prod z).2‖ < 1 →
        z ∈ A.U ∧
        A.F z ∈ F_base '' (handleToEuc4 ''
          (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})))
    {torusMap : Euc4 → M} {torusOpenDom : Set Euc4}
    (htor_open : IsOpen torusOpenDom)
    (htor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom)
    (htor_bij : ∀ z ∈ torusOpenDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z))
    (hseam_glue : ∀ p : attachingRegion,
      A.F (handleToEuc4 p.1) =
        torusMap (torusThickMap
          (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.1.1
          (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.2.1
          p.1.2.1))
    {ε_in : ℝ} (hεin0 : 0 < ε_in) (hεin64 : ε_in ≤ 1 / 64)
    (hCollar : ∀ q v : Euc 2, 1 / 4 - ε_in < ‖q‖ → ‖q‖ < 1 / 4 + ε_in → ‖v‖ < 1 →
      euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v) ∈ A.U →
      torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusOpenDom ∧
      torusMap (torusChordMap (euc2ProdToEuc4 (q, v))) =
        A.F (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v)))
    (hNonBdry_disj : Disjoint
      (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}))
      (torusMap '' (modelPuncturedTorus4D \
        (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
          torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry})))
    (hRim_sub : F_base '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j}) ⊆
      F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) :
    (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∩
        (torusMap '' modelPuncturedTorus4D) =
      F_base '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j}) ∧
    (∀ p : StandardHandle, ‖(p.1 : Euc 2) - u j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F_base (handleToEuc4 p) ∈ W ∧
        W ⊆ F_base '' (handleToEuc4 ''
            (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
          (torusMap '' modelPuncturedTorus4DInt) ∪
          F_base '' (handleToEuc4 ''
            ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩
             {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2}))) := by
  classical
  constructor
  · refine subset_antisymm ?_ (subset_inter hRim_sub ?_)
    · rintro y ⟨hyB, ⟨z, hz, rfl⟩⟩
      by_cases hbd : z ∈ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
          torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}
      · rcases hbd with ⟨⟨θ, φ, v⟩, hbdry, rfl⟩
        let s : BoundaryS1 := (SwarmV5.swarmNeckSeamParam b_q).symm ⟨(θ, φ), hbdry⟩
        let p_att : attachingRegion := ⟨(⟨s.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s.2).le⟩, v), s.2⟩
        have hsp := (SwarmV5.swarmNeckSeamParam b_q).apply_symm_apply ⟨(θ, φ), hbdry⟩
        have h1 : (SwarmV5.swarmNeckSeamParam b_q ⟨p_att.1.1.1, p_att.2⟩).1.1.1 = θ.1 :=
          congrArg (fun x : torusPuncturedBdry => x.1.1.1) hsp
        have h2 : (SwarmV5.swarmNeckSeamParam b_q ⟨p_att.1.1.1, p_att.2⟩).1.2.1 = φ.1 :=
          congrArg (fun x : torusPuncturedBdry => x.1.2.1) hsp
        have hgl := (hseam_glue p_att).symm.trans (hStart p_att)
        rw [h1, h2] at hgl
        have hu_mem : u j + δ j • p_att.1.1.1 ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff]
          calc ‖u j + δ j • p_att.1.1.1‖ ≤ ‖u j‖ + ‖δ j • p_att.1.1.1‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ_pos j).le,
                mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
            _ ≤ 1 := (hu_in j).le
        refine ⟨_, ⟨⟨⟨u j + δ j • p_att.1.1.1, hu_mem⟩, p_att.1.2⟩, ?_, rfl⟩, hgl.symm⟩
        change ‖u j + δ j • p_att.1.1.1 - u j‖ = δ j
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ_pos j).le,
          mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
      · exact (Set.disjoint_left.mp hNonBdry_disj hyB ⟨z, ⟨hz, hbd⟩, rfl⟩).elim
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let s : Euc 2 := (δ j)⁻¹ • (p.1.1 - u j)
      have hs : ‖s‖ = 1 := by
        dsimp only [s]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hδ_pos j)).le, hp,
          inv_mul_cancel₀ (hδ_pos j).ne']
      let p_att : attachingRegion :=
        ⟨(⟨s, mem_closedBall_zero_iff.mpr hs.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hs⟩
      have hp_eq : u j + δ j • s = p.1.1 := by
        dsimp only [s]; rw [smul_smul, mul_inv_cancel₀ (hδ_pos j).ne', one_smul, add_sub_cancel]
      have hgl := (hStart p_att).symm.trans (hseam_glue p_att)
      have hpeq : (⟨u j + δ j • p_att.1.1.1, by
          rw [mem_closedBall_zero_iff]; calc ‖u j + δ j • p_att.1.1.1‖ ≤ ‖u j‖ + ‖δ j • p_att.1.1.1‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ_pos j).le, mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
            _ ≤ 1 := (hu_in j).le⟩, p_att.1.2) = p := Prod.ext (Subtype.ext hp_eq) rfl
      rw [hpeq] at hgl
      let sp := SwarmV5.swarmNeckSeamParam b_q ⟨p_att.1.1.1, p_att.2⟩
      exact ⟨torusThickMap sp.1.1.1 sp.1.2.1 p.2.1, ⟨(sp.1, p.2), ⟨sp.2.ge, trivial⟩, rfl⟩, hgl.symm⟩
  · intro p hp_r hp_v
    obtain ⟨ε_b, hεb0, hExt⟩ := hIn_ext
    let s₀ : Euc 2 := (δ j)⁻¹ • ((p.1 : Euc 2) - u j)
    have hs₀ : ‖s₀‖ = 1 := by
      dsimp only [s₀]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hδ_pos j)).le, hp_r,
        inv_mul_cancel₀ (hδ_pos j).ne']
    let q₀ : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q s₀
    have hq₀ : ‖q₀‖ = 1 / 4 := by
      dsimp only [q₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm, hs₀, mul_one]
    have hv₀ : ‖(p.2 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_v
    let z₀ : Euc4 := torusChordMap (euc2ProdToEuc4 (q₀, p.2.1))
    let p_att : attachingRegion :=
      ⟨(⟨s₀, mem_closedBall_zero_iff.mpr hs₀.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hs₀⟩
    have hvec0 : euc2ProdToEuc4 (((2 * ‖q₀‖ + 1 / 2) * ‖q₀‖⁻¹) • tgReflX2D b_q q₀, p.2.1) =
        handleToEuc4 p_att.1 := by
      rw [hq₀]; dsimp only [q₀]; rw [map_smul, tgReflX2D_invol, smul_smul]; norm_num only; rw [one_smul]; rfl
    have hA_mem0 : handleToEuc4 p_att.1 ∈ A.U := A.hSub (by
      have := cdx25B2_param_mem (s := 1) le_rfl (by norm_num) p_att
      simpa [handleToEuc4] using this)
    have hcol0 := hCollar q₀ p.2.1 (by linarith [hq₀]) (by linarith [hq₀]) hv₀ (hvec0.symm ▸ hA_mem0)
    have hz₀_dom : z₀ ∈ torusOpenDom := hcol0.1
    have hp_eq : u j + δ j • s₀ = p.1.1 := by
      dsimp only [s₀]; rw [smul_smul, mul_inv_cancel₀ (hδ_pos j).ne', one_smul, add_sub_cancel]
    have hz₀_eq : torusMap z₀ = F_base (handleToEuc4 p) := by
      dsimp only [z₀]; rw [hcol0.2, hvec0, hStart p_att]
      congr 1; exact congrArg handleToEuc4 (Prod.ext (Subtype.ext hp_eq) rfl)
    let ε_q : ℝ := min ε_in (min (ε_b / 2) (1 / 64))
    have hεq : 0 < ε_q := lt_min hεin0 (lt_min (half_pos hεb0) (by norm_num))
    let U_col : Set Euc4 := SwarmV5.torusChordOpenDom ∩
      {z | 1 / 4 - ε_q < ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1‖ ∧
           ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1‖ < 1 / 4 + ε_q ∧
           ‖(euc4ToEuc2Prod (SwarmV5.torusChordInv z)).2‖ < 1}
    have hUcol_open : IsOpen U_col :=
      SwarmV5.contDiffOn_torusChordInv.continuousOn.isOpen_inter_preimage SwarmV5.isOpen_torusChordOpenDom
        ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
    have hz₀_cd := SwarmV5.torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q₀, p.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq₀]; norm_num)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    have hz₀_Ucol : z₀ ∈ U_col := by
      refine ⟨hz₀_cd.1, ?_, ?_, ?_⟩ <;> dsimp only [z₀] <;>
        rw [hz₀_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      · linarith [hq₀, hεq]
      · linarith [hq₀, hεq]
      · exact hv₀
    let ch := chartAt Euc4 (torusMap z₀)
    have htf_cd : ContDiffAt ℝ ∞ (ch ∘ torusMap) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := torusMap z₀)).contMDiffAt
            (ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀
          (htor_cd.contMDiffAt (htor_open.mem_nhds hz₀_dom)))
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (ch ∘ torusMap) z₀)
      (LinearMap.ker_eq_bot.mpr (htor_bij z₀ hz₀_dom).1)
      (LinearMap.range_eq_top.mpr (htor_bij z₀ hz₀_dom).2)
    have hstr : HasStrictFDerivAt (ch ∘ torusMap) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      htf_cd.hasStrictFDerivAt_fderiv (by simp)
    let loc := hstr.toOpenPartialHomeomorph (ch ∘ torusMap)
    have hsrc : z₀ ∈ loc.source := hstr.mem_toOpenPartialHomeomorph_source
    have hVz_open : IsOpen (U_col ∩ torusOpenDom ∩ torusMap ⁻¹' ch.source ∩ loc.source) :=
      ((htor_cd.continuousOn.mono inter_subset_right).isOpen_inter_preimage
        (hUcol_open.inter htor_open) ch.open_source).inter loc.open_source
    let W_euc : Set Euc4 := loc.target ∩ loc.symm ⁻¹'
      (U_col ∩ torusOpenDom ∩ torusMap ⁻¹' ch.source ∩ loc.source)
    let W : Set M := ch.source ∩ ch ⁻¹' W_euc
    have hW_open : IsOpen W :=
      ch.continuousOn.isOpen_inter_preimage ch.open_source
        (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hVz_open)
    refine ⟨W, hW_open, ?_, ?_⟩
    · rw [← hz₀_eq]
      refine ⟨mem_chart_source Euc4 _, loc.map_source hsrc, ?_⟩
      change loc.symm (loc z₀) ∈ U_col ∩ torusOpenDom ∩ torusMap ⁻¹' ch.source ∩ loc.source
      rw [loc.left_inv hsrc]
      exact ⟨⟨⟨hz₀_Ucol, hz₀_dom⟩, mem_chart_source Euc4 _⟩, hsrc⟩
    · intro y hy
      set z := loc.symm (ch y)
      have hzU : z ∈ U_col := hy.2.2.1.1.1
      have hy_eq : y = torusMap z := (ch.injOn hy.2.2.1.2 hy.1 (loc.right_inv hy.2.1)).symm
      rw [hy_eq]
      set q := (euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1
      set v := (euc4ToEuc2Prod (SwarmV5.torusChordInv z)).2
      have hq_lo : 1 / 4 - ε_q < ‖q‖ := hzU.2.1
      have hq_hi : ‖q‖ < 1 / 4 + ε_q := hzU.2.2.1
      have hv_lt : ‖v‖ < 1 := hzU.2.2.2
      have hz_rec : z = torusChordMap (euc2ProdToEuc4 (q, v)) := by
        dsimp only [q, v]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, SwarmV5.torusChordMap_torusChordInv hzU.1]
      have hεq_in : ε_q ≤ ε_in := min_le_left _ _
      have hεq_b : ε_q ≤ ε_b / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hεq_64 : ε_q ≤ 1 / 64 := (min_le_right _ _).trans (min_le_right _ _)
      have hq_pos : 0 < ‖q‖ := by linarith
      let wA : Euc4 := euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v)
      have hwA_norm : ‖(euc4ToEuc2Prod wA).1‖ = 2 * ‖q‖ + 1 / 2 := by
        dsimp only [wA]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hq_pos.le)),
          tgReflX2D_norm, mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one]
      have hwA_snd : (euc4ToEuc2Prod wA).2 = v := by
        dsimp only [wA]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rcases lt_trichotomy (1 / 4 : ℝ) ‖q‖ with hgt | heq | hlt
      · left; right
        have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt (by linarith)).le
        have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt (by linarith)).le
        refine ⟨z, ?_, rfl⟩
        rw [hz_rec, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨((⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
            ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
            ⟨v, mem_closedBall_zero_iff.mpr hv_lt.le⟩), ⟨?_, mem_ball_zero_iff.mpr hv_lt⟩, rfl⟩
        change (1 / 16 : ℝ) < ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
        rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
        have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        rw [hsq]; nlinarith
      · right
        let s : Euc 2 := (4 : ℝ) • tgReflX2D b_q q
        have hs : ‖s‖ = 1 := by
          dsimp only [s]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm, ← heq]; norm_num
        let pa : attachingRegion :=
          ⟨(⟨s, mem_closedBall_zero_iff.mpr hs.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_lt.le⟩),
           mem_sphere_zero_iff_norm.mpr hs⟩
        have hwA_eq : wA = handleToEuc4 pa.1 := by
          dsimp only [wA, pa, s]; rw [← heq]; congr 1; apply Prod.ext
          · congr 1; norm_num
          · rfl
        have hwA_U : wA ∈ A.U := by
          rw [hwA_eq]; exact A.hSub (by
            have := cdx25B2_param_mem (s := 1) le_rfl (by norm_num) pa; simpa [handleToEuc4] using this)
        have htm := (hCollar q v (by linarith) (by linarith) hv_lt hwA_U).2
        rw [hz_rec, htm]
        change A.F wA ∈ _
        rw [hwA_eq, hStart pa]
        have hu_mem : u j + δ j • s ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff]
          calc ‖u j + δ j • s‖ ≤ ‖u j‖ + ‖δ j • s‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ_pos j).le, hs, mul_one]
            _ ≤ 1 := (hu_in j).le
        refine ⟨_, ⟨⟨⟨u j + δ j • s, hu_mem⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_lt.le⟩⟩, ⟨?_, ?_⟩, rfl⟩, rfl⟩
        · change ‖u j + δ j • s - u j‖ = δ j
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ_pos j).le, hs, mul_one]
        · exact mem_ball_zero_iff.mpr hv_lt
      · left; left
        have hext := hExt wA (by rw [hwA_norm]; linarith) (by rw [hwA_norm]; linarith)
          (by rw [hwA_snd]; exact hv_lt)
        rw [hz_rec, (hCollar q v (by linarith) (by linarith) hv_lt hext.1).2]
        exact hext.2

end SeamOpenAndInter

/-! ## Section 2: `02F1` Receiving-Annulus Reflection Join -/

section ReceiverJoin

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

/-- Joins ANY incoming exterior-tube annulus `A_in` arriving at the inner rim
`H (c • tgReflX2D b_q u, v)` of compiled `CdxAstraV3B_02.cdxAstraV3B_donor_receiving_annulus D p`
onto the thinned donor's literal chord rim `H ((1/4) • tgReflX2D b_q u, v)` via `cdx25B2_join_annuli`,
preserving full clearance of `D_thin` on `cdx25B_openAnnulus`! -/
theorem swRSplice_join_incoming_onto_02F1_receiver
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) (b_q : Bool)
    {c : ℝ} (A_recv : Cdx25B2RegularAnnulus M)
    (hRecv_in : ∀ q : attachingRegion,
      A_recv.F (handleToEuc4 q.1) =
        (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 (c • q.1.1.1, q.1.2.1)))
    (hRecv_out : ∀ q : attachingRegion,
      A_recv.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)))
    (hRecv_open : Disjoint (A_recv.F '' cdx25B_openAnnulus)
      (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (A_in : Cdx25B2RegularAnnulus M)
    (hSeam : ∀ q : attachingRegion,
      A_in.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 (c • tgReflX2D b_q q.1.1.1, q.1.2.1)))
    (hDisj_in_recv : Disjoint (A_in.F '' cdx25B_openAnnulus) (A_recv.F '' cdx25B_annulus))
    (hDisj_in_D : Disjoint (A_in.F '' cdx25B_annulus)
      (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    {V_join : Set M} (hVj_open : IsOpen V_join)
    (hVj_rim : ∀ q : attachingRegion,
      (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 (c • tgReflX2D b_q q.1.1.1, q.1.2.1)) ∈ V_join)
    (hVj_D : Disjoint V_join (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) :
    let H := ((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    let D_thin := ((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
    ∃ A_ext : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_ext.F (handleToEuc4 q.1) = A_in.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        A_ext.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          H (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, q.1.2.1))) ∧
      Disjoint (A_ext.F '' cdx25B_openAnnulus) D_thin ∧
      A_ext.F '' cdx25B_annulus ⊆ (A_in.F '' cdx25B_annulus ∪ V_join) ∪ A_recv.F '' cdx25B_annulus := by
  intro H D_thin
  let R_bq := swRSpliceRefl4D b_q
  obtain ⟨hUr_open, hFr_cd, hFr_bij⟩ :=
    cdx25B2_precomp_regular isOpen_univ A_recv.hU A_recv.hcd A_recv.hbij R_bq.contDiff.contDiffOn
      (fun _ _ => by rw [ContinuousLinearMap.fderiv]; exact swRSpliceRefl4D_bijective b_q)
  let A_r : Cdx25B2RegularAnnulus M := {
    U := Set.univ ∩ R_bq ⁻¹' A_recv.U
    F := A_recv.F ∘ R_bq
    hU := hUr_open
    hSub := fun _ hz => ⟨trivial, A_recv.hSub (swRSpliceRefl4D_mem_annulus b_q hz)⟩
    hcd := hFr_cd
    hbij := hFr_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      (swRSpliceRefl4D_bijective b_q).1
        (A_recv.hinj (swRSpliceRefl4D_mem_annulus b_q hz₁) (swRSpliceRefl4D_mem_annulus b_q hz₂) hEq)
  }
  have hAr_in (q : attachingRegion) : A_r.F (handleToEuc4 q.1) =
      H (euc2ProdToEuc4 (c • tgReflX2D b_q q.1.1.1, q.1.2.1)) := by
    let q' : attachingRegion :=
      ⟨(⟨tgReflX2D b_q q.1.1.1, mem_closedBall_zero_iff.mpr
          (by rw [tgReflX2D_norm]; exact (mem_sphere_zero_iff_norm.mp q.2).le)⟩, q.1.2),
       mem_sphere_zero_iff_norm.mpr (by rw [tgReflX2D_norm]; exact mem_sphere_zero_iff_norm.mp q.2)⟩
    have h1 : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := by ext i; fin_cases i <;> rfl
    have hEq : R_bq (handleToEuc4 q.1) = handleToEuc4 q'.1 := by
      rw [swRSpliceRefl4D_apply, h1, h2]; rfl
    change A_recv.F (R_bq (handleToEuc4 q.1)) = _
    rw [hEq, hRecv_in q']
  have hAr_out (q : attachingRegion) : A_r.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      H (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, q.1.2.1)) := by
    let q' : attachingRegion :=
      ⟨(⟨tgReflX2D b_q q.1.1.1, mem_closedBall_zero_iff.mpr
          (by rw [tgReflX2D_norm]; exact (mem_sphere_zero_iff_norm.mp q.2).le)⟩, q.1.2),
       mem_sphere_zero_iff_norm.mpr (by rw [tgReflX2D_norm]; exact mem_sphere_zero_iff_norm.mp q.2)⟩
    have hEq : R_bq (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1) := by
      rw [swRSpliceRefl4D_apply]
      have h1 : euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (3 / 2 : ℝ) • q.1.1.1 := by
        ext i; fin_cases i <;> rfl
      have h2 : euc4SndCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = q.1.2.1 := by
        ext i; fin_cases i <;> rfl
      rw [h1, h2, map_smul]
    change A_recv.F (R_bq _) = _
    rw [hEq, hRecv_out q']
  have hAr_img : A_r.F '' cdx25B_annulus ⊆ A_recv.F '' cdx25B_annulus := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨R_bq z, swRSpliceRefl4D_mem_annulus b_q hz, rfl⟩
  have hAr_open_img : A_r.F '' cdx25B_openAnnulus ⊆ A_recv.F '' cdx25B_openAnnulus := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨R_bq z, swRSpliceRefl4D_mem_openAnnulus b_q hz, rfl⟩
  obtain ⟨A_ext, hExt_in, hExt_out, hExt_sub, hExt_open⟩ :=
    cdx25B2_join_annuli A_in A_r hVj_open (fun q => (hSeam q).trans (hAr_in q).symm)
      (hDisj_in_recv.mono_right hAr_img) (fun q => by rw [hAr_in q]; exact hVj_rim q)
  refine ⟨A_ext, hExt_in, fun q => (hExt_out q).trans (hAr_out q), ?_,
    hExt_sub.trans (union_subset_union_right _ hAr_img)⟩
  exact ((hDisj_in_D.union_left hVj_D).union_left (hRecv_open.mono_left hAr_open_img)).mono_left hExt_open

end ReceiverJoin

#print axioms swRSplice_hseam_open_and_inter_of_inwardCollar
#print axioms swRSplice_join_incoming_onto_02F1_receiver

end Poincare4DModern.Core
