/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01_ExitRimsTo02F1Tubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_02_TwoFlankMultiBranchV3B4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_02_ControlledSupplyTopDown4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03G_MixedDirectControlledAssembly4D

/-!
# Path Alpha `P₁` Link B Bridge (`SwP1LinkB_01`): Single-Crossing Handle Splice → `SwMultiGlue_02` → `CdxSolUltraHalfBranch` / `SwV3BSub32P1Good`
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkB_01_SingleCrossingHandleToStageClear4D`)

Compact (`<20 KB`) bridge composing ALREADY-COMPILED `SwRSplice_01*` + `SwMultiGlue_02` +
`CdxSolUltra_03G` + `SwV3BSub32_02` directly onto positive-puncture `.parallelTorus` branches:
1. `swP1LinkB_framedDiskBoundary_ext` & `swP1LinkB_rebaseCap`: exact `FramedDiskBoundary`
   rebasing preserving `framing`, `doublePoints`, and `CdxUltra25TopCapGood`.
2. `swP1LinkB_local_hseam_open_and_inter_of_inwardCollar`: per-crossing local adapter
   discharging BOTH `htor_inter_ownFinger` and `hseam_open` in the exact `SwMultiGlue_02`
   signature from `SwRSplice_01B.swRSplice_glue_annulus_onto_thinDonor_torusMap`.
3. `swP1LinkB_fin_twoFlank_handles_to_grope1`: 1-call `Fin g` (`1 ≤ g`) donor-handle splice +
   `SwMultiGlue_02.swMultiGlue02_fin_twoFlank_stage_of_convexRealWall` + rebased `SwPosGenus_03`
   both-sides top caps → literal `SmoothModelGrope4D (extra05E_sub25_parBdry x) 1` carrying
   `Sub24V3BStageClearAt H.stage (1/2) (v6StepDKbB Qv)` & `CdxAstraV3BStagePaths H.stage (v6StepDKbB Qv)`.
4. `swP1LinkB_halfBranch_of_fin_twoFlank_handles`: direct `CdxSolUltraHalfBranch` packager
   feeding `CdxSolUltra_03G.cdxSolUltra_controlledInvariant_of_positiveBranches` → `hP1A_v3`.

Strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Exact Boundary Rebase & Local `SwMultiGlue_02` Seam-Open Adapter -/

section LocalAdapter

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swP1LinkB_framedDiskBoundary_ext {K' : Set M} {b₁ b₂ : FramedDiskBoundary M K'}
    (h : ∀ q : attachingRegion, b₁.map q = b₂.map q) : b₁ = b₂ := by
  cases b₁; cases b₂; congr; exact funext h

def swP1LinkB_rebaseCap {K' : Set M} {b₁ b₂ : FramedDiskBoundary M K'}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) : SmoothCap4D b₂ := h ▸ C

lemma swP1LinkB_rebaseCap_framing {K' : Set M} {b₁ b₂ : FramedDiskBoundary M K'}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (swP1LinkB_rebaseCap h C).disc.framing = C.disc.framing := by cases h; rfl

lemma swP1LinkB_rebaseCap_doublePoints {K' : Set M} {b₁ b₂ : FramedDiskBoundary M K'}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (swP1LinkB_rebaseCap h C).disc.doublePoints = C.disc.doublePoints := by cases h; rfl

lemma swP1LinkB_rebaseCap_topCapGood [SecondCountableTopology M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (h : b₁ = b₂) {C : SmoothCap4D b₁}
    (hC : CdxUltra25TopCapGood (sep := sep) C) :
    CdxUltra25TopCapGood (sep := sep) (swP1LinkB_rebaseCap h C) := by
  cases h; exact hC

/-- Per-crossing local adapter discharging BOTH `htor_inter_ownFinger` and `hseam_open` in the
exact signature of `SwMultiGlue_02` from the inward collar output of compiled
`SwRSplice_01B.swRSplice_glue_annulus_onto_thinDonor_torusMap`. -/
theorem swP1LinkB_local_hseam_open_and_inter_of_inwardCollar
    {N g : ℕ} {u : Fin N → Euc 2} {r_in : Fin N → ℝ}
    {owner : Fin g → Fin N} {p : Fin g → Euc 2} {δ : Fin g → ℝ}
    (hδ0 : ∀ l, 0 < δ l)
    (hP_in : ∀ l, closedBall (p l) (δ l) ⊆ ball (u (owner l)) (r_in (owner l)))
    (hP_local_disj : ∀ j₁ j₂, j₁ ≠ j₂ → owner j₁ = owner j₂ →
      Disjoint (closedBall (p j₁) (δ j₁)) (closedBall (p j₂) (δ j₂)))
    (hu_in1 : ∀ i, ball (u i) (r_in i) ⊆ ball (0 : Euc 2) 1)
    (j : Fin g) (b_q : Bool) {F_step : Euc4 → M} (A : Cdx25B2RegularAnnulus M)
    (hStart : ∀ q : attachingRegion,
      A.F (handleToEuc4 q.1) =
        F_step (handleToEuc4 (⟨p j + δ j • (q.1.1 : Euc 2), by
          have hm : p j + δ j • (q.1.1 : Euc 2) ∈ closedBall (p j) (δ j) := by
            rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
          exact ball_subset_closedBall (hu_in1 _ (hP_in j hm))⟩, q.1.2)))
    (hIn_ext : ∃ ε_b : ℝ, 0 < ε_b ∧
      ∀ z : Euc4, 1 - ε_b < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
        ‖(euc4ToEuc2Prod z).2‖ < 1 →
        z ∈ A.U ∧
        A.F z ∈ F_step '' (handleToEuc4 ''
          (handleInterior ∩ {q' : StandardHandle |
            ‖(q'.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
            ∀ l, owner l = owner j → δ l < ‖(q'.1 : Euc 2) - p l‖})))
    {torusMap : Euc4 → M} {torusOpenDom : Set Euc4}
    (htor_open : IsOpen torusOpenDom)
    (htor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom)
    (htor_bij : ∀ z ∈ torusOpenDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z))
    (hseam_glue : ∀ q : attachingRegion,
      A.F (handleToEuc4 q.1) =
        torusMap (torusThickMap
          (SwarmV5.swarmNeckSeamParam b_q ⟨q.1.1.1, q.2⟩).1.1.1
          (SwarmV5.swarmNeckSeamParam b_q ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1))
    {ε_in : ℝ} (hεin0 : 0 < ε_in) (hεin64 : ε_in ≤ 1 / 64)
    (hCollar : ∀ q v : Euc 2, 1 / 4 - ε_in < ‖q‖ → ‖q‖ < 1 / 4 + ε_in → ‖v‖ < 1 →
      euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v) ∈ A.U →
      torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusOpenDom ∧
      torusMap (torusChordMap (euc2ProdToEuc4 (q, v))) =
        A.F (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v)))
    (hNonBdry_disj : Disjoint
      (F_step '' (handleToEuc4 '' {q : StandardHandle |
        ‖(q.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
        ∀ l, owner l = owner j → δ l ≤ ‖(q.1 : Euc 2) - p l‖}))
      (torusMap '' (modelPuncturedTorus4D \
        (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
          torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}))) :
    ((F_step '' (handleToEuc4 '' {q : StandardHandle |
        ‖(q.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
        ∀ l, owner l = owner j → δ l ≤ ‖(q.1 : Euc 2) - p l‖})) ∩
      (torusMap '' modelPuncturedTorus4D) =
      F_step '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - p j‖ = δ j})) ∧
    (∀ q : StandardHandle, ‖(q.1 : Euc 2) - p j‖ = δ j → (q.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F_step (handleToEuc4 q) ∈ W ∧
        W ⊆ F_step '' (handleToEuc4 '' (handleInterior ∩
              {q' : StandardHandle | ‖(q'.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
                ∀ l, owner l = owner j → δ l < ‖(q'.1 : Euc 2) - p l‖})) ∪
            (torusMap '' modelPuncturedTorus4DInt) ∪
            F_step '' (handleToEuc4 ''
              ({q' : StandardHandle | ‖(q'.1 : Euc 2) - p j‖ = δ j} ∩
               {q' : StandardHandle | (q'.2 : Euc 2) ∈ OpenD2}))) := by
  classical
  have hRim_sub : F_step '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - p j‖ = δ j}) ⊆
      F_step '' (handleToEuc4 '' {q : StandardHandle |
        ‖(q.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
        ∀ l, owner l = owner j → δ l ≤ ‖(q.1 : Euc 2) - p l‖}) := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨handleToEuc4 q, ⟨q, ⟨mem_ball_iff_norm.mp (hP_in j (mem_closedBall_iff_norm.mpr hq.le)),
      fun l hown => ?_⟩, rfl⟩, rfl⟩
    by_cases hlj : l = j
    · subst hlj; exact hq.ge
    · by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp (hP_local_disj l j hlj hown)
        (mem_closedBall_iff_norm.mpr hlt.le) (mem_closedBall_iff_norm.mpr hq.le)
  constructor
  · refine subset_antisymm ?_ (subset_inter hRim_sub ?_)
    · rintro y ⟨hyF, ⟨z, hz, rfl⟩⟩
      by_cases hbd : z ∈ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
          torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}
      · rcases hbd with ⟨⟨θ, φ, v⟩, hbdry, rfl⟩
        let s : BoundaryS1 := (SwarmV5.swarmNeckSeamParam b_q).symm ⟨(θ, φ), hbdry⟩
        let p_att : attachingRegion :=
          ⟨(⟨s.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s.2).le⟩, v), s.2⟩
        have hsp := (SwarmV5.swarmNeckSeamParam b_q).apply_symm_apply ⟨(θ, φ), hbdry⟩
        have h1 : (SwarmV5.swarmNeckSeamParam b_q ⟨p_att.1.1.1, p_att.2⟩).1.1.1 = θ.1 :=
          congrArg (fun x : torusPuncturedBdry => x.1.1.1) hsp
        have h2 : (SwarmV5.swarmNeckSeamParam b_q ⟨p_att.1.1.1, p_att.2⟩).1.2.1 = φ.1 :=
          congrArg (fun x : torusPuncturedBdry => x.1.2.1) hsp
        have hgl := (hseam_glue p_att).symm.trans (hStart p_att)
        rw [h1, h2] at hgl
        have hm : p j + δ j • p_att.1.1.1 ∈ closedBall (p j) (δ j) := by
          rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
        refine ⟨_, ⟨⟨⟨p j + δ j • p_att.1.1.1, ball_subset_closedBall (hu_in1 _ (hP_in j hm))⟩,
          p_att.1.2⟩, ?_, rfl⟩, hgl.symm⟩
        change ‖p j + δ j • p_att.1.1.1 - p j‖ = δ j
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 j).le,
          mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
      · exact (Set.disjoint_left.mp hNonBdry_disj hyF ⟨z, ⟨hz, hbd⟩, rfl⟩).elim
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      let s : Euc 2 := (δ j)⁻¹ • (q.1.1 - p j)
      have hs : ‖s‖ = 1 := by
        dsimp only [s]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hδ0 j)).le, hq,
          inv_mul_cancel₀ (hδ0 j).ne']
      let p_att : attachingRegion :=
        ⟨(⟨s, mem_closedBall_zero_iff.mpr hs.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hs⟩
      have hp_eq : p j + δ j • s = q.1.1 := by
        dsimp only [s]; rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
      have hgl := (hStart p_att).symm.trans (hseam_glue p_att)
      have hm : p j + δ j • p_att.1.1.1 ∈ closedBall (p j) (δ j) := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
      have hqeq : (⟨p j + δ j • p_att.1.1.1, ball_subset_closedBall (hu_in1 _ (hP_in j hm))⟩,
          p_att.1.2) = q := Prod.ext (Subtype.ext hp_eq) rfl
      rw [hqeq] at hgl
      let sp := SwarmV5.swarmNeckSeamParam b_q ⟨p_att.1.1.1, p_att.2⟩
      exact ⟨torusThickMap sp.1.1.1 sp.1.2.1 q.2.1, ⟨(sp.1, q.2), ⟨sp.2.ge, trivial⟩, rfl⟩, hgl.symm⟩
  · intro q hq_r hq_v
    obtain ⟨ε_b, hεb0, hExt⟩ := hIn_ext
    let s₀ : Euc 2 := (δ j)⁻¹ • ((q.1 : Euc 2) - p j)
    have hs₀ : ‖s₀‖ = 1 := by
      dsimp only [s₀]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hδ0 j)).le, hq_r,
        inv_mul_cancel₀ (hδ0 j).ne']
    let q₀ : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q s₀
    have hq₀ : ‖q₀‖ = 1 / 4 := by
      dsimp only [q₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm, hs₀, mul_one]
    have hv₀ : ‖(q.2 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hq_v
    let z₀ : Euc4 := torusChordMap (euc2ProdToEuc4 (q₀, q.2.1))
    let p_att : attachingRegion :=
      ⟨(⟨s₀, mem_closedBall_zero_iff.mpr hs₀.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hs₀⟩
    have hvec0 : euc2ProdToEuc4 (((2 * ‖q₀‖ + 1 / 2) * ‖q₀‖⁻¹) • tgReflX2D b_q q₀, q.2.1) =
        handleToEuc4 p_att.1 := by
      rw [hq₀]; dsimp only [q₀]; rw [map_smul, tgReflX2D_invol, smul_smul]; norm_num only; rw [one_smul]; rfl
    have hA_mem0 : handleToEuc4 p_att.1 ∈ A.U := A.hSub (by
      have := cdx25B2_param_mem (s := 1) le_rfl (by norm_num) p_att; simpa [handleToEuc4] using this)
    have hcol0 := hCollar q₀ q.2.1 (by linarith [hq₀]) (by linarith [hq₀]) hv₀ (hvec0.symm ▸ hA_mem0)
    have hp_eq : p j + δ j • s₀ = q.1.1 := by
      dsimp only [s₀]; rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
    have hz₀_eq : torusMap z₀ = F_step (handleToEuc4 q) := by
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
    have hz₀_cd := SwarmV5.torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q₀, q.2.1))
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
          (htor_cd.contMDiffAt (htor_open.mem_nhds hcol0.1)))
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (ch ∘ torusMap) z₀)
      (LinearMap.ker_eq_bot.mpr (htor_bij z₀ hcol0.1).1)
      (LinearMap.range_eq_top.mpr (htor_bij z₀ hcol0.1).2)
    have hstr : HasStrictFDerivAt (ch ∘ torusMap) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      htf_cd.hasStrictFDerivAt (by simp)
    let loc := hstr.toOpenPartialHomeomorph (ch ∘ torusMap)
    have hsrc : z₀ ∈ loc.source := hstr.mem_toOpenPartialHomeomorph_source
    have hVz_open : IsOpen (U_col ∩ torusOpenDom ∩ torusMap ⁻¹' ch.source ∩ loc.source) :=
      ((htor_cd.continuousOn.mono inter_subset_right).isOpen_inter_preimage
        (hUcol_open.inter htor_open) ch.open_source).inter loc.open_source
    let W : Set M := ch.source ∩ ch ⁻¹' (loc.target ∩ loc.symm ⁻¹'
      (U_col ∩ torusOpenDom ∩ torusMap ⁻¹' ch.source ∩ loc.source))
    refine ⟨W, ch.continuousOn.isOpen_inter_preimage ch.open_source
      (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hVz_open), ?_, ?_⟩
    · rw [← hz₀_eq]
      refine ⟨mem_chart_source Euc4 _, loc.map_source hsrc, ?_⟩
      change loc.symm (loc z₀) ∈ U_col ∩ torusOpenDom ∩ torusMap ⁻¹' ch.source ∩ loc.source
      rw [loc.left_inv hsrc]
      exact ⟨⟨⟨hz₀_Ucol, hcol0.1⟩, mem_chart_source Euc4 _⟩, hsrc⟩
    · intro y hy
      set z := loc.symm (ch y)
      have hzU : z ∈ U_col := hy.2.2.1.1.1
      have hy_eq : y = torusMap z := (ch.injOn hy.2.2.1.2 hy.1 (loc.right_inv hy.2.1)).symm
      rw [hy_eq]
      set q' := (euc4ToEuc2Prod (SwarmV5.torusChordInv z)).1
      set v' := (euc4ToEuc2Prod (SwarmV5.torusChordInv z)).2
      have hq_lo : 1 / 4 - ε_q < ‖q'‖ := hzU.2.1
      have hq_hi : ‖q'‖ < 1 / 4 + ε_q := hzU.2.2.1
      have hv_lt : ‖v'‖ < 1 := hzU.2.2.2
      have hz_rec : z = torusChordMap (euc2ProdToEuc4 (q', v')) := by
        dsimp only [q', v']; rw [euc2ProdToEuc4_euc4ToEuc2Prod, SwarmV5.torusChordMap_torusChordInv hzU.1]
      have hεq_in : ε_q ≤ ε_in := min_le_left _ _
      have hεq_b : ε_q ≤ ε_b / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hεq_64 : ε_q ≤ 1 / 64 := (min_le_right _ _).trans (min_le_right _ _)
      have hq_pos : 0 < ‖q'‖ := by linarith
      let wA : Euc4 := euc2ProdToEuc4 (((2 * ‖q'‖ + 1 / 2) * ‖q'‖⁻¹) • tgReflX2D b_q q', v')
      have hwA_norm : ‖(euc4ToEuc2Prod wA).1‖ = 2 * ‖q'‖ + 1 / 2 := by
        dsimp only [wA]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hq_pos.le)),
          tgReflX2D_norm, mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one]
      rcases lt_trichotomy (1 / 4 : ℝ) ‖q'‖ with hgt | heq | hlt
      · left; right
        have hq0 : |q' 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 0).trans_lt (by linarith)).le
        have hq1 : |q' 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 1).trans_lt (by linarith)).le
        refine ⟨z, ?_, rfl⟩
        rw [hz_rec, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨((⟨chordS1 (q' 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
            ⟨chordS1 (q' 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
            ⟨v', mem_closedBall_zero_iff.mpr hv_lt.le⟩), ⟨?_, mem_ball_zero_iff.mpr hv_lt⟩, rfl⟩
        change (1 / 16 : ℝ) < ‖chordS1 (q' 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q' 1) - torusBaseE0‖ ^ 2
        rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
        have hsq : q' 0 ^ 2 + q' 1 ^ 2 = ‖q'‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        rw [hsq]; nlinarith
      · right
        let s : Euc 2 := (4 : ℝ) • tgReflX2D b_q q'
        have hs : ‖s‖ = 1 := by
          dsimp only [s]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm, ← heq]; norm_num
        let pa : attachingRegion :=
          ⟨(⟨s, mem_closedBall_zero_iff.mpr hs.le⟩, ⟨v', mem_closedBall_zero_iff.mpr hv_lt.le⟩),
           mem_sphere_zero_iff_norm.mpr hs⟩
        have hwA_eq : wA = handleToEuc4 pa.1 := by
          dsimp only [wA, pa, s]; rw [← heq]; congr 1; exact Prod.ext (by congr 1; norm_num) rfl
        have hwA_U : wA ∈ A.U := hwA_eq ▸ A.hSub (by
          have := cdx25B2_param_mem (s := 1) le_rfl (by norm_num) pa; simpa [handleToEuc4] using this)
        rw [hz_rec, (hCollar q' v' (by linarith) (by linarith) hv_lt hwA_U).2]
        change A.F wA ∈ _
        rw [hwA_eq, hStart pa]
        have hm : p j + δ j • s ∈ closedBall (p j) (δ j) := by
          rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hδ0 j).le, hs, mul_one]
        refine ⟨_, ⟨⟨⟨p j + δ j • s, ball_subset_closedBall (hu_in1 _ (hP_in j hm))⟩,
          ⟨v', mem_closedBall_zero_iff.mpr hv_lt.le⟩⟩, ⟨?_, mem_ball_zero_iff.mpr hv_lt⟩, rfl⟩, rfl⟩
        change ‖p j + δ j • s - p j‖ = δ j
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 j).le, hs, mul_one]
      · left; left
        have hext := hExt wA (by rw [hwA_norm]; linarith) (by rw [hwA_norm]; linarith)
          (by simpa [wA, euc4ToEuc2Prod_euc2ProdToEuc4] using hv_lt)
        rw [hz_rec, (hCollar q' v' (by linarith) (by linarith) hv_lt hext.1).2]
        exact hext.2

end LocalAdapter

/-! ## Section 2: 1-Call `Fin g` Donor Splice + `SwMultiGlue_02` + Rebased Top Caps → `CdxSolUltraHalfBranch` -/

section BranchClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- **1-Call `Fin g` Two-Flank Donor-Handle Splice + `SwMultiGlue_02` + Rebased Top Caps**:
Combines `SwRSplice_01B` + `swP1LinkB_local_hseam_open_and_inter_of_inwardCollar` +
`SwMultiGlue_02.swMultiGlue02_fin_twoFlank_stage_of_convexRealWall` + rebased `SwPosGenus_03`
both-sides top caps into a literal `H : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1`
carrying BOTH `Sub24V3BStageClearAt H.stage (1/2) (v6StepDKbB Qv)` AND
`CdxAstraV3BStagePaths H.stage (v6StepDKbB Qv)`, with exact body & open-cap decomposition and
automatic `extra05E_r1BodyRadius` / `swarmGuidePieceRadius` control diameters! -/
theorem swP1LinkB_fin_twoFlank_handles_to_grope1
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C₀ : SmoothCap4D (extra05E_sub25_parBdry x))
    {N g : ℕ} (hg : 1 ≤ g)
    (u : Fin N → Euc 2) (r_in r_b : Fin N → ℝ)
    (hr_lt : ∀ i, r_in i < r_b i)
    (hBall_half : ∀ i, closedBall (u i) (r_b i) ⊆ ball (0 : Euc 2) (1 / 2))
    (hU_disj : Pairwise fun i₁ i₂ => Disjoint (closedBall (u i₁) (r_b i₁)) (closedBall (u i₂) (r_b i₂)))
    (W_step : Fin N → CInfFramedDisc (extra05E_sub25_parBdry x))
    (hStep_bij : ∀ i (q : StandardHandle), Bijective
      (fderiv ℝ (chartAt Euc4 ((W_step i).extMap (handleToEuc4 q)) ∘ (W_step i).extMap) (handleToEuc4 q)))
    (hStep_eq : ∀ i (z : Euc4), r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖ →
      ‖(euc4ToEuc2Prod z).1 - u i‖ < r_b i → (W_step i).extMap z = C₀.disc.extMap z)
    (hStep_open_bdy : ∀ i, Disjoint
      ((W_step i).framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ ball (u i) (r_in i)})
      (Set.range (extra05E_sub25_parBdry x).map))
    (w : Fin N → Euc 2) (R_w : Fin N → ℝ)
    (hW_in : ∀ i, closedBall (w i) (R_w i) ⊆ ball (u i) (r_in i))
    (owner : Fin g → Fin N)
    (p : Fin g → Euc 2) (δ R_p : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hδ_lt : ∀ j, δ j < R_p j)
    (hP_in : ∀ j, closedBall (p j) (R_p j) ⊆ ball (u (owner j)) (r_in (owner j)))
    (hP_local_disj : ∀ j₁ j₂, j₁ ≠ j₂ → owner j₁ = owner j₂ →
      Disjoint (closedBall (p j₁) (R_p j₁)) (closedBall (p j₂) (R_p j₂)))
    (hPW_local_disj : ∀ j, Disjoint (closedBall (p j) (R_p j)) (closedBall (w (owner j)) (R_w (owner j))))
    (hOld_inj : InjOn C₀.disc.extMap (handleToEuc4 '' {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖}))
    (hStep_inj : ∀ i, InjOn (W_step i).extMap
      (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
    (hStep_off_old : ∀ i, Disjoint
      ((W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
      (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k, r_in k ≤ ‖(q.1 : Euc 2) - u k‖})))
    (hStep_pw : Pairwise fun i₁ i₂ => Disjoint
      ((W_step i₁).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i₁‖ < r_in i₁ ∧
        ∀ j, owner j = i₁ → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
      ((W_step i₂).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i₂‖ < r_in i₂ ∧
        ∀ j, owner j = i₂ → δ j ≤ ‖(q.1 : Euc 2) - p j‖})))
    (hW₀_bB : ∀ (z : Euc 2) (v : ClosedD2), ‖z‖ < 1 → C₀.disc.extMap (euc2ProdToEuc4 (z, v.1)) ∉ v6StepDKbB Qv)
    (hStep_bB_out : ∀ i (z : Euc 2) (v : ClosedD2), ‖z‖ < 1 → z ∉ ball (w i) (R_w i) →
      (W_step i).extMap (euc2ProdToEuc4 (z, v.1)) ∉ v6StepDKbB Qv)
    (l_of : Fin N → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin N → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (ru_of w_of : Fin N → Euc 2 → ℝ)
    (hru_pos : ∀ i z, z ∈ ball (w i) (R_w i) → 0 < ru_of i z)
    (hru_le : ∀ i z, z ∈ ball (w i) (R_w i) → ru_of i z ≤ 3 / 2)
    (hw_le : ∀ i z, z ∈ ball (w i) (R_w i) → |w_of i z| ≤ 2)
    (hPatch_realChart : ∀ i z, z ∈ ball (w i) (R_w i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
      (W_step i).extMap (euc2ProdToEuc4 (z, v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i z, w_of i z, n.1 0, n.1 1]))
    (hConvex : ∀ i, Convex ℝ
      {z ∈ ball (w i) (R_w i) | ru_of i z = 1 ∧ w_of i z ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1})
    -- Two-bank donors, top caps & regular connector annuli:
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (assign : Fin g → Bool × S2BPuncIdx Sel)
    (hAssign_inj : Function.Injective assign)
    (hR_pw : Pairwise (Disjoint on fun a : Bool × S2BPuncIdx Sel =>
      ((R a.1).torus a.2).torusMap '' swarmFullThickTorus4D))
    (CA_ext : ∀ j : Fin g, SmoothCap4D (sub25BInj_thinDonorBoundary ((R (assign j).1).torus (assign j).2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ j : Fin g, SmoothCap4D (sub25BInj_thinDonorBoundary ((R (assign j).1).torus (assign j).2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA_ext j))
    (hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB_ext j))
    (hCA_fin : ∀ j, (CA_ext j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB_ext j).disc.doublePoints.Finite)
    (b_q : Fin g → Bool) (A : Fin g → Cdx25B2RegularAnnulus M)
    (hA_start : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (handleToEuc4 q.1) =
        (W_step (owner j)).extMap (handleToEuc4 (⟨p j + δ j • (q.1.1 : Euc 2), by
          have hm : p j + δ j • (q.1.1 : Euc 2) ∈ closedBall (p j) (R_p j) :=
            closedBall_subset_closedBall (hδ_lt j).le (by
              rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one])
          have hsub : ball (u (owner j)) (r_in (owner j)) ⊆ ball (0 : Euc 2) 1 :=
            (ball_subset_closedBall.trans (closedBall_subset_closedBall (hr_lt _).le)).trans
              ((hBall_half _).trans (ball_subset_ball (by norm_num)))
          exact ball_subset_closedBall (hsub (hP_in j hm))⟩, q.1.2)))
    (hA_in_ext : ∀ j : Fin g, ∃ ε_b : ℝ, 0 < ε_b ∧
      ∀ z : Euc4, 1 - ε_b < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
        ‖(euc4ToEuc2Prod z).2‖ < 1 →
        z ∈ (A j).U ∧
        (A j).F z ∈ (W_step (owner j)).extMap '' (handleToEuc4 ''
          (handleInterior ∩ {q' : StandardHandle |
            ‖(q'.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
            ∀ l, owner l = owner j → δ l < ‖(q'.1 : Euc 2) - p l‖})))
    (hA_out : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (assign j).1).torus (assign j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q j) q.1.1.1, q.1.2.1)))
    (hA_disj_ownD : ∀ j, Disjoint ((A j).F '' cdx25B_openAnnulus)
      ((((R (assign j).1).torus (assign j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hArm_pw : Pairwise (Disjoint on fun j : Fin g =>
      (A j).F '' cdx25B_annulus ∪
      (((R (assign j).1).torus (assign j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    {N_room Z_obs : Set M}
    (hN_open : IsOpen N_room)
    (hN_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill) N_room)
    (hZ_cl : IsClosed Z_obs)
    (hBase_sub_N :
      C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖}) ∪
      (⋃ i : Fin N, (W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle |
        ‖(q.1 : Euc 2) - u i‖ < r_in i ∧ ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖})) ⊆ N_room)
    (hArm_sub_N : ∀ j, (A j).F '' cdx25B_annulus ∪
      (((R (assign j).1).torus (assign j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆ N_room)
    (hA_clear_Z : ∀ j, Disjoint ((A j).F '' cdx25B_annulus)
      (v0AllCapBdy Qv ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_obs))
    (hD_clear_Z : ∀ j, Disjoint
      ((((R (assign j).1).torus (assign j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_obs))
    (hA_off_old : ∀ j, Disjoint ((A j).F '' cdx25B_annulus)
      (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k, r_in k ≤ ‖(q.1 : Euc 2) - u k‖})))
    (hA_off_otherFinger : ∀ j i, i ≠ owner j → Disjoint ((A j).F '' cdx25B_annulus)
      ((W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ l, owner l = i → δ l ≤ ‖(q.1 : Euc 2) - p l‖})))
    (hA_gt1_off_ownFinger : ∀ j, Disjoint ((A j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
      ((W_step (owner j)).extMap '' (handleToEuc4 '' {q : StandardHandle |
        ‖(q.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
        ∀ l, owner l = owner j → δ l ≤ ‖(q.1 : Euc 2) - p l‖})))
    (hD_off_base : ∀ j, Disjoint
      ((((R (assign j).1).torus (assign j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
      (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k, r_in k ≤ ‖(q.1 : Euc 2) - u k‖}) ∪
        ⋃ i : Fin N, (W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle |
          ‖(q.1 : Euc 2) - u i‖ < r_in i ∧ ∀ l, owner l = i → δ l ≤ ‖(q.1 : Euc 2) - p l‖})))
    (hTop_disj_base : ∀ j, Disjoint
      ((CA_ext j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} ∪
       (CB_ext j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k, r_in k ≤ ‖(q.1 : Euc 2) - u k‖}) ∪
        ⋃ i : Fin N, (W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle |
          ‖(q.1 : Euc 2) - u i‖ < r_in i ∧ ∀ l, owner l = i → δ l ≤ ‖(q.1 : Euc 2) - p l‖})))
    (hTop_disj_arm : ∀ j l, Disjoint
      ((CA_ext j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} ∪
       (CB_ext j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((A l).F '' cdx25B_annulus ∪
        (((R (assign l).1).torus (assign l).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) :
    let OldBase := C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖})
    let Finger (i : Fin N) := (W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle |
      ‖(q.1 : Euc 2) - u i‖ < r_in i ∧ ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖})
    let OpenTop := (⋃ j : Fin g, (CA_ext j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ∪
      (⋃ j : Fin g, (CB_ext j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
    ∃ H : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1,
      Sub24V3BStageClearAt H.stage (1 / 2) (v6StepDKbB Qv) ∧
      CdxAstraV3BStagePaths H.stage (v6StepDKbB Qv) ∧
      H.bodyCarrier ⊆ N_room ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) H.bodyCarrier ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (H.bodyCarrier ∪ H.openCapsCarrier) ∧
      (Disjoint (OldBase ∪ ⋃ i, Finger i) Z_obs → Disjoint H.bodyCarrier Z_obs) ∧
      H.bodyCarrier ⊆ OldBase ∪ (⋃ i, Finger i) ∪
        (⋃ j : Fin g, (A j).F '' cdx25B_annulus ∪ (N_room ∩ Z_obsᶜ) ∪
          (((R (assign j).1).torus (assign j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) ∧
      H.openCapsCarrier = OpenTop ∧
      (∀ i, (H.childA i).disc.doublePoints.Finite) ∧
      (∀ i, (H.childB i).disc.doublePoints.Finite) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (H.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (H.childB i)) := by
  classical
  intro OldBase Finger OpenTop
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let T_don (j : Fin g) := (R (assign j).1).torus (assign j).2
  let D_thin (j : Fin g) : Set M :=
    ((T_don j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  let K_arm (j : Fin g) : Set M := (A j).F '' cdx25B_annulus ∪ D_thin j
  have hD_sub_full (j : Fin g) : D_thin j ⊆ (T_don j).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  have hD_cl (j : Fin g) : IsClosed (D_thin j) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((T_don j).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        (fun _ hz => (T_don j).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))).isClosed
  have hKarm_cl (j : Fin g) : IsClosed (K_arm j) :=
    ((cdx25B_regular_annulus_compact (A j)).isClosed).union (hD_cl j)
  have hKarm_ne (j : Fin g) : (K_arm j).Nonempty :=
    ⟨(A j).F (handleToEuc4 extra05E_baseAttPt.1), Or.inl ⟨handleToEuc4 extra05E_baseAttPt.1, by
      have := cdx25B2_param_mem (s := 1) le_rfl (by norm_num) extra05E_baseAttPt
      simpa [handleToEuc4] using this, rfl⟩⟩
  have hKarm_lf : LocallyFinite K_arm := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  obtain ⟨U_arm, hUarm_open, hUarm_sub, hUarm_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost K_arm hKarm_lf hKarm_cl hKarm_ne hArm_pw
  -- Closed base-union `BaseCl = OldBase ∪ ⋃ i, Finger_cl i` satisfies `BaseCl ⊆ OldBase ∪ ⋃ i, Finger i`!
  let OldH : Set StandardHandle := {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖}
  have hOld_cl : IsClosed OldBase := by
    have hEq : OldH = ⋂ i : Fin N, {q : StandardHandle | r_in i ≤ ‖(q.1 : Euc 2) - u i‖} := by
      ext q; simp [OldH]
    have hcl : IsClosed OldH := hEq ▸ isClosed_iInter fun i =>
      isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
    exact ((hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image C₀.disc.contMDiff_extMap.continuous).isClosed
  let FingerCl (i : Fin N) : Set M :=
    (W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle |
      ‖(q.1 : Euc 2) - u i‖ ≤ r_in i ∧ ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖})
  have hF_sub_cl (i : Fin N) : Finger i ⊆ FingerCl i :=
    Set.image_mono (Set.image_mono fun _ h => ⟨h.1.le, h.2⟩)
  have hFcl_cl (i : Fin N) : IsClosed (FingerCl i) := by
    have hEq : {q : StandardHandle |
        ‖(q.1 : Euc 2) - u i‖ ≤ r_in i ∧ ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖} =
        {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ ≤ r_in i} ∩
          ⋂ (j : Fin g) (_ : owner j = i), {q : StandardHandle | δ j ≤ ‖(q.1 : Euc 2) - p j‖} := by
      ext q; simp
    have hcl : IsClosed {q : StandardHandle |
        ‖(q.1 : Euc 2) - u i‖ ≤ r_in i ∧ ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖} :=
      hEq ▸ (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const).inter
        (isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact ((hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image (W_step i).contMDiff_extMap.continuous).isClosed
  have hFcl_sub (i : Fin N) : FingerCl i ⊆ OldBase ∪ Finger i := by
    rintro _ ⟨_, ⟨q, ⟨hle, hq⟩, rfl⟩, rfl⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inr ⟨handleToEuc4 q, ⟨q, ⟨hlt, hq⟩, rfl⟩, rfl⟩
    · left
      have hEq : (W_step i).extMap (handleToEuc4 q) = C₀.disc.extMap (handleToEuc4 q) :=
        hStep_eq i _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using heq.ge)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using heq.le.trans_lt (hr_lt i))
      rw [hEq]
      refine ⟨handleToEuc4 q, ⟨q, fun k => ?_, rfl⟩, rfl⟩
      by_cases hki : k = i
      · subst hki; exact heq.ge
      · by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp (hU_disj hki)
          (mem_closedBall_iff_norm.mpr (hlt.le.trans (hr_lt k).le))
          (mem_closedBall_iff_norm.mpr (heq.le.trans (hr_lt i).le))
  let BaseCl : Set M := OldBase ∪ ⋃ i, FingerCl i
  have hBaseCl_cl : IsClosed BaseCl := hOld_cl.union (isClosed_iUnion_of_finite hFcl_cl)
  have hBaseCl_sub : BaseCl ⊆ OldBase ∪ ⋃ i, Finger i :=
    union_subset subset_union_left (iUnion_subset fun i => (hFcl_sub i).trans
      (union_subset subset_union_left ((Set.subset_iUnion Finger i).trans subset_union_right)))
  let AllTopCl : Set M := ⋃ l : Fin g, Set.range (CA_ext l).disc.framing ∪ Set.range (CB_ext l).disc.framing
  have hAllTop_cl : IsClosed AllTopCl := isClosed_iUnion_of_finite fun l =>
    ((isCompact_range (CA_ext l).disc.framing.continuous).isClosed).union
      ((isCompact_range (CB_ext l).disc.framing.continuous).isClosed)
  -- Per-flank open seam room `V_seam j`:
  let V_seam (j : Fin g) : Set M :=
    N_room ∩ U_arm j ∩ (v0AllCapBdy Qv ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_obs ∪ BaseCl ∪ AllTopCl)ᶜ
  have hV_open (j : Fin g) : IsOpen (V_seam j) :=
    (hN_open.inter (hUarm_open j)).inter
      (((((v0AllCapBdy_isClosed Qv).union Qv.Q.S.isClosed_obstacleW).union hZ_cl).union
        hBaseCl_cl).union hAllTop_cl).isOpen_compl
  have hV_rim (j : Fin g) (q : attachingRegion) :
      (((T_don j).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_seam j := by
    have hq14 : ‖((1 / 4 : ℝ) • q.1.1.1)‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hch_mod : torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ modelPuncturedTorus4D :=
      swRSplice_chord_mem_model (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
    have hD_mem : (((T_don j).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ D_thin j := ⟨_, hch_mod, rfl⟩
    have hFdon_inj : Set.InjOn ((T_don j).torusMap ∘ torusNormalScale (1 / 2)) modelPuncturedTorus4D :=
      fun x hx y hy hEq => torusNormalScale_injOn (by norm_num) (by norm_num)
        (modelPuncturedTorus4D_subset_openDom hx) (modelPuncturedTorus4D_subset_openDom hy)
        ((T_don j).htor_inj_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hx))
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hy)) hEq)
    have hcd := SwarmV5.torusChordInv_torusChordMap (w := euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp q.1.2.2])
    have hnsq := SwarmV5.torusChordInv_fst_norm_sq hcd.1
    rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4, hq14] at hnsq
    refine ⟨⟨hArm_sub_N j (Or.inr hD_mem), hUarm_sub j (Or.inr hD_mem)⟩, ?_⟩
    rintro ((((hw | hk) | hz) | hb) | htop)
    · exact Set.disjoint_left.mp ((R (assign j).1).properties.2.2.2.2.1 (assign j).2) hD_mem hw
    · exact Set.disjoint_left.mp (hD_clear_Z j) hD_mem (Or.inl hk)
    · exact Set.disjoint_left.mp (hD_clear_Z j) hD_mem (Or.inr hz)
    · exact Set.disjoint_left.mp (hD_off_base j) hD_mem (hBaseCl_sub hb)
    · rcases Set.mem_iUnion.mp htop with ⟨l, ⟨p', hp'⟩ | ⟨p', hp'⟩⟩
      · by_cases ho : (p'.1 : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hTop_disj_arm l j) (Or.inl ⟨p', ho, hp'⟩) (Or.inr hD_mem)
        · have hpn : ‖(p'.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p'.1.2)
            (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
          let qa : attachingRegion := ⟨p', mem_sphere_zero_iff_norm.mpr hpn⟩
          have hb := ((CA_ext l).disc.agrees_boundary qa).symm.trans hp'
          by_cases hlj : l = j
          · subst hlj
            have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.1 qa).1 hch_mod hb
            have hgt := (SwarmV5.torusBasisA_dist_sq_gt_half qa).2; rw [hEq] at hgt; linarith
          · exact Set.disjoint_left.mp (hR_pw (hAssign_inj.ne hlj))
              (hD_sub_full l ⟨torusBasisAMap qa, (torusBasis_mem_and_not_bdry.1 qa).1, rfl⟩)
              (by
                have hmem : ((T_don l).torusMap ∘ torusNormalScale (1 / 2)) (torusBasisAMap qa) ∈ D_thin j := by
                  change (sub25BInj_thinDonorBoundary (T_don l) (by norm_num) (by norm_num) false).map qa ∈ D_thin j
                  rw [hb]; exact hD_mem
                exact hD_sub_full j hmem)
      · by_cases ho : (p'.1 : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hTop_disj_arm l j) (Or.inr ⟨p', ho, hp'⟩) (Or.inr hD_mem)
        · have hpn : ‖(p'.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p'.1.2)
            (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
          let qb : attachingRegion := ⟨p', mem_sphere_zero_iff_norm.mpr hpn⟩
          have hb := ((CB_ext l).disc.agrees_boundary qb).symm.trans hp'
          by_cases hlj : l = j
          · subst hlj
            have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.2 qb).1 hch_mod hb
            have hgt := (SwarmV5.torusBasisB_dist_sq_gt_half qb).2; rw [hEq] at hgt; linarith
          · exact Set.disjoint_left.mp (hR_pw (hAssign_inj.ne hlj))
              (hD_sub_full l ⟨torusBasisBMap qb, (torusBasis_mem_and_not_bdry.2 qb).1, rfl⟩)
              (by
                have hmem : ((T_don l).torusMap ∘ torusNormalScale (1 / 2)) (torusBasisBMap qb) ∈ D_thin j := by
                  change (sub25BInj_thinDonorBoundary (T_don l) (by norm_num) (by norm_num) true).map qb ∈ D_thin j
                  rw [hb]; exact hD_mem
                exact hD_sub_full j hmem)
  -- Splice all `g` handles in parallel using compiled `SwRSplice_01B`:
  have hSplice (j : Fin g) := swRSplice_glue_annulus_onto_thinDonor_torusMap (T_don j)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (b_q j) (A j) (hA_out j) (hA_disj_ownD j) (hV_open j) (hV_rim j)
  choose torusMap torusOpenDom hTor_open hTor_dom hTor_cd hTor_bij hTor_inj
    hTor_seam hTor_inward hTor_basA hTor_basB hTor_img hTor_nonBdry using hSplice
  have hTor_sub_U (j : Fin g) : torusMap j '' modelPuncturedTorus4D ⊆ U_arm j :=
    (hTor_img j).trans (union_subset (union_subset (subset_union_left.trans (hUarm_sub j))
      (fun _ h => h.1.2)) (subset_union_right.trans (hUarm_sub j)))
  have hTor_sub_N (j : Fin g) : torusMap j '' modelPuncturedTorus4D ⊆ N_room :=
    (hTor_img j).trans (union_subset (union_subset (subset_union_left.trans (hArm_sub_N j))
      (fun _ h => h.1.1)) (subset_union_right.trans (hArm_sub_N j)))
  have hTor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D) :=
    fun _ _ hne => (hUarm_pw hne).mono (hTor_sub_U _) (hTor_sub_U _)
  have hTor_K (j : Fin g) : Disjoint (torusMap j '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    ((((hA_clear_Z j).mono_right (subset_union_right.trans subset_union_left)).union_left
      (Set.disjoint_left.mpr fun _ hV hk => hV.2 (Or.inl (Or.inl (Or.inl (Or.inr hk)))))).union_left
      ((hD_clear_Z j).mono_right subset_union_left)).mono_left (hTor_img j)
  have hTor_clear_wall (j : Fin g) : Disjoint (torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv) :=
    ((((hA_clear_Z j).mono_right (subset_union_left.trans subset_union_left)).union_left
      (Set.disjoint_left.mpr fun _ hV hw => hV.2 (Or.inl (Or.inl (Or.inl (Or.inl hw)))))).union_left
      ((R (assign j).1).properties.2.2.2.2.1 (assign j).2)).mono
      (hTor_img j) swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy
  have hTor_Z (j : Fin g) : Disjoint (torusMap j '' modelPuncturedTorus4D) Z_obs :=
    ((((hA_clear_Z j).mono_right subset_union_right).union_left
      (Set.disjoint_left.mpr fun _ hV hz => hV.2 (Or.inl (Or.inl (Or.inr hz))))).union_left
      ((hD_clear_Z j).mono_right subset_union_right)).mono_left (hTor_img j)
  have hTor_off_old (j : Fin g) : Disjoint (torusMap j '' modelPuncturedTorus4D) OldBase :=
    (((hA_off_old j).union_left
      (Set.disjoint_left.mpr fun _ hV ho => hV.2 (Or.inl (Or.inr (Or.inl ho))))).union_left
      ((hD_off_base j).mono_right subset_union_left)).mono_left (hTor_img j)
  have hTor_off_otherFinger (j : Fin g) (i : Fin N) (hne : i ≠ owner j) :
      Disjoint (torusMap j '' modelPuncturedTorus4D) (Finger i) :=
    (((hA_off_otherFinger j i hne).union_left
      (Set.disjoint_left.mpr fun _ hV hf => hV.2 (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr
        (⟨i, hF_sub_cl i hf⟩ : ∃ k : Fin N, _ ∈ FingerCl k))))))).union_left
      ((hD_off_base j).mono_right ((Set.subset_iUnion Finger i).trans subset_union_right))).mono_left (hTor_img j)
  have hLocal (j : Fin g) :
      (Finger (owner j) ∩ (torusMap j '' modelPuncturedTorus4D) =
        (W_step (owner j)).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - p j‖ = δ j})) ∧
      (∀ q : StandardHandle, ‖(q.1 : Euc 2) - p j‖ = δ j → (q.2 : Euc 2) ∈ OpenD2 →
        ∃ W : Set M, IsOpen W ∧ (W_step (owner j)).extMap (handleToEuc4 q) ∈ W ∧
          W ⊆ (W_step (owner j)).extMap '' (handleToEuc4 '' (handleInterior ∩
                {q' : StandardHandle | ‖(q'.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
                  ∀ l, owner l = owner j → δ l < ‖(q'.1 : Euc 2) - p l‖})) ∪
              (torusMap j '' modelPuncturedTorus4DInt) ∪
              (W_step (owner j)).extMap '' (handleToEuc4 ''
                ({q' : StandardHandle | ‖(q'.1 : Euc 2) - p j‖ = δ j} ∩
                 {q' : StandardHandle | (q'.2 : Euc 2) ∈ OpenD2}))) := by
    obtain ⟨ε_in, hεin0, hεin64, hCol⟩ := hTor_inward j
    refine swP1LinkB_local_hseam_open_and_inter_of_inwardCollar hδ0
      (fun l => (closedBall_subset_closedBall (hδ_lt l).le).trans (hP_in l))
      (fun j₁ j₂ hne hown => (hP_local_disj j₁ j₂ hne hown).mono
        (closedBall_subset_closedBall (hδ_lt j₁).le) (closedBall_subset_closedBall (hδ_lt j₂).le))
      (fun i => (ball_subset_closedBall.trans (closedBall_subset_closedBall (hr_lt i).le)).trans
        ((hBall_half i).trans (ball_subset_ball (by norm_num))))
      j (b_q j) (A j) (hA_start j) (hA_in_ext j) (hTor_open j) (hTor_cd j) (hTor_bij j)
      (hTor_seam j) hεin0 hεin64 hCol ?_
    exact ((((hA_gt1_off_ownFinger j).union_left
      (Set.disjoint_left.mpr fun _ hV hf => hV.2 (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr
        (⟨owner j, hF_sub_cl (owner j) hf⟩ : ∃ k : Fin N, _ ∈ FingerCl k))))))).union_left
      ((hD_off_base j).mono_right ((Set.subset_iUnion Finger (owner j)).trans subset_union_right))).mono_left
      (hTor_nonBdry j)).symm
  -- Assemble `SmoothModelSurfaceStage4D` via compiled `SwMultiGlue_02`:
  obtain ⟨_, S, hG, _, hV3B_half, hPaths, hThick_eq, hBasA_eq, hBasB_eq⟩ :=
    swMultiGlue02_fin_twoFlank_stage_of_convexRealWall Qv hLift hCorner_pw C₀ hg
      u r_in r_b hr_lt hBall_half hU_disj W_step hStep_bij hStep_eq hStep_open_bdy
      w R_w hW_in owner p δ R_p hδ0 hδ_lt hP_in hP_local_disj hPW_local_disj
      hOld_inj hStep_inj hStep_off_old hStep_pw torusMap torusOpenDom
      hTor_open hTor_cd hTor_bij hTor_dom hTor_inj hTor_pw hTor_K
      (fun j => SwarmV5.swarmNeckSeamParam (b_q j))
      (fun j q => (hA_start j q).symm.trans (hTor_seam j q))
      hTor_off_old hTor_off_otherFinger
      (fun j => (hLocal j).1) (fun j => (hLocal j).2)
      hTor_clear_wall hW₀_bB hStep_bB_out l_of θ_of θ₀_of e_of hθ_of he_of
      ru_of w_of hru_pos hru_le hw_le hPatch_realChart hConvex
  -- Rebase `CA_ext`, `CB_ext` onto `S.toThickened.basisA`, `S.toThickened.basisB`:
  have hBdyA (j₂ : Fin S.toThickened.genus) :
      sub25BInj_thinDonorBoundary (T_don (j₂.cast hG)) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) false = S.toThickened.basisA j₂ :=
    swP1LinkB_framedDiskBoundary_ext fun q => by
      have h1 := hBasA_eq (j₂.cast hG) q
      have hcast : (j₂.cast hG).cast hG.symm = j₂ := Fin.ext rfl
      rw [hcast] at h1
      exact (hTor_basA (j₂.cast hG) q).symm.trans h1.symm
  have hBdyB (j₂ : Fin S.toThickened.genus) :
      sub25BInj_thinDonorBoundary (T_don (j₂.cast hG)) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) true = S.toThickened.basisB j₂ :=
    swP1LinkB_framedDiskBoundary_ext fun q => by
      have h1 := hBasB_eq (j₂.cast hG) q
      have hcast : (j₂.cast hG).cast hG.symm = j₂ := Fin.ext rfl
      rw [hcast] at h1
      exact (hTor_basB (j₂.cast hG) q).symm.trans h1.symm
  let CA : ∀ j₂ : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j₂) :=
    fun j₂ => swP1LinkB_rebaseCap (hBdyA j₂) (CA_ext (j₂.cast hG))
  let CB : ∀ j₂ : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j₂) :=
    fun j₂ => swP1LinkB_rebaseCap (hBdyB j₂) (CB_ext (j₂.cast hG))
  have hTop_disj_S (j : Fin g) : Disjoint
      ((CA_ext j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} ∪
       (CB_ext j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      S.toThickened.thickening := by
    rw [hThick_eq]
    refine (hTop_disj_base j).union_right (disjoint_iUnion_right.mpr fun l => ?_)
    refine ((((hTop_disj_arm j l).mono_right subset_union_left).union_right
      (Set.disjoint_right.mpr fun _ hV ht => hV.2 (Or.inr (Set.mem_iUnion.mpr
        (⟨j, by rcases ht with ⟨q, _, hq⟩ | ⟨q, _, hq⟩; exact Or.inl ⟨q, hq⟩; exact Or.inr ⟨q, hq⟩⟩ :
          ∃ k : Fin g, _ ∈ Set.range (CA_ext k).disc.framing ∪ Set.range (CB_ext k).disc.framing))))).union_right
      ((hTop_disj_arm j l).mono_right subset_union_right)).mono_right (hTor_img l)
  let H : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1 :=
    smoothModelGropeOne_of_basis_caps S CA CB
      (fun j₂ => by
        show Disjoint ((CA j₂).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) _
        rw [swP1LinkB_rebaseCap_framing]; exact (hTop_disj_S (j₂.cast hG)).mono_left subset_union_left)
      (fun j₂ => by
        show Disjoint ((CB j₂).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) _
        rw [swP1LinkB_rebaseCap_framing]; exact (hTop_disj_S (j₂.cast hG)).mono_left subset_union_right)
  have hBody_eq : H.bodyCarrier = S.toThickened.thickening := SwarmV5.swarmGuide_height1_bodyCarrier_eq H
  have hBody_sub_N : H.bodyCarrier ⊆ N_room := by
    rw [hBody_eq, hThick_eq]
    exact union_subset hBase_sub_N (iUnion_subset hTor_sub_N)
  have hBody_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill) H.bodyCarrier :=
    hN_small.mono hBody_sub_N
  have hGA (j₂ : Fin S.toThickened.genus) : CdxUltra25TopCapGood (sep := sep) (H.childA j₂) :=
    swP1LinkB_rebaseCap_topCapGood (hBdyA j₂) (hCA_good (j₂.cast hG))
  have hGB (j₂ : Fin S.toThickened.genus) : CdxUltra25TopCapGood (sep := sep) (H.childB j₂) :=
    swP1LinkB_rebaseCap_topCapGood (hBdyB j₂) (hCB_good (j₂.cast hG))
  have hFull_small : HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
      (H.bodyCarrier ∪ H.openCapsCarrier) := by
    let C_top : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → Set M :=
      Sum.elim (fun j₂ => Set.range (CA j₂).disc.framing) (fun j₂ => Set.range (CB j₂).disc.framing)
    have hCd : ∀ i, HasControlDiameter r (extra05_r1CapRadius η_fill) (C_top i) := by
      rintro (j₂ | j₂); exact (hGA j₂).1; exact (hGB j₂).1
    have hBC : ∀ i, (S.toThickened.thickening ∩ C_top i).Nonempty := by
      rintro (j₂ | j₂)
      · exact ⟨(S.toThickened.basisA j₂).map extra05E_baseAttPt,
          S.toThickened.basisA_subset j₂ ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (CA j₂).disc.agrees_boundary extra05E_baseAttPt⟩⟩
      · exact ⟨(S.toThickened.basisB j₂).map extra05E_baseAttPt,
          S.toThickened.basisB_subset j₂ ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (CB j₂).disc.agrees_boundary extra05E_baseAttPt⟩⟩
    refine (extra05E_sub25_fullBranch_small η_fill (hBody_eq ▸ hBody_small) hCd hBC).2.mono ?_
    rw [hBody_eq]
    refine union_subset subset_union_left (union_subset ?_ ?_)
    · exact iUnion_subset fun j₂ =>
        (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inl j₂)).trans subset_union_right)
    · exact iUnion_subset fun j₂ =>
        (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inr j₂)).trans subset_union_right)
  have hOpen_eq : H.openCapsCarrier = OpenTop := by
    change (⋃ j₂ : Fin S.toThickened.genus, (CA j₂).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ∪
      (⋃ j₂ : Fin S.toThickened.genus, (CB j₂).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) = OpenTop
    congr 1
    · ext y; simp only [Set.mem_iUnion]
      refine ⟨fun ⟨j₂, hj⟩ => ⟨j₂.cast hG, ?_⟩, fun ⟨j, hj⟩ => ⟨j.cast hG.symm, ?_⟩⟩
      · simpa only [CA, swP1LinkB_rebaseCap_framing] using hj
      · dsimp only [CA]; rw [swP1LinkB_rebaseCap_framing]
        have hc : (j.cast hG.symm).cast hG = j := Fin.ext rfl
        have hfr : (CA_ext ((j.cast hG.symm).cast hG)).disc.framing = (CA_ext j).disc.framing := by
          generalize (j.cast hG.symm).cast hG = k at hc ⊢; subst hc; rfl
        rw [hfr]; exact hj
    · ext y; simp only [Set.mem_iUnion]
      refine ⟨fun ⟨j₂, hj⟩ => ⟨j₂.cast hG, ?_⟩, fun ⟨j, hj⟩ => ⟨j.cast hG.symm, ?_⟩⟩
      · simpa only [CB, swP1LinkB_rebaseCap_framing] using hj
      · dsimp only [CB]; rw [swP1LinkB_rebaseCap_framing]
        have hc : (j.cast hG.symm).cast hG = j := Fin.ext rfl
        have hfr : (CB_ext ((j.cast hG.symm).cast hG)).disc.framing = (CB_ext j).disc.framing := by
          generalize (j.cast hG.symm).cast hG = k at hc ⊢; subst hc; rfl
        rw [hfr]; exact hj
  refine ⟨H, hV3B_half, hPaths, hBody_sub_N, hBody_small, hFull_small, ?_, ?_, hOpen_eq,
    fun j₂ => by rw [show (H.childA j₂).disc.doublePoints = (CA_ext (j₂.cast hG)).disc.doublePoints from
      swP1LinkB_rebaseCap_doublePoints (hBdyA j₂) _]; exact hCA_fin _,
    fun j₂ => by rw [show (H.childB j₂).disc.doublePoints = (CB_ext (j₂.cast hG)).disc.doublePoints from
      swP1LinkB_rebaseCap_doublePoints (hBdyB j₂) _]; exact hCB_fin _,
    hGA, hGB⟩
  · intro hBaseZ
    rw [hBody_eq, hThick_eq]
    exact hBaseZ.union_left (disjoint_iUnion_left.mpr hTor_Z)
  · rw [hBody_eq, hThick_eq]
    refine union_subset subset_union_left (iUnion_subset fun j =>
      ((hTor_img j).trans (union_subset_union_left _ (union_subset_union_right _
        fun _ hV => show _ ∈ N_room ∩ Z_obsᶜ from ⟨hV.1.1, fun hz => hV.2 (Or.inl (Or.inl (Or.inr hz)))⟩))).trans
        ((Set.subset_iUnion (fun k : Fin g =>
          (A k).F '' cdx25B_annulus ∪ (N_room ∩ Z_obsᶜ) ∪ D_thin k) j).trans subset_union_right))

/-- Packages a grope `H` from `swP1LinkB_fin_twoFlank_handles_to_grope1` directly into a
`CdxSolUltraHalfBranch (sep := sep) x` for `CdxSolUltra_03G.cdxSolUltra_controlledInvariant_of_positiveBranches`. -/
def swP1LinkB_halfBranch_of_grope1
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (H : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
    (hSeam : H.bodyCarrier ∩ (S1.T x.1).stage.toThickened.thickening = Set.range (extra05E_sub25_parBdry x).map)
    (hV3B : Sub24V3BStageClearAt H.stage (1 / 2) (v6StepDKbB Qv))
    (hFinA : ∀ i, (H.childA i).disc.doublePoints.Finite)
    (hFinB : ∀ i, (H.childB i).disc.doublePoints.Finite)
    (hGoodA : ∀ i, CdxUltra25TopCapGood (sep := sep) (H.childA i))
    (hGoodB : ∀ i, CdxUltra25TopCapGood (sep := sep) (H.childB i))
    (hBodySmall : HasControlDiameter r (extra05E_r1BodyRadius η_fill) H.bodyCarrier)
    (hFullSmall : HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (H.bodyCarrier ∪ H.openCapsCarrier))
    (hBody_static : Disjoint H.bodyCarrier
      ((⋃ l : {l : Qv.Q.S.κ // x.1 ≠ l}, (S1.T l.1).stage.toThickened.thickening) ∪
       s2bLocalFillGropeUnion S1 ∪
       ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∪
       (⋃ l : {l : Qv.Q.S.κ // x.1 ≠ l}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
       (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
       (⋃ m : Qv.Q.S.κ, (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)))
    (hOpen_static : Disjoint H.openCapsCarrier
      ((⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
       s2bLocalFillGropeUnion S1 ∪
       ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∪
       (⋃ l : {l : Qv.Q.S.κ // x.1 ≠ l}, Set.range (Qv.Q.S.outerCollar l.1).collarMap))) :
    CdxSolUltraHalfBranch (sep := sep) x :=
  ⟨H, hSeam, hV3B, hFinA, hFinB, hGoodA, hGoodB, hBodySmall, hFullSmall,
    fun l hne => hBody_static.mono_right
      (((Set.subset_iUnion (fun k : {k : Qv.Q.S.κ // x.1 ≠ k} => (S1.T k.1).stage.toThickened.thickening)
        ⟨l, hne⟩).trans subset_union_left).trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))),
    (hBody_static.mono_right (subset_union_right.trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))).union_left
      (hOpen_static.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))),
    fun l => hOpen_static.mono_right
      (((Set.subset_iUnion (fun k : Qv.Q.S.κ => (S1.T k).stage.toThickened.thickening) l).trans
        subset_union_left).trans (subset_union_left.trans subset_union_left)),
    (hBody_static.mono_right (subset_union_right.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))).union_left
      (hOpen_static.mono_right (subset_union_right.trans subset_union_left)),
    fun l hne => (hBody_static.mono_right
      (((Set.subset_iUnion (fun k : {k : Qv.Q.S.κ // x.1 ≠ k} => Set.range (Qv.Q.S.outerCollar k.1).collarMap)
        ⟨l, hne⟩).trans subset_union_right).trans (subset_union_left.trans subset_union_left))).union_left
      (hOpen_static.mono_right
        ((Set.subset_iUnion (fun k : {k : Qv.Q.S.κ // x.1 ≠ k} => Set.range (Qv.Q.S.outerCollar k.1).collarMap)
          ⟨l, hne⟩).trans subset_union_right)),
    fun m => hBody_static.mono_right
      (((Set.subset_iUnion (fun k : Qv.Q.S.κ => SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) m).trans
        subset_union_right).trans subset_union_left),
    fun m => hBody_static.mono_right
      ((Set.subset_iUnion (fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent) m).trans
        subset_union_right)⟩

end BranchClosure

#print axioms swP1LinkB_framedDiskBoundary_ext
#print axioms swP1LinkB_rebaseCap_topCapGood
#print axioms swP1LinkB_local_hseam_open_and_inter_of_inwardCollar
#print axioms swP1LinkB_fin_twoFlank_handles_to_grope1
#print axioms swP1LinkB_halfBranch_of_grope1

end Poincare4DModern.Core
