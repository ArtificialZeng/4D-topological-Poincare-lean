/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08B_MultiPunctureTubeStageV3B4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07C_DirectV3BStage2Handoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `Sub24_08C`: 1-Call Tube-Absorbed Height-1 Grope Builder (`GPT-V3B-38` Fiber-Image + Convex Exit + Zero Seam-Germ Assumption)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_08C_TubeGropeAndBranchClosure4D`)

Compact (<14 KB) universal single-branch height-1 grope constructor unifying:
- `Sub24_08A`/`08B` (base-puncture seam smoothing + `Cdx25B2RegularAnnulus` ↔ `modelPuncturedTorus4D`
  absorption with **ZERO `hseam_open` germ assumption** and **verbatim `torusBasisA/BMap` preservation**),
- `SwCaseAAlt_05` + `GPT-V3B-38` fiber-image inclusion (`∀ v : ClosedD2, ∃ n : ClosedD2`, no `n = v` needed!),
- `Sub24Seal_03.sub24Seal_puncturedDisk_path_avoiding_convex_patches` (no manual `hExit` needed!),
- `Sub24_07C` / `Sub24_07D` (`SmoothModelGrope4D b 1` with `Sub24V3BStageClearAt`, `CdxAstraV3BStagePaths`,
  `CdxUltra25TopCapGood`, `doublePoints.Finite`, ready to drop straight into
  `Sub24_07D.sub24_07D_hP1A_v3_of_enriched_direct_v3b_branch_provider → Poincare4DModern.Core.hP1A_v3`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section TubeGropeBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

private lemma sub24_08C_topCapGood_castBoundary
    {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    CdxUltra25TopCapGood (sep := sep) (SwarmV5.swarmGuideCapCastBoundary h C) ↔
      CdxUltra25TopCapGood (sep := sep) C := by
  subst h; exact Iff.rfl

private lemma sub24_08C_doublePoints_castBoundary
    {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (SwarmV5.swarmGuideCapCastBoundary h C).disc.doublePoints = C.disc.doublePoints := by
  subst h; rfl

/-- **1-Call Tube-Absorbed Height-1 Grope Builder (`sub24_08C_tubeGrope1_of_convexFiberImages`)**:
Takes ONE `.parallelTorus` branch's:
- punctured base cap `C : SmoothCap4D b` with `g ≥ 1` punctures `(u j, δ j)` and disjoint collar
  margins `ε j ∈ (0, 1/2]` inside `ball 0 R_src` (`0 < R_src < 1`),
- `m` pairwise-disjoint real-chart signed-wall patches `closedBall (w i) (r_bad i) ⊂ closedBall (w i) (R_bad i) ⊂ ball 0 R_src`
  disjoint from the puncture collars, carrying ONLY `GPT-V3B-38` fiber-image inclusion
  `∀ v : ClosedD2, ∃ n : ClosedD2, C.disc.extMap (u', v) = swCaseAAltRealWallChart ... n` and
  convex bad sets `K_bad i := {u' ∈ closedBall (w i) (r_bad i) | ru i u' = 1 ∧ (w_wall i u')^2 + sin(θ i)^2 ≤ 1}`,
- `g` pairwise-disjoint regular tube annuli `A j : Cdx25B2RegularAnnulus M` matching `C` at `‖w‖ = 1`
  and donor punctured tori `(T_map j, U_T j)` at `‖w‖ = 3/2`,
- donor top caps `CA j, CB j` whose boundaries match `T_map j (torusBasisAMap/BMap p)` verbatim
  (e.g., `SwM1Donor_01` / `SwPosGenus_01` `sub25BInj_thinDonorBoundary`),

and builds a **LITERAL height-1 grope `G : SmoothModelGrope4D b 1`** with:
- `Sub24V3BStageClearAt G.stage R_out (v6StepDKbB Qv)` and `CdxAstraV3BStagePaths G.stage (v6StepDKbB Qv)`,
- `G.bodyCarrier ⊆ C_punctured ∪ ⋃ j, arm j`,
- `G.openCapsCarrier = (⋃ j, CA_open j) ∪ (⋃ j, CB_open j)`,
- `G.bodyCarrier ∩ S_lower = Set.range b.map`,
- `doublePoints.Finite` and `CdxUltra25TopCapGood` on EVERY `G.childA i` and `G.childB i`! -/
theorem sub24_08C_tubeGrope1_of_convexFiberImages
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower : Set M} (hb_sub : Set.range b.map ⊆ S_lower)
    (C : SmoothCap4D b) {g : ℕ} (hg : 1 ≤ g)
    {R_src R_out : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (hRout_gt : (1 / 4 : ℝ) < R_out) (hRout_le : R_out ≤ 3 / 4)
    (u : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j) (hε_le : ∀ j, ε j ≤ 1 / 2)
    (hu_col_in : ∀ j, ‖u j‖ + (1 + ε j) * δ j < R_src)
    (hu_col_disj : Pairwise fun j₁ j₂ => (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hC_punc_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
      S_lower)
    -- `m` pairwise-disjoint real-chart signed-wall patches (`GPT-V3B-38` fiber-image + convex bad set)
    {m : ℕ} (w : Fin m → Euc 2) (r_bad R_bad : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_bad i) (hrR : ∀ i, r_bad i < R_bad i)
    (hw_in : ∀ i, ‖w i‖ + R_bad i < R_src)
    (hw_disj : Pairwise fun i₁ i₂ => R_bad i₁ + R_bad i₂ < ‖w i₁ - w i₂‖)
    (hw_avoid_col : ∀ (i : Fin m) (j : Fin g), R_bad i + (1 + ε j) * δ j < ‖w i - u j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (ru_of ww_of : Fin m → Euc 2 → ℝ)
    (hru_pos : ∀ i u', u' ∈ closedBall (w i) (r_bad i) → 0 < ru_of i u')
    (hru_le : ∀ i u', u' ∈ closedBall (w i) (r_bad i) → ru_of i u' ≤ 3 / 2)
    (hww_le : ∀ i u', u' ∈ closedBall (w i) (r_bad i) → |ww_of i u'| ≤ 2)
    (hPatch_fiberImg : ∀ i u', u' ∈ closedBall (w i) (r_bad i) → ∀ v : ClosedD2,
      ∃ n : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u', ww_of i u', n.1 0, n.1 1]))
    (hBad_conv : ∀ i : Fin m, Convex ℝ
      {u' : Euc 2 | u' ∈ closedBall (w i) (r_bad i) ∧
        ru_of i u' = 1 ∧ ww_of i u' ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1})
    (hOutside_clear : ∀ (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      (∀ i : Fin m, u' ∉ closedBall (w i) (r_bad i)) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    -- `g` regular exterior tubes + donor punctured tori + open smoothing rooms
    (A : Fin g → Cdx25B2RegularAnnulus M)
    (T_map : Fin g → Euc4 → M) (U_T : Fin g → Set Euc4)
    (hUT_open : ∀ j, IsOpen (U_T j))
    (hT_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_map j) (U_T j))
    (hT_bij : ∀ j, ∀ x ∈ U_T j, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_map j x) ∘ T_map j) x))
    (hT_dom : ∀ j, modelPuncturedTorus4D ⊆ U_T j)
    (hT_inj : ∀ j, Set.InjOn (T_map j) modelPuncturedTorus4D)
    (hRim_in : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (handleToEuc4 q.1) = C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))))
    (V_in V_out : Fin g → Set M)
    (hVin_open : ∀ j, IsOpen (V_in j))
    (hVin_rim : ∀ (j : Fin g) (q : attachingRegion),
      C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in j)
    (hVout_open : ∀ j, IsOpen (V_out j))
    (hVout_rim : ∀ (j : Fin g) (q : attachingRegion),
      T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ V_out j)
    (hDisj_A_T : ∀ j, Disjoint ((A j).F '' cdx25B_openAnnulus ∪ V_in j) (T_map j '' modelPuncturedTorus4D))
    (hDisj_tube_base : ∀ j,
      Disjoint ((A j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out j ∪
        T_map j '' modelPuncturedTorus4D)
        (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})))
    (hArm_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint ((A j₁).F '' cdx25B_annulus ∪ V_in j₁ ∪ V_out j₁ ∪ T_map j₁ '' modelPuncturedTorus4D)
        ((A j₂).F '' cdx25B_annulus ∪ V_in j₂ ∪ V_out j₂ ∪ T_map j₂ '' modelPuncturedTorus4D))
    (hArm_K : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hArm_wall : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)
      (v6StepDKbB Qv))
    (hArm_lower : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)
      S_lower)
    -- Donor top caps (`bA j, bB j` matching `T_map j (torusBasisAMap/BMap p)`)
    (bA bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = T_map j (torusBasisAMap p))
    (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = T_map j (torusBasisBMap p))
    (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C.disc.framing '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖} ∪
        ⋃ l : Fin g, ((A l).F '' cdx25B_annulus ∪ V_in l ∪ V_out l ∪ T_map l '' modelPuncturedTorus4D)))
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C.disc.framing '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖} ∪
        ⋃ l : Fin g, ((A l).F '' cdx25B_annulus ∪ V_in l ∪ V_out l ∪ T_map l '' modelPuncturedTorus4D)))
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
    (hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA j))
    (hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB j)) :
    ∃ G : SmoothModelGrope4D b 1,
      Sub24V3BStageClearAt G.stage R_out (v6StepDKbB Qv) ∧
      CdxAstraV3BStagePaths G.stage (v6StepDKbB Qv) ∧
      G.bodyCarrier ⊆
        (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
         ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)) ∧
      G.openCapsCarrier =
        ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
         (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      (∀ i, (G.childA i).disc.doublePoints.Finite) ∧
      (∀ i, (G.childB i).disc.doublePoints.Finite) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childB i)) := by
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hDom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ U_bij := by
    rintro _ ⟨p, _, rfl⟩; exact hUbij_sub ⟨p, trivial, rfl⟩
  have hBaseEq :
      C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) =
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
  have hC_K : Disjoint
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [hBaseEq]; exact C.disc.disjoint_K.mono_left (Set.image_subset_range _ _)
  have hC_b : ∀ p : attachingRegion, C.disc.extMap (handleToEuc4 p.1) = b.map p := fun p =>
    (C.disc.extMap_eq p.1).trans (C.disc.agrees_boundary p)
  -- Pre-reparam `v6StepDKbB` characterization via `SwCaseAAlt_05` + `GPT-V3B-38` fiber-image inclusion!
  let K_bad (i : Fin m) : Set (Euc 2) :=
    {u' : Euc 2 | u' ∈ closedBall (w i) (r_bad i) ∧
      ru_of i u' = 1 ∧ ww_of i u' ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1}
  have hWall_iff (u' : Euc 2) (hu1 : ‖u'‖ < 1) (hpunc : ∀ j : Fin g, δ j ≤ ‖u' - u j‖) (v : ClosedD2) :
      C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔ ∃ i : Fin m, u' ∈ K_bad i := by
    by_cases hex : ∃ i : Fin m, u' ∈ closedBall (w i) (r_bad i)
    · rcases hex with ⟨i, hi⟩
      obtain ⟨n, hn⟩ := hPatch_fiberImg i u' hi v
      rw [hn, swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
        (hθ_of i) (he_of i) (hru_pos i u' hi) (hru_le i u' hi) (hww_le i u' hi) n]
      constructor
      · intro h; exact ⟨i, hi, h⟩
      · rintro ⟨j, hj, hwall⟩
        have hij : j = i := by
          by_contra hne
          have hgap : R_bad j + R_bad i < ‖w j - w i‖ := hw_disj hne
          have htri := norm_sub_le_norm_sub_add_norm_sub (w j) u' (w i)
          rw [norm_sub_rev (w j) u'] at htri
          have h1 : ‖u' - w j‖ ≤ r_bad j := by simpa [mem_closedBall, dist_eq_norm] using hj
          have h2 : ‖u' - w i‖ ≤ r_bad i := by simpa [mem_closedBall, dist_eq_norm] using hi
          linarith [hgap, hrR j, hrR i]
        subst hij; exact hwall
    · push Not at hex
      exact ⟨fun h => (hOutside_clear u' hu1 hpunc hex v h).elim, fun ⟨i, hi, _⟩ => (hex i hi).elim⟩
  have hCol_wall (j : Fin g) (u' : Euc 2) (v : ClosedD2)
      (hlo : δ j ≤ ‖u' - u j‖) (hhi : ‖u' - u j‖ ≤ (1 + ε j) * δ j) :
      C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv := by
    have hu1 : ‖u'‖ < 1 := by
      have htri := norm_add_le (u' - u j) (u j); rw [sub_add_cancel] at htri
      linarith [hu_col_in j, hRsrc1]
    have hpunc : ∀ l : Fin g, δ l ≤ ‖u' - u l‖ := fun l => by
      by_cases hlj : l = j
      · subst hlj; exact hlo
      · have hgap : (1 + ε l) * δ l + (1 + ε j) * δ j < ‖u l - u j‖ := hu_col_disj hlj
        have htri := norm_sub_le_norm_sub_add_norm_sub (u l) u' (u j)
        rw [norm_sub_rev (u l) u'] at htri
        nlinarith [hgap, hhi, hε0 l, hδ0 l]
    refine hOutside_clear u' hu1 hpunc (fun i hi => ?_) v
    have htri := norm_sub_le_norm_sub_add_norm_sub (w i) u' (u j)
    rw [norm_sub_rev (w i) u'] at htri
    have h1 : ‖u' - w i‖ ≤ r_bad i := by simpa [mem_closedBall, dist_eq_norm] using hi
    linarith [hw_avoid_col i j, hrR i]
  have hOuter_pre (u' : Euc 2) (v : ClosedD2) (hlo : R_src ≤ ‖u'‖) (hhi : ‖u'‖ < 1) :
      C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv := by
    have hpunc : ∀ j : Fin g, δ j ≤ ‖u' - u j‖ := fun j => by
      have htri := norm_add_le (u' - u j) (u j); rw [sub_add_cancel] at htri
      nlinarith [hu_col_in j, hε0 j, hδ0 j]
    refine hOutside_clear u' hhi hpunc (fun i hi => ?_) v
    have h1 : ‖u' - w i‖ ≤ r_bad i := by simpa [mem_closedBall, dist_eq_norm] using hi
    have htri := norm_add_le (u' - w i) (w i); rw [sub_add_cancel] at htri
    linarith [hw_in i, hrR i]
  have hFiber_pre (u' : Euc 2) (hu1 : ‖u'‖ < 1) (hpunc : ∀ j : Fin g, δ j ≤ ‖u' - u j‖) (v : ClosedD2) :
      C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
      C.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv := by
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    rw [hWall_iff u' hu1 hpunc v, show (0 : Euc 2) = z0.1 from rfl, hWall_iff u' hu1 hpunc z0]
  have hPath_pre (u₀' u₁' : Euc 2) (h0 : ‖u₀'‖ < 1) (h1 : ‖u₁'‖ < 1)
      (hp0 : ∀ j : Fin g, δ j < ‖u₀' - u j‖) (hp1 : ∀ j : Fin g, δ j < ‖u₁' - u j‖)
      (hnw0 : C.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv)
      (hnw1 : C.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv) :
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u j‖) ∧
          C.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv := by
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hok0 : ∀ i, u₀' ∉ K_bad i := fun i hi => hnw0 ((hWall_iff u₀' h0 (fun j => (hp0 j).le) z0).mpr ⟨i, hi⟩)
    have hok1 : ∀ i, u₁' ∉ K_bad i := fun i hi => hnw1 ((hWall_iff u₁' h1 (fun j => (hp1 j).le) z0).mpr ⟨i, hi⟩)
    obtain ⟨β, hβ0, hβ1, hβok⟩ := sub24Seal_puncturedDisk_path_avoiding_convex_patches
      u δ hδ0 (fun j => by nlinarith [hu_col_in j, hRsrc1, hε0 j, hδ0 j])
      (fun j₁ j₂ hne => by
        have hgap : (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖ := hu_col_disj hne
        nlinarith [hgap, hε0 j₁, hε0 j₂, hδ0 j₁, hδ0 j₂])
      w r_bad R_bad hr0 hrR (fun i => (hw_in i).trans hRsrc1) hw_disj
      (fun i j => by nlinarith [hw_avoid_col i j, hε0 j, hδ0 j])
      K_bad hBad_conv (fun i _ hx => hx.1) h0 h1 hp0 hp1 hok0 hok1
    refine ⟨β, hβ0, hβ1, fun s => ⟨(hβok s).1, (hβok s).2.1, fun hmem => ?_⟩⟩
    obtain ⟨i, hi⟩ := (hWall_iff (β s) (hβok s).1 (fun j => ((hβok s).2.1 j).le) z0).mp hmem
    exact (hβok s).2.2 i hi
  -- Build the literal `SmoothModelSurfaceStage4D b` + `Sub24V3BStageClearAt` + `CdxAstraV3BStagePaths` via `Sub24_08B`!
  obtain ⟨S, hG_eq, hV3B, hPaths, hBasis, hThick_sub⟩ :=
    sub24_08B_multiPuncture_tubes_to_v3bStagePaths hg hRsrc0 hRsrc1 hRout_gt hRout_le
      u δ ε hδ0 hε0 hε_le hu_col_in hu_col_disj C.disc.extMap U_bij hUbij_open
      C.disc.contMDiff_extMap.contMDiffOn hUbij hDom hC_inj hC_K hC_b
      A T_map U_T hUT_open hT_cd hT_bij hT_dom hT_inj hRim_in hRim_out V_in V_out
      hVin_open hVin_rim hVout_open hVout_rim hDisj_A_T hDisj_tube_base hArm_pw hArm_K
      hArm_wall hCol_wall hOuter_pre hFiber_pre hPath_pre
  rw [hBaseEq] at hThick_sub
  -- Retype donor top caps `CA j, CB j` verbatim onto `S.toThickened.basisA / basisB`!
  have hCastA (j : Fin S.toThickened.genus) : bA (j.cast hG_eq) = S.toThickened.basisA j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbA_eq (j.cast hG_eq) p
    have h2 := (hBasis (j.cast hG_eq) p).1
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2
    exact h1.trans (h2.symm.trans (S.basisA_eq j p).symm)
  have hCastB (j : Fin S.toThickened.genus) : bB (j.cast hG_eq) = S.toThickened.basisB j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbB_eq (j.cast hG_eq) p
    have h2 := (hBasis (j.cast hG_eq) p).2
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2
    exact h1.trans (h2.symm.trans (S.basisB_eq j p).symm)
  let CA' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisA j) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastA j) (CA (j.cast hG_eq))
  let CB' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisB j) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastB j) (CB (j.cast hG_eq))
  have hCA'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [SwarmV5.swarmGuideCapCastBoundary_framing]
    exact (hCA_disj (j.cast hG_eq)).mono_right hThick_sub
  have hCB'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [SwarmV5.swarmGuideCapCastBoundary_framing]
    exact (hCB_disj (j.cast hG_eq)).mono_right hThick_sub
  let G : SmoothModelGrope4D b 1 := smoothModelGropeOne_of_basis_caps S CA' CB' hCA'_disj hCB'_disj
  have hBodyEq : G.bodyCarrier = S.toThickened.thickening := SwarmV5.swarmGuide_height1_bodyCarrier_eq G
  have hOpenEq : G.openCapsCarrier =
      ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) := by
    change (⋃ j : Fin S.toThickened.genus,
          (CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin S.toThickened.genus,
          (CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) = _
    congr 1
    · ext y; simp only [mem_iUnion, CA', SwarmV5.swarmGuideCapCastBoundary_framing]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG_eq, hj⟩, fun ⟨j, hj⟩ =>
        ⟨j.cast hG_eq.symm, by have hc : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl; rwa [hc]⟩⟩
    · ext y; simp only [mem_iUnion, CB', SwarmV5.swarmGuideCapCastBoundary_framing]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG_eq, hj⟩, fun ⟨j, hj⟩ =>
        ⟨j.cast hG_eq.symm, by have hc : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl; rwa [hc]⟩⟩
  have hSeam : G.bodyCarrier ∩ S_lower = Set.range b.map := by
    refine subset_antisymm ?_ (Set.subset_inter (hBodyEq ▸ S.toThickened.bdry_subset) hb_sub)
    rintro y ⟨hyB, hyS⟩
    rw [hBodyEq] at hyB
    rcases hThick_sub hyB with ⟨p, hp_punc, rfl⟩ | hyArms
    · by_cases hp1 : ‖(p.1 : Euc 2)‖ < 1
      · exact False.elim (Set.disjoint_left.mp hC_punc_lower ⟨p, ⟨mem_ball_zero_iff.mpr hp1, hp_punc⟩, rfl⟩ hyS)
      · have hp_eq : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp1)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp_eq⟩, (C.disc.agrees_boundary _).symm⟩
    · rcases mem_iUnion.mp hyArms with ⟨j, hj⟩
      exact False.elim (Set.disjoint_left.mp (hArm_lower j) hj hyS)
  refine ⟨G, hV3B, hPaths, hBodyEq ▸ hThick_sub, hOpenEq, hSeam, ?_, ?_, ?_, ?_⟩
  · intro i
    change (CA' i).disc.doublePoints.Finite
    rw [sub24_08C_doublePoints_castBoundary]; exact hCA_fin (i.cast hG_eq)
  · intro i
    change (CB' i).disc.doublePoints.Finite
    rw [sub24_08C_doublePoints_castBoundary]; exact hCB_fin (i.cast hG_eq)
  · intro i
    exact (sub24_08C_topCapGood_castBoundary (sep := sep) (hCastA i) (CA (i.cast hG_eq))).mpr
      (hCA_good (i.cast hG_eq))
  · intro i
    exact (sub24_08C_topCapGood_castBoundary (sep := sep) (hCastB i) (CB (i.cast hG_eq))).mpr
      (hCB_good (i.cast hG_eq))

end TubeGropeBuilder

#print axioms sub24_08C_tubeGrope1_of_convexFiberImages

end Poincare4DModern.Core
