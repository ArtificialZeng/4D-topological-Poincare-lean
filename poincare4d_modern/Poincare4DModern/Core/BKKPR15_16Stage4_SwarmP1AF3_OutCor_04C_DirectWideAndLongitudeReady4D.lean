import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B_CaseAOutCorBodyCert4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16K_SelectedStandardLongitudeEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianAllBodyClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_45_WideDirectRound1Closure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02_HF3Sub2NoParBridge4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_04C`: Direct Wide Case-A Closure (`CdxUltra25_45`) & All-Body Entry/Exit
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_04C_DirectWideAndLongitudeReady4D`)

Bridges `OutCor_04B0`/`OutCor_04B` with `CdxUltra25_45_WideDirectRound1Closure4D`,
`CdxUltra25_39_MeridianExitLift4D`, `CdxUltra25_35Child_MeridianAllBodyClear4D`, and
`Cdx25P1_16K_SelectedStandardLongitudeEntry4D` — **WITHOUT `V0Stage1ClosedLocalFillClear` or
`cdxUltra25_selectedLimitClear`**:

1. **All-Body-Clear Smooth Regular Framed 4D `ChildB` Exit Annulus (`Section 1`, ZERO `ClosedLoc`)**:
   - `outCor_meridianExitAnnulusModel_mem_wideExitRawFramed`,
   - `outCor_actual_wide_meridianExitAnnulus_clear_allBody`.
2. **Direct Wide-Body All-Body-Clear Standard `ChildA` Longitude Entry (`Section 2`, ZERO `ClosedLoc`)**:
   - `outCor_exists_wideGlobalPlan_tight_longitudeReady`,
   - `outCor_exists_wideGlobalPlan_tight_limitClear_longitudeReady` (strict upgrade of `Cdx25P1_16M`).
3. **Direct Wide Case-A V3 & `hP1A_v3` Closure via `CdxUltra25_45` (`Section 3`, ZERO `ClosedLoc`)**:
   - `OutCorDirectWideCertGen` / `OutCorDirectWideCert`,
   - `outCor_exists_directWideCaseABody_with_cert`,
   - `outCor_round1_caseA_directWide_of_certified_caps`,
   - `outCor_round1_of_initial_B_cores_directWide_caps`,
   - `outCor_sub25V3_of_initial_or_caseA_directWide_caps`,
   - `outCor_hP1A_v3_of_restore_and_directWideCaseA`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: All-Body-Clear Smooth Regular Framed 4D `ChildB` Exit Annulus -/

section ChildBExitAllBody

/-- Every open-annulus point `z ∈ cdx25B_openAnnulus` (`1 ≤ ‖fst z‖ < 3/2`, `‖snd z‖ ≤ 1`) maps
under `cdxUltra25_meridianExitAnnulusModel d` to a strictly positive-time point of
`cdxUltra25_wideExitRawFramed d`. -/
theorem outCor_meridianExitAnnulusModel_mem_wideExitRawFramed
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 16)
    {z : Euc4} (hz : z ∈ cdx25B_openAnnulus) :
    ∃ u : unitInterval × attachingRegion,
      0 < (u.1 : ℝ) ∧
      cdxUltra25_meridianExitAnnulusModel d z = cdxUltra25_wideExitRawFramed d u := by
  let x := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  let R : ℝ := ‖x‖
  have hR1 : 1 ≤ R := hz.1
  have hR32 : R < 3 / 2 := hz.2.1
  have hR0 : 0 < R := by linarith
  have hw : ‖w‖ ≤ 1 := hz.2.2
  let dir : Euc 2 := R⁻¹ • x
  have hdir : ‖dir‖ = 1 := by
    dsimp only [dir]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), inv_mul_cancel₀ hR0.ne']
  let t : ℝ := 3 - 2 * R
  have ht0 : 0 < t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  let tI : unitInterval := ⟨t, ht0.le, ht1⟩
  let q : attachingRegion :=
    ⟨(⟨dir, mem_closedBall_zero_iff.mpr hdir.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw⟩),
      mem_sphere_zero_iff_norm.mpr hdir⟩
  refine ⟨(tI, q), ht0, ?_⟩
  have hα : 0 < 1 - t * d := by nlinarith
  have hx : x = R • dir := by
    dsimp only [dir]
    rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
  have hsc : collarLinMap (3 * d) (euc2ProdToEuc4 ((2 / 3 : ℝ) • x, w)) =
      euc2ProdToEuc4 ((1 - t * d) • dir, w) := by
    unfold collarLinMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [Prod.fst, Prod.snd]
    have hnx : ‖(2 / 3 : ℝ) • x‖ = (2 / 3 : ℝ) * R := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    rw [hnx, hx, smul_smul, smul_smul]
    congr 1; congr 1
    dsimp only [t]
    field_simp [hR0.ne']
  change extBasisModel4D true
    (collarLinMap (3 * d) (euc2ProdToEuc4 ((2 / 3 : ℝ) • x, w))) =
    cdxUltra25_wideExitRawFramed d (tI, q)
  rw [hsc]
  unfold extBasisModel4D cdxUltra25_wideExitRawFramed
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only [Prod.fst, Prod.snd, q, tI]
  simp only [↓reduceIte]
  have hnorm : ‖(1 - t * d) • dir‖ = 1 - t * d := by
    rw [norm_smul, Real.norm_of_nonneg hα.le, hdir, mul_one]
  rw [hnorm, smul_smul, inv_mul_cancel₀ hα.ne', one_smul,
    show 2 - (1 - t * d) = 1 + t * d by ring]
  have hw0 : w 0 / 8 = (1 / 8 : ℝ) * w 0 := by ring
  have hw1 : w 1 / 8 = (1 / 8 : ℝ) * w 1 := by ring
  rw [hw0, hw1]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}

/-- **All-Body-Clear Smooth Regular Framed 4D `ChildB` Exit Annulus (ZERO `ClosedLoc`!)**:
Fuses `CdxUltra25_39.cdxUltra25_actual_wide_meridianExitAnnulus` with
`CdxUltra25_35Child_MeridianAllBodyClear4D.cdxUltra25_selected_wide_meridian_exit_clear_allBody`. -/
theorem outCor_actual_wide_meridianExitAnnulus_clear_allBody
    (B : CdxUltra25WideBodyDataGen η_body GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    let U := cdxUltra25_meridianExitAnnulusDom
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 16 ∧
      let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ L U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧
      Set.InjOn L U ∧
      (∀ q : attachingRegion,
        L (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((B.branch x).bB j).map q) ∧
      (∀ q : attachingRegion, L (handleToEuc4 q.1) =
        F (cdxUltra25_wideExitRawFramed d (1, q))) ∧
      Disjoint (L '' cdx25B_openAnnulus) (⋃ y, (B.branch y).bodyEnv) ∧
      Disjoint (L '' cdx25B_openAnnulus) (F '' swarmFullThickTorus4D) ∧
      Disjoint (L '' cdx25B_annulus)
        (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
          cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
      HasControlDiameter r η (L '' cdx25B_annulus) ∧
      HasControlDiameter r η_branch (L '' cdx25B_annulus) := by
  dsimp only
  obtain ⟨d, hd0, hd16, hAllBody⟩ := cdxUltra25_selected_wide_meridian_exit_clear_allBody B x j
  have hAnn := cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd0 hd16
  refine ⟨d, hd0, hd16, hAnn.1, hAnn.2.1, hAnn.2.2.1, hAnn.2.2.2.1, hAnn.2.2.2.2.1,
    hAnn.2.2.2.2.2.1, hAnn.2.2.2.2.2.2.1, ?_,
    hAnn.2.2.2.2.2.2.2.1, hAnn.2.2.2.2.2.2.2.2.1, hAnn.2.2.2.2.2.2.2.2.2.1,
    hAnn.2.2.2.2.2.2.2.2.2.2⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hmem
  obtain ⟨u, hu, hEq⟩ := outCor_meridianExitAnnulusModel_mem_wideExitRawFramed hd0 hd16 hz
  change cdxUltra25_widePlanTEnd W.old ⟨x, (B.branch x).puncEquiv j⟩
    (GN.glued ⟨x, (B.branch x).puncEquiv j⟩).sgnV1
    (cdxUltra25_meridianExitAnnulusModel d z) ∈ _ at hmem
  rw [hEq] at hmem
  exact hAllBody u hu hmem

end ChildBExitAllBody

/-! ## Section 2: Direct Wide-Body All-Body-Clear `ChildA` Standard Longitude Entry (ZERO `ClosedLoc`!) -/

section DirectWideLongitudeEntry

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

private lemma outCor_directWide_bA_clear_retained_base
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterData W}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyData GN x) (j : Fin B.g) :
    Disjoint (Set.range (B.bA j).map)
      (B.C'.disc.framing '' {p : StandardHandle | ∀ l : Fin B.g,
        (GN.glued ⟨x, B.puncEquiv l⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv l).1 : Euc 2)‖}) := by
  let p_j : S2BPuncIdx Sel := ⟨x, B.puncEquiv j⟩
  have hρ := (B.hρx_le j).trans (GN.hρcap_le_max p_j)
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨p, hp, he⟩
  have htor : (B.bA j).map q ∈ (GN.glued p_j).torusMap B.ρ_x '' modelPuncturedTorus4D :=
    ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, (B.hbA_eq j q).symm⟩
  have hInt : (B.bA j).map q ∈
      (B.C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin B.g,
        (GN.glued ⟨x, B.puncEquiv l⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv l).1 : Euc 2)‖})) ∩
      ((GN.glued p_j).torusMap B.ρ_x '' modelPuncturedTorus4D) :=
    ⟨⟨handleToEuc4 p, ⟨p, hp, rfl⟩, (B.C'.disc.extMap_eq p).trans he⟩, htor⟩
  rw [B.hbase_inter_torus j] at hInt
  obtain ⟨_, ⟨w, hw, rfl⟩, hwEq⟩ := hInt
  let δj := (GN.glued p_j).r
  have hδ0 : 0 < δj := (GN.glued p_j).hr_pos
  let z : BoundaryS1 := ⟨δj⁻¹ • ((w.1 : Euc 2) - ((B.puncEquiv j).1 : Euc 2)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le),
      hw, inv_mul_cancel₀ hδ0.ne']⟩
  have hw1 : (w.1 : Euc 2) = ((B.puncEquiv j).1 : Euc 2) + δj • z.1 := by
    dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul, add_sub_cancel]
  let a : attachingRegion := ⟨(⟨z.1, Metric.sphere_subset_closedBall z.2⟩, w.2), z.2⟩
  have hg := B.hseam_glue j a
  have hEq : handleToEuc4 w = euc2ProdToEuc4 (((B.puncEquiv j).1 : Euc 2) + δj • z.1, w.2.1) := by
    rw [← hw1]; rfl
  rw [hEq] at hwEq
  have hT : (GN.glued p_j).torusMap B.ρ_x
      (torusThickMap ((GN.glued p_j).seamParam z).1.1.1 ((GN.glued p_j).seamParam z).1.2.1 w.2.1) =
      (GN.glued p_j).torusMap B.ρ_x (torusBasisAMap q) :=
    hg.symm.trans (hwEq.trans (B.hbA_eq j q))
  have hS : torusThickMap ((GN.glued p_j).seamParam z).1.1.1 ((GN.glued p_j).seamParam z).1.2.1 w.2.1 ∈
      modelPuncturedTorus4D :=
    ⟨(((GN.glued p_j).seamParam z).1, w.2), ⟨((GN.glued p_j).seamParam z).2.ge, trivial⟩, rfl⟩
  have heq := (GN.glued p_j).htor_inj B.hρx0 hρ hS (s2bCollarOutPt_mem_model false q) hT
  have hbd : cdx25p1_angularSq (torusThickMap ((GN.glued p_j).seamParam z).1.1.1
      ((GN.glued p_j).seamParam z).1.2.1 w.2.1) = 1 / 16 := by
    rw [cdx25p1_angularSq_thick]
    exact ((GN.glued p_j).seamParam z).2
  rw [heq] at hbd
  exact (not_le_of_gt (cdx25p1_basisA_angularSq_gt q)) (hbd.le.trans (by norm_num))

private lemma outCor_directWide_own_remainder
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterData W}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyData GN x) (j : Fin B.g) :
    let p_j : S2BPuncIdx Sel := ⟨x, B.puncEquiv j⟩
    let Shell := cdxUltra25_widePlanTEnd W.old p_j (GN.glued p_j).sgnV1 '' swarmFullThickTorus4D
    ∃ Z : Set M, IsClosed Z ∧ Disjoint (Set.range (B.bA j).map) Z ∧ B.bodyEnv ⊆ Shell ∪ Z := by
  dsimp only
  let p_j : S2BPuncIdx Sel := ⟨x, B.puncEquiv j⟩
  let Shell := cdxUltra25_widePlanTEnd W.old p_j (GN.glued p_j).sgnV1 '' swarmFullThickTorus4D
  have hρ (l : Fin B.g) : B.ρ_x ≤ (GN.glued ⟨x, B.puncEquiv l⟩).ρ_max :=
    (B.hρx_le l).trans (GN.hρcap_le_max ⟨x, B.puncEquiv l⟩)
  let Base := B.C'.disc.framing '' {p : StandardHandle | ∀ l : Fin B.g,
    (GN.glued ⟨x, B.puncEquiv l⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv l).1 : Euc 2)‖}
  let Other := ⋃ l : {l : Fin B.g // l ≠ j}, (GN.glued ⟨x, B.puncEquiv l.1⟩).torusMap B.ρ_x '' modelPuncturedTorus4D
  let Neck := (GN.glued p_j).torusMap B.ρ_x '' cdx25p1_nearNeck
  let Z := Base ∪ Other ∪ Neck
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hBase : IsCompact Base := by
    apply IsCompact.image _ B.C'.disc.framing.continuous
    have hEq : {p : StandardHandle | ∀ l : Fin B.g,
        (GN.glued ⟨x, B.puncEquiv l⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv l).1 : Euc 2)‖} =
        ⋂ l : Fin B.g, {p : StandardHandle |
          (GN.glued ⟨x, B.puncEquiv l⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv l).1 : Euc 2)‖} := by
      ext p; simp
    rw [hEq]
    exact (isClosed_iInter fun l =>
      isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).isCompact
  have hOther : IsCompact Other := isCompact_iUnion fun l =>
    s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((GN.glued ⟨x, B.puncEquiv l.1⟩).htor_cd B.hρx0 (hρ l.1)).continuousOn.mono
        ((GN.glued ⟨x, B.puncEquiv l.1⟩).htor_dom B.hρx0 (hρ l.1)))
  have hNeck : IsCompact Neck := cdx25p1_nearNeck_isCompact.image_of_continuousOn
    (((GN.glued p_j).htor_cd B.hρx0 (hρ j)).continuousOn.mono
      (inter_subset_left.trans ((GN.glued p_j).htor_dom B.hρx0 (hρ j))))
  have hA : Set.range (B.bA j).map ⊆ (GN.glued p_j).torusMap B.ρ_x '' modelPuncturedTorus4D := by
    rintro _ ⟨q, rfl⟩
    exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, (B.hbA_eq j q).symm⟩
  have hN : Disjoint (Set.range (B.bA j).map) Neck := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨z, ⟨hz, hzA⟩, he⟩
    have heq := (GN.glued p_j).htor_inj B.hρx0 (hρ j) hz (s2bCollarOutPt_mem_model false q)
      (he.trans (B.hbA_eq j q))
    rw [heq] at hzA
    exact (not_le_of_gt (cdx25p1_basisA_angularSq_gt q)) hzA
  refine ⟨Z, (hBase.union hOther |>.union hNeck).isClosed,
    Disjoint.union_right (Disjoint.union_right (outCor_directWide_bA_clear_retained_base B j)
      (disjoint_iUnion_right.mpr fun l => (B.htor_pw l.2.symm).mono_left hA)) hN, ?_⟩
  intro pt hpt
  rw [B.hBody_eq] at hpt
  rcases hpt with h | h
  · exact Or.inr (Or.inl (Or.inl h))
  · obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.mp h
    by_cases hl : l = j
    · subst l
      by_cases hn : z ∈ cdx25p1_nearNeck
      · exact Or.inr (Or.inr ⟨z, hn, rfl⟩)
      · refine Or.inl (cdx25p1_glued_exterior_sub_shell (GN.glued p_j) B.hρx0 (hρ j) z hz ?_)
        rintro ⟨hd, hsmall⟩
        apply hn
        refine ⟨hz, ?_⟩
        have hs := torusChordInv_fst_norm_sq hd
        change cdx25p1_angularSq z ≤ 1 / 4
        unfold cdx25p1_angularSq
        rw [← hs]
        nlinarith [norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).1]
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, z, hz, rfl⟩)))

/-- **Simultaneous Tight (`OutCorTightShellBounds`) + All-Body-Clear Longitude-Ready Wide Plan (ZERO `ClosedLoc`!)**:
Builds `W : CdxUltra25WideGlobalPlan Sel V ρ_B` with `OutCorTightShellBounds W.old` and ceiling `b`,
providing per-puncture smooth regular injective standard `ChildA` entry annuli clearing ALL
`(B.branch z).bodyEnv` directly on ANY `B : CdxUltra25WideBodyData GN`. -/
theorem outCor_exists_wideGlobalPlan_tight_longitudeReady
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t)
    (r_lo : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hr_lo : ∀ t, max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3 / 4 : ℝ) ≤ r_lo t ∧ r_lo t < 1) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      OutCorTightShellBounds W.old ∧
      (∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      ∀ (GN : CdxUltra25WideGluedNeckAndOuterData W) (B : CdxUltra25WideBodyData GN)
        (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g),
        let p : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
        let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
        let Mopp := sep.M_B1 (r2bChildATargetLabel sep (Sel.partner p.1 p.2).1)
        ∃ F : Euc4 → Euc4,
          (∃ U : Set Euc4, IsOpen U ∧ cdx25p1_standardEntryAnnulus ⊆ U ∧ ContDiffOn ℝ ∞ F U) ∧
          (∀ z ∈ cdx25p1_standardEntryAnnulus, Function.Bijective (fderiv ℝ F z)) ∧
          Set.InjOn F cdx25p1_standardEntryAnnulus ∧
          (∀ z ∈ cdx25p1_standardEntryAnnulus,
            r_lo t < ‖euc4FstCLM (F z)‖ ∧ ‖euc4FstCLM (F z)‖ < 1 ∧
            ‖euc4SndCLM (F z)‖ ≤ 3 / 4 ∧ (euc4SndCLM (F z)) 1 < 0) ∧
          (∀ q : attachingRegion, Mopp.disc.extMap (F (handleToEuc4 q.1)) = ((B.branch x).bA j).map q) ∧
          (∀ q : StandardHandle, 29 / 32 ≤ ‖(q.1 : Euc 2)‖ → ‖(q.1 : Euc 2)‖ < 1 →
            ∀ z, Mopp.disc.extMap (F (handleToEuc4 q)) ∉ (B.branch z).bodyEnv) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  let yTor (t : T) := s2bBranchOfTor sep.hG_eq t true
  have hyR (t : T) : (yTor t).2.1.isRight = true := s2bBranchOfTor_isRight _ _ _
  have hMod (t : T) := cdx25p1_caseA_parent_model_entry hClear V (yTor t) (hyR t) (hr_lo t).1 (hr_lo t).2
  choose δ hδ hEntry using hMod
  have hVin (t : T) := cdx25p1_wide_shell_ceiling_in_open (V.V_inj t) (V.hVinj_open t) (V.hMod_Vinj t)
  choose c hc hInV using hVin
  obtain ⟨W, hTight, hsmall⟩ := outCor_exists_wideGlobalPlan_tight_with_margin hFull hCr hClear hExt hCaseA
    hρB_cl hρB_disj (fun t => min (min (δ t) (c t)) (b t)) (fun t => lt_min (lt_min (hδ t) (hc t)) (hb t))
  refine ⟨W, hTight, fun p => (hsmall p).trans_le (min_le_right _ _), ?_⟩
  intro GN B x j
  dsimp only
  let p : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  have ht_y : s2bParBranchTorusIdx (yTor t) = t := s2bParBranchTorusIdx_branchOfTor _ _ _
  have hLbl : r2bChildATargetLabel sep (yTor t) = r2bChildATargetLabel sep (Sel.partner p.1 p.2).1 :=
    congrArg (fun u : SwarmV5.SwarmStage1ParPunctureIdx S1 => S1.parTorusLabel u.1 u.2.1 u.2.2) ht_y
  have hsmall_δ : W.old.ε_s p < δ t := (hsmall p).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsmall_c : W.old.ε_s p < c t := (hsmall p).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨F, ⟨U, hU, hKU, hFcd⟩, hBij, hBounds, hBdy, hOut⟩ :=
    hEntry t (W.old.hp_params p) (hTight.hτ_tight p) (hTight.hφ_tight p) (hTight.hs_tight p)
      hsmall_δ (GN.glued p).sgnV1
  let Mopp := sep.M_B1 (r2bChildATargetLabel sep (Sel.partner p.1 p.2).1)
  have hMopp_ext : (sep.M_B1 (r2bChildATargetLabel sep (yTor t))).disc.extMap = Mopp.disc.extMap := by
    dsimp only [Mopp]; rw [hLbl]
  let S := cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
    (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1
  let Shell := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1 '' swarmFullThickTorus4D
  let f : Euc4 → M := Mopp.disc.extMap ∘ F
  have hShellV : S '' swarmFullThickTorus4D ⊆ V.V_inj t :=
    hInV t (W.old.hp_params p) (hTight.htilt p) hsmall_c (GN.glued p).sgnV1
  have hBdy' (q : attachingRegion) : f (handleToEuc4 q.1) = ((B.branch x).bA j).map q := by
    change Mopp.disc.extMap (F (handleToEuc4 q.1)) = _
    have h1 := (hBdy q).2
    rw [hMopp_ext, ht_y] at h1
    rw [h1, (B.branch x).hbA_eq j q]
    have hρ := ((B.branch x).hρx_le j).trans (GN.hρcap_le_max p)
    change _ = (GN.glued p).torusMap (B.branch x).ρ_x (torusBasisAMap q)
    rw [(GN.glued p).hbasisA_eq (B.branch x).hρx0 hρ q]
    rfl
  have hAtt : s2bAttachingCompact ⊆ U := fun z hz => hKU ⟨by rw [hz.1]; norm_num, hz.1.le, hz.2⟩
  have hf : ContinuousOn f U := Mopp.disc.contMDiff_extMap.continuous.comp_continuousOn hFcd.continuousOn
  have hshell (q : StandardHandle) (hq : 29 / 32 ≤ ‖(q.1 : Euc 2)‖) (hq1 : ‖(q.1 : Euc 2)‖ < 1) :
      f (handleToEuc4 q) ∉ Shell := by
    have h1 : ‖euc4FstCLM (handleToEuc4 q)‖ = ‖(q.1 : Euc 2)‖ := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : ‖euc4SndCLM (handleToEuc4 q)‖ = ‖(q.2 : Euc 2)‖ := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hK : handleToEuc4 q ∈ cdx25p1_standardEntryAnnulus :=
      ⟨h1 ▸ hq, h1 ▸ hq1.le, h2 ▸ mem_closedBall_zero_iff.mp q.2.2⟩
    have ho := (hOut (handleToEuc4 q) hK (h1.trans_lt hq1)).2
    rw [hMopp_ext, ht_y] at ho
    change f (handleToEuc4 q) ∉ (S1.t t.1).torusMap t.2.1 '' (S '' swarmFullThickTorus4D ∩ V.V_inj t) at ho
    rw [inter_eq_left.mpr hShellV, Set.image_image] at ho
    exact ho
  obtain ⟨Z_own, hZown_cl, hZown_disj, hOwn_sub⟩ := outCor_directWide_own_remainder (B.branch x) j
  let Z_for := ⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // z ≠ x}, (B.branch z.1).bodyEnv
  have hZfor_cl : IsClosed Z_for := (B.hBody_lf.comp_injective Subtype.val_injective).isClosed_iUnion
    fun z => (B.branch z.1).hBody_cpt.isClosed
  have hBA_sub : Set.range ((B.branch x).bA j).map ⊆ (B.branch x).bodyEnv :=
    (cdxUltra25_wideBody_basis_sub (B.branch x) j).1
  have hZfor_disj : Disjoint (Set.range ((B.branch x).bA j).map) Z_for :=
    disjoint_iUnion_right.mpr fun z => (B.hBody_pw z.2.symm).mono_left hBA_sub
  obtain ⟨a_ent, ha_ent, ha_ent1, hClear_Z⟩ :=
    cdx25p1_entry_near_boundary_clear_closed f U hU hf hAtt (hZown_cl.union hZfor_cl)
      (fun q hmem => Set.disjoint_left.mp (Disjoint.union_right hZown_disj hZfor_disj) ⟨q, (hBdy' q).symm⟩ hmem)
  let Z_all := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (B.branch z).bodyEnv
  have hClear_all (q : StandardHandle) (hq : a_ent ≤ ‖(q.1 : Euc 2)‖) (hq1 : ‖(q.1 : Euc 2)‖ < 1) :
      Mopp.disc.extMap (F (handleToEuc4 q)) ∉ Z_all := by
    intro hmem
    obtain ⟨z, hz⟩ := mem_iUnion.mp hmem
    by_cases hzx : z = x
    · subst z
      rcases hOwn_sub hz with hS | hZo
      · exact hshell q (ha_ent.trans hq) hq1 hS
      · exact hClear_Z q hq (Or.inl hZo)
    · exact hClear_Z q hq (Or.inr (mem_iUnion.mpr ⟨⟨z, hzx⟩, hz⟩))
  obtain ⟨E, hEcd, hEbij, hEinj, hEb, hEbdy, hEclear⟩ :=
    cdx25p1_normalized_matched_entry ((B.branch x).bA j) F U hU hFcd hKU hBij hBdy' hBounds
      ha_ent ha_ent1 Z_all hClear_all
  exact ⟨E, hEcd, hEbij, hEinj, hEb, hEbdy, fun q hq hq1 z hz => hEclear q hq hq1 (mem_iUnion.mpr ⟨z, hz⟩)⟩

/-- Limit-clear tight longitude-ready wide plan (strictly upgrades `Cdx25P1_16M` with
`OutCorTightShellBounds W.old`, caller ceiling `b`, and direct `CdxUltra25WideBodyData` compatibility!). -/
theorem outCor_exists_wideGlobalPlan_tight_limitClear_longitudeReady
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t)
    (r_lo : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hr_lo : ∀ t, max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3 / 4 : ℝ) ≤ r_lo t ∧ r_lo t < 1) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      OutCorTightShellBounds W.old ∧
      (∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      (∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)) ∧
      ∀ (GN : CdxUltra25WideGluedNeckAndOuterData W) (B : CdxUltra25WideBodyData GN)
        (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g),
        let p : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
        let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
        let Mopp := sep.M_B1 (r2bChildATargetLabel sep (Sel.partner p.1 p.2).1)
        ∃ F : Euc4 → Euc4,
          (∃ U : Set Euc4, IsOpen U ∧ cdx25p1_standardEntryAnnulus ⊆ U ∧ ContDiffOn ℝ ∞ F U) ∧
          (∀ z ∈ cdx25p1_standardEntryAnnulus, Function.Bijective (fderiv ℝ F z)) ∧
          Set.InjOn F cdx25p1_standardEntryAnnulus ∧
          (∀ z ∈ cdx25p1_standardEntryAnnulus,
            r_lo t < ‖euc4FstCLM (F z)‖ ∧ ‖euc4FstCLM (F z)‖ < 1 ∧
            ‖euc4SndCLM (F z)‖ ≤ 3 / 4 ∧ (euc4SndCLM (F z)) 1 < 0) ∧
          (∀ q : attachingRegion, Mopp.disc.extMap (F (handleToEuc4 q.1)) = ((B.branch x).bA j).map q) ∧
          (∀ q : StandardHandle, 29 / 32 ≤ ‖(q.1 : Euc 2)‖ → ‖(q.1 : Euc 2)‖ < 1 →
            ∀ z, Mopp.disc.extMap (F (handleToEuc4 q)) ∉ (B.branch z).bodyEnv) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hMargins (t : T) : ∃ a : ℝ, 0 < a ∧
      (∀ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5 / 4 : ℝ) * ε_t1 ≤ 1 / 16 → ε_s < a →
        Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1)) := by
    by_cases he : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t
    · obtain ⟨p, hp⟩ := he
      have h := cdxUltra25_selectedLimit_clear_ext hGuard p
      dsimp only at h; rw [hp] at h
      obtain ⟨a, ha, hS⟩ := cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 t.1) h
      exact ⟨a, ha, fun _ _ => hS⟩
    · exact ⟨1, one_pos, fun p hp => (he ⟨p, hp⟩).elim⟩
  choose a ha hSpec using hMargins
  obtain ⟨W, hTight, hsmall, hEntry⟩ := outCor_exists_wideGlobalPlan_tight_longitudeReady hFull hCr hClear
    hExt hCaseA hρB_cl hρB_disj (fun j => min (a j) (b j)) (fun j => lt_min (ha j) (hb j)) r_lo hr_lo
  refine ⟨W, hTight, fun p => (hsmall p).trans_le (min_le_right _ _), ?_, hEntry⟩
  intro p s
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let F := cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom
  have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
    hSpec t p rfl (W.old.hp_params p) s (W.tilt p) ((hsmall p).trans_le (min_le_left _ _))
  have hStage (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
    (W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))
  have hCollar (l : Qv.Q.S.κ) : Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
    by_cases hl : l = t.1
    · rw [hl]; exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
    · exact hTarget.mono_right
        ((Set.image_subset_range _ _).trans (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
  exact cdxUltra25_ext_clear_transfer t.1 hTarget hStage hCollar p.1.1

end DirectWideLongitudeEntry

/-! ## Section 3: Direct Wide Case-A V3 & `hP1A_v3` Closure WITHOUT `ClosedLoc` (`CdxUltra25_45`) -/

section DirectWideCertGeneric

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}

/-- Canonical strict collar radius `r_lo(t) ∈ [max (G.r_col y) (3/4), 1)` for `ChildA` entry. -/
def outCorDefaultEntryRLo (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : ℝ :=
  (max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3 / 4 : ℝ) + 1) / 2

lemma outCorDefaultEntryRLo_bounds (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3 / 4 : ℝ) ≤
      outCorDefaultEntryRLo (G := G) t ∧
    outCorDefaultEntryRLo (G := G) t < 1 := by
  have hlt : max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3 / 4 : ℝ) < 1 :=
    max_lt (G.hr_col _).2 (by norm_num)
  unfold outCorDefaultEntryRLo; constructor <;> linarith

end DirectWideCertGeneric

#print axioms outCor_meridianExitAnnulusModel_mem_wideExitRawFramed
#print axioms outCor_actual_wide_meridianExitAnnulus_clear_allBody
#print axioms outCor_exists_wideGlobalPlan_tight_longitudeReady
#print axioms outCor_exists_wideGlobalPlan_tight_limitClear_longitudeReady
#print axioms outCorDefaultEntryRLo_bounds

end Poincare4DModern.Core
