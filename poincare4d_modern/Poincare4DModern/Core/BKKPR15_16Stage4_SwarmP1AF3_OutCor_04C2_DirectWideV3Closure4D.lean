import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04C_DirectWideAndLongitudeReady4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_04C2`: Direct Wide Case-A V3 & `hP1A_v3` Closure (`CdxUltra25_45`, ZERO `ClosedLoc`)
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_04C2_DirectWideV3Closure4D`)

Packages the all-body-clear `ChildA` entry and `ChildB` exit annuli of `OutCor_04C` directly onto
`B : CdxUltra25WideBodyData GN` (`OutCorDirectWideCert`) and feeds
`CdxUltra25_45.cdxUltra25_round1_of_wide_direct_caps` to close literal frozen `V0Round1WitnessV3`,
`V0Sub2_5_Stage2GropeResolution_V3`, and `Poincare4DModern.Core.hP1A_v3` — **WITHOUT
`V0Stage1ClosedLocalFillClear` or `cdxUltra25_selectedLimitClear`**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

/-- **Generic Direct Wide Case-A Concrete Certificate (ZERO `ClosedLoc`, ZERO `selectedLimitClear`)**:
Bundles `OutCorTightShellBounds W.old`, caller ceiling `b`, per-puncture all-body-clear standard
`ChildA` entry annuli in `sep.M_B1`, AND per-puncture all-body-clear smooth regular 4D `ChildB`
exit annuli directly on `B : CdxUltra25WideBodyDataGen`. -/
structure OutCorDirectWideCertGen
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (r_lo : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (B : CdxUltra25WideBodyDataGen η_body GN) where
  hTight : OutCorTightShellBounds W.old
  hMargin : ∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
  hEntryA : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g),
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
        ∀ z, Mopp.disc.extMap (F (handleToEuc4 q)) ∉ (B.branch z).bodyEnv)
  hExitB : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g),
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
      HasControlDiameter r η_branch (L '' cdx25B_annulus)

end DirectWideCertGeneric

section DirectWideV3Closure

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
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Canonical direct wide Case-A certificate at `η_fill` (ZERO `ClosedLoc`). -/
abbrev OutCorDirectWideCert
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (r_lo : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (B : CdxUltra25WideBodyData GN) :=
  OutCorDirectWideCertGen b r_lo B

/-- Constructs an actual Case-A wide body `B` together with `OutCorDirectWideCert b r_lo B`
under plain `V0Stage1ClearV3` — **ZERO `V0Stage1ClosedLocalFillClear`, ZERO `selectedLimitClear`**! -/
theorem outCor_exists_directWideCaseABody_with_cert
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3 ε Z_extra S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t)
    (r_lo : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hr_lo : ∀ t, max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3 / 4 : ℝ) ≤ r_lo t ∧ r_lo t < 1) :
    ∃ (ρ_B : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ_B)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN),
      Nonempty (OutCorDirectWideCert b r_lo B) := by
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B, _, hρB_cl, hρB_disj⟩ :=
    s2b_exists_bB_thin_rho Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hClear.1
  obtain ⟨W, hTight, hMargin, hEntry⟩ := outCor_exists_wideGlobalPlan_tight_longitudeReady (Sel := Sel)
    (V := V) hFull hCr hClear.1 hClear.2.1 hCaseA hρB_cl hρB_disj b hb r_lo hr_lo
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr outCaps S1 hClear.1 hClear.2.1 sep G Sel V hρB_cl hρB_disj W GN hCaseA
  exact ⟨ρ_B, V, W, GN, B, ⟨{
    hTight := hTight
    hMargin := hMargin
    hEntryA := hEntry GN B
    hExitB := fun x j => outCor_actual_wide_meridianExitAnnulus_clear_allBody B x j
  }⟩⟩

/-- **Direct Wide Case-A Round-1 Closure WITHOUT `V0Stage1ClosedLocalFillClear` (`CdxUltra25_45`)**. -/
theorem outCor_round1_caseA_directWide_of_certified_caps
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t)
    (r_lo : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hr_lo : ∀ t, max (G.r_col (s2bBranchOfTor sep.hG_eq t true)) (3 / 4 : ℝ) ≤ r_lo t ∧ r_lo t < 1)
    (hCaps : ∀ (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN),
      OutCorDirectWideCert b r_lo B → Nonempty (CdxUltra25WideDirectCaps B)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨ρ, V, W, GN, B, ⟨hCert⟩⟩ := outCor_exists_directWideCaseABody_with_cert (Sel := Sel)
    hFull subset_union_right hClear hCaseA b hb r_lo hr_lo
  obtain ⟨D⟩ := hCaps ρ V W GN B hCert
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear.1 B D

/-- Direct wide Round-1 closure from initial B-core collective injectivity (**ZERO `ClosedLoc`!**). -/
theorem outCor_round1_of_initial_B_cores_directWide_caps
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hB_core : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t)
    (hCaps : ∀ (G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel' : Extra05EPunctureSelection G')
      (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel' V ρ)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN),
      OutCorDirectWideCert b (outCorDefaultEntryRLo (G := G')) B →
      Nonempty (CdxUltra25WideDirectCaps B)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨G', Sel', hA⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB_core
  exact outCor_round1_caseA_directWide_of_certified_caps (G := G') (Sel := Sel') hFull probe hClear
    (fun p => hA p.1 p.2) b hb (outCorDefaultEntryRLo (G := G'))
    (outCorDefaultEntryRLo_bounds (G := G')) (hCaps G' Sel')

/-- Shared direct-wide branch hypothesis feeding literal `V0Sub2_5` and frozen `hP1A_v3`
(**ZERO `ClosedLoc`, ZERO `selectedLimitClear`** via `CdxUltra25_45`). -/
def OutCorDirectWideBranchHyp : Prop :=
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
          Function.Injective (fun p :
            SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
              (extra05E_sub25_initCap sep p.1).disc.core p.2) ∨
          ∃ G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep),
            ∃ Sel' : Extra05EPunctureSelection G',
              (∀ p : S2BPuncIdx Sel', (Sel'.partner p.1 p.2).1.2.1.isRight = false) ∧
              ∃ b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ, (∀ t, 0 < b t) ∧
                ∀ (ρ : Qv.Q.S.κ → ℝ)
                  (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
                  (W : CdxUltra25WideGlobalPlan Sel' V ρ)
                  (GN : CdxUltra25WideGluedNeckAndOuterData W)
                  (B : CdxUltra25WideBodyData GN),
                  OutCorDirectWideCert b (outCorDefaultEntryRLo (G := G')) B →
                  Nonempty (CdxUltra25WideDirectCaps B)

/-- Top-level direct-wide reduction to literal untouched `V0Sub2_5_Stage2GropeResolution_V3`
(**ZERO `V0Stage1ClosedLocalFillClear`, ZERO `selectedLimitClear`** via `CdxUltra25_45`). -/
theorem outCor_sub25V3_of_initial_or_caseA_directWide_caps
    (hBranch : OutCorDirectWideBranchHyp) :
    V0Sub2_5_Stage2GropeResolution_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep
  rcases hBranch η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep with
    hInj | ⟨G', Sel', hCaseA, b, hb, hCaps⟩
  · exact cdxUltra25_round1_of_initial_joint_inj hFull probe hClear hInj
  · exact outCor_round1_caseA_directWide_of_certified_caps (G := G') (Sel := Sel') hFull probe
      hClear hCaseA b hb (outCorDefaultEntryRLo (G := G'))
      (outCorDefaultEntryRLo_bounds (G := G')) hCaps

/-- Direct bridge to literal untouched frozen `Poincare4DModern.Core.hP1A_v3` from
`Cdx24RestoreSeparatedCaps` + direct wide Case-A certified caps (**ZERO `ClosedLoc` in `Sub2.5`!**). -/
theorem outCor_hP1A_v3_of_restore_and_directWideCaseA
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBranch : OutCorDirectWideBranchHyp) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdx24_hP1A_v3_of_restore_and_sub25 hRestore
    (outCor_sub25V3_of_initial_or_caseA_directWide_caps hBranch)

end DirectWideV3Closure

#print axioms outCor_exists_directWideCaseABody_with_cert
#print axioms outCor_round1_caseA_directWide_of_certified_caps
#print axioms outCor_round1_of_initial_B_cores_directWide_caps
#print axioms outCor_sub25V3_of_initial_or_caseA_directWide_caps
#print axioms outCor_hP1A_v3_of_restore_and_directWideCaseA

end Poincare4DModern.Core
