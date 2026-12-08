import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04C_DirectWideAndLongitudeReady4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_04D`: Tighter Concrete Wide-Body Spec (`OutCorWideConcreteCert`)
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_04D_TightWideConcreteSpec4D`)

Implements the recommended `CLAUDE_LEAD_MSG_27 §3.2` replacement for the under-constrained
`Sub25SealOutCorBodyCert` (`sub25SealOutCorSpec`, proved framing-obstructed in `OutCor_05B`):

1. `OutCorWideConcreteCertGen` / `OutCorWideConcreteCert` (parameterized over abstract
   `ControlRadius` for instantaneous elaboration): simultaneously bundles:
   - `cert : Sub25SealOutCorBodyCert Body`,
   - `shell : OutCorCaseAConcreteShellWitnessGen η_branch b Body` (pinning exact `hbA_wide`,
     `hbA_old`, and `hbB_wide`, defeating the `Spin(4)` normal-framing parity obstruction!),
   - per-puncture all-body-clear smooth regular injective standard `ChildA` entry annuli in `M_opp`,
   - per-puncture all-body-clear smooth regular injective 4D framed `ChildB` exit annuli on
     `cdx25B_annulus` clearing all Stage-2 bodies, `v6StepDKbB`, Stage-1 thickenings,
     `cdxUltra25_fixedShellObs`, and `v5cStage1ExtObstacle`.
2. `outCorWideConcreteSpec : Sub25SealBodySpecFamily`, end-to-end inhabitation under
   `cdxUltra25_selectedLimitClear` or `V0Stage1ClosedLocalFillClear`, and non-vacuous Round-1 /
   `hP1A_v3` bridges.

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

section GenericWideConcreteCert

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Generic tighter concrete wide-body certificate (`Msg 27 §3.2`) parameterized over abstract
control radii so structure elaboration is instantaneous. -/
structure OutCorWideConcreteCertGen
    (η_branch : ControlRadius)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (Body : Extra05ESub25BodyData G) where
  cert : Sub25SealOutCorBodyCert Body
  shell : OutCorCaseAConcreteShellWitnessGen η_branch b Body
  hEntryA : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (j : Fin (Body.branch x).genus),
      let t := s2bParBranchTorusIdx ((Body.branch x).target j)
      let Mopp := sep.M_B1 (r2bChildATargetLabel sep ((Body.branch x).target j))
      ∃ F : Euc4 → Euc4,
        (∃ U : Set Euc4, IsOpen U ∧ cdx25p1_standardEntryAnnulus ⊆ U ∧ ContDiffOn ℝ ∞ F U) ∧
        (∀ z ∈ cdx25p1_standardEntryAnnulus, Function.Bijective (fderiv ℝ F z)) ∧
        Set.InjOn F cdx25p1_standardEntryAnnulus ∧
        (∀ z ∈ cdx25p1_standardEntryAnnulus,
          outCorDefaultEntryRLo (G := G) t < ‖euc4FstCLM (F z)‖ ∧ ‖euc4FstCLM (F z)‖ < 1 ∧
          ‖euc4SndCLM (F z)‖ ≤ 3 / 4 ∧ (euc4SndCLM (F z)) 1 < 0) ∧
        (∀ q : attachingRegion, Mopp.disc.extMap (F (handleToEuc4 q.1)) = ((Body.branch x).bA j).map q) ∧
        (∀ q : StandardHandle, 29 / 32 ≤ ‖(q.1 : Euc 2)‖ → ‖(q.1 : Euc 2)‖ < 1 →
          ∀ z, Mopp.disc.extMap (F (handleToEuc4 q)) ∉ (Body.branch z).bodyEnv)
  hExitB : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (j : Fin (Body.branch x).genus),
      let t := s2bParBranchTorusIdx ((Body.branch x).target j)
      let F := (S1.t t.1).torusMap t.2.1 ∘
        cdxUltra25_widePinchedA (shell.τ x j) (shell.φ x j) (shell.s x j)
          (shell.ε_s x j) (shell.ε_t0 x j) (shell.ε_t1 x j) (shell.sgn x j)
      let U := cdxUltra25_meridianExitAnnulusDom
      ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 16 ∧
        let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
        IsOpen U ∧ cdx25B_annulus ⊆ U ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ L U ∧
        (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧
        Set.InjOn L U ∧
        (∀ q : attachingRegion,
          L (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((Body.branch x).bB j).map q) ∧
        Disjoint (L '' cdx25B_openAnnulus) (⋃ z, (Body.branch z).bodyEnv) ∧
        Disjoint (L '' cdx25B_annulus)
          ((v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
            cdxUltra25_fixedShellObs sep t.1 t.2.1) ∪
            SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∧
        HasControlDiameter r η (L '' cdx25B_annulus) ∧
        HasControlDiameter r η_branch (L '' cdx25B_annulus)

end GenericWideConcreteCert

section CanonicalWideConcreteSpec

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
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Canonical tighter concrete wide-body certificate at `η_branch = swarmGuidePieceRadius η_fill`. -/
abbrev OutCorWideConcreteCert
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (Body : Extra05ESub25BodyData G) :=
  OutCorWideConcreteCertGen (SwarmV5.swarmGuidePieceRadius η_fill) b Body

/-- Concrete wide-body `Sub25SealBodySpecFamily` replacing under-constrained `sub25SealOutCorSpec`
for `Frontier_Swarm_V14`. -/
def outCorWideConcreteSpec : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body => OutCorWideConcreteCert (fun _ => 1) Body

/-- End-to-end inhabitation of `OutCorWideConcreteCert b Body` under `cdxUltra25_selectedLimitClear`
and an arbitrary positive torus-indexed ceiling `b`. -/
theorem outCor_exists_wideConcreteCert_limitClear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t) :
    ∃ Body : Extra05ESub25BodyData G, Nonempty (OutCorWideConcreteCert b Body) := by
  classical
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B, _, hρB_cl, hρB_disj⟩ :=
    s2b_exists_bB_thin_rho Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hClear
  obtain ⟨W, hTight, hMargin, hOuterExt, hEntryAll⟩ :=
    outCor_exists_wideGlobalPlan_tight_limitClear_longitudeReady (Sel := Sel) (V := V) hFull hCr
      hClear hExt hGuard hCaseA hρB_cl hρB_disj b hb
      (outCorDefaultEntryRLo (G := G)) (outCorDefaultEntryRLo_bounds (G := G))
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr outCaps S1 hClear hExt sep G Sel V hρB_cl hρB_disj W GN hCaseA
  have hOuter (p : S2BPuncIdx Sel) :
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    (hOuterExt p (GN.glued p).sgnV1).mono_left
      ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  obtain ⟨Body, hEnv, f, hF⟩ := cdxUltra25_literal_wide_body_with_longitude_contained
    hCaseA hOuter B hTight.hτ_tight hTight.hs_tight
  have hBodyCl : IsClosed (⋃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch x).bodyEnv) := by
    have heq : (⋃ x, (Body.branch x).bodyEnv) = ⋃ x, (B.branch x).bodyEnv :=
      congrArg (fun g : _ → Set M => ⋃ x, g x) (funext hEnv)
    rw [heq]; exact B.hBody_union_cl
  have hSmall (l : Qv.Q.S.κ) :
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T l).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius (extra05E_capSep_twoRoundEta_le η_fill) (S1.stage1_small_capSep l)
  have hU (l : Qv.Q.S.κ) :=
    s2b_exists_open_nhd_controlDiam P.continuous_r (S1.T l).stage.toThickened.isCompact_thickening (hSmall l)
  choose U hUo hUsub hUsmall using hU
  let pOf (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
      S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv (f x j)⟩
  have ht_eq (x) (j : Fin (Body.branch x).genus) :
      s2bParBranchTorusIdx ((Body.branch x).target j) =
        s2bParBranchTorusIdx (Sel.partner (pOf x j).1 (pOf x j).2).1 :=
    congrArg s2bParBranchTorusIdx (hF x j).2.2.1
  let cert : Sub25SealOutCorBodyCert Body := {
    hBody_union_cl := hBodyCl
    hBA_sub_Mopp := by
      intro x j; dsimp only
      rw [r2bChildAMOppCap_range_eq, (hF x j).2.2.2.1]
      simp only [Bool.false_eq_true, ↓reduceIte]; exact (hF x j).2.2.2.2
    V_inj := V.V_inj, hVinj_open := V.hVinj_open, hMod_Vinj := V.hMod_Vinj
    hVinj_dom := V.hVinj_dom, hVinj_inj := V.hVinj_inj
    U_mer := fun x j => U (s2bParBranchTorusIdx ((Body.branch x).target j)).1
    hUmer_open := fun x j => hUo _, hUmer_small := fun x j => hUsmall _
    hUmer_stage1 := fun x j => hUsub _
  }
  let shell : OutCorCaseAConcreteShellWitness b Body := {
    hCaseA_target := fun x j => (hF x j).2.2.2.1
    τ := fun x j => W.old.τ_star (pOf x j), φ := fun x j => W.old.φ_star (pOf x j)
    s := fun x j => W.old.s_star (pOf x j), ε_s := fun x j => W.old.ε_s (pOf x j)
    ε_t0 := fun x j => W.old.ε_t0 (pOf x j), ε_t1 := fun x j => W.old.ε_t1 (pOf x j)
    sgn := fun x j => (GN.glued (pOf x j)).sgnV1
    hp_params := fun x j => W.old.hp_params (pOf x j)
    hτ_pos := fun x j => hTight.hτ_pos (pOf x j), hτ_tight := fun x j => hTight.hτ_tight (pOf x j)
    hφ_tight := fun x j => hTight.hφ_tight (pOf x j), hs_tight := fun x j => hTight.hs_tight (pOf x j)
    htilt := fun x j => hTight.htilt (pOf x j)
    hmargin := fun x j => by rw [ht_eq x j]; exact hMargin (pOf x j)
    hbA_wide := fun x j q => by
      dsimp only; rw [(hF x j).1, (B.branch x).hbA_eq (f x j) q]
      have hρ := ((B.branch x).hρx_le (f x j)).trans (GN.hρcap_le_max (pOf x j))
      change (GN.glued (pOf x j)).torusMap (B.branch x).ρ_x (torusBasisAMap q) = _
      rw [(GN.glued (pOf x j)).hbasisA_eq (B.branch x).hρx0 hρ q, ht_eq x j]; rfl
    hbA_old := fun x j q => by
      dsimp only; rw [(hF x j).1, (B.branch x).hbA_eq (f x j) q]
      change (GN.glued (pOf x j)).torusMap (B.branch x).ρ_x (torusBasisAMap q) = _
      rw [cdxUltra25_wideGlued_basisA_old_eq W GN (pOf x j) (hCaseA (pOf x j))
        (B.branch x).hρx0 ((B.branch x).hρx_le (f x j)) q, ht_eq x j]
      unfold s2bPlanTEnd; simp only [hCaseA (pOf x j)]
    hbB_wide := fun x j q => by
      dsimp only; rw [(hF x j).2.1, (B.branch x).hbB_eq (f x j) q]
      have hρ := ((B.branch x).hρx_le (f x j)).trans (GN.hρcap_le_max (pOf x j))
      change (GN.glued (pOf x j)).torusMap (B.branch x).ρ_x (torusBasisBMap q) = _
      rw [(GN.glued (pOf x j)).hbasisB_eq (B.branch x).hρx0 hρ q, ht_eq x j]; rfl
    hF_regular := fun x j => by
      dsimp only; rw [ht_eq x j]; exact W.regular (pOf x j) (GN.glued (pOf x j)).sgnV1
    hF_clear_ext := fun x j => by
      dsimp only; rw [ht_eq x j]; exact hOuterExt (pOf x j) (GN.glued (pOf x j)).sgnV1
  }
  refine ⟨Body, ⟨{ cert := cert, shell := shell, hEntryA := ?_, hExitB := ?_ }⟩⟩
  · intro x j
    dsimp only
    obtain ⟨E, hEcd, hEbij, hEinj, hEb, hEbdy, hEcl⟩ := hEntryAll GN B x (f x j)
    refine ⟨E, hEcd, hEbij, hEinj, ?_, ?_, ?_⟩
    · intro z hz; rw [ht_eq x j]; exact hEb z hz
    · intro q; rw [(hF x j).1, (hF x j).2.2.1]; exact hEbdy q
    · intro q hq hq1 z; rw [(hF x j).2.2.1, hEnv z]; exact hEcl q hq hq1 z
  · intro x j
    dsimp only
    obtain ⟨d, hd0, hd16, hUo, hSub, hLcd, hLbij, hLinj, hLout, _, hLall, _, hLobs, hSm1, hSm2⟩ :=
      outCor_actual_wide_meridianExitAnnulus_clear_allBody B x (f x j)
    have hUnionEq : (⋃ z, (Body.branch z).bodyEnv) = ⋃ z, (B.branch z).bodyEnv :=
      congrArg (fun g : _ → Set M => ⋃ z, g z) (funext hEnv)
    have hExtAnn : Disjoint
        ((cdxUltra25_widePlanTEnd W.old (pOf x j) (GN.glued (pOf x j)).sgnV1 ∘
          cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus)
        (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
      have hDom := (cdxUltra25_meridianExitAnnulus_regular hd0 hd16).2.2.2.1
      refine (hOuterExt (pOf x j) (GN.glued (pOf x j)).sgnV1).mono_left ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hDom (hSub hz), rfl⟩
    dsimp only [shell]
    rw [(hF x j).2.2.1, hUnionEq, (hF x j).2.1]
    exact ⟨d, hd0, hd16, hUo, hSub, hLcd, hLbij, hLinj, hLout, hLall,
      Disjoint.union_right hLobs hExtAnn, hSm1, hSm2⟩

theorem outCor_exists_wideConcreteCert_closedLoc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ t, 0 < b t) :
    ∃ Body : Extra05ESub25BodyData G, Nonempty (OutCorWideConcreteCert b Body) :=
  outCor_exists_wideConcreteCert_limitClear hFull hCr hClear hExt Sel
    (cdxUltra25_selectedLimitClear_of_closedLoc hClosed) hCaseA b hb

/-- Non-vacuous Round-1 closure consuming `outCorWideConcreteSpec` child factories. -/
theorem outCor_round1_of_caseA_limitClear_and_wideConcreteChildren
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hChildA : Sub25SealConcreteChildAFactory outCorWideConcreteSpec)
    (hChildB : Sub25SealConcreteChildBFactory outCorWideConcreteSpec) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨Body, ⟨hCert⟩⟩ := outCor_exists_wideConcreteCert_limitClear hFull subset_union_right
    hClear.1 hClear.2.1 Sel hGuard hCaseA (fun _ => 1) (fun _ => one_pos)
  obtain ⟨chA⟩ := hChildA η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body hCert
  obtain ⟨chB⟩ := hChildB η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body hCert
  exact cdx25B_round1_of_joint_data probe hClear.1 Body chA chB

/-- Direct bridge to literal untouched frozen `Poincare4DModern.Core.hP1A_v3` using
`outCorWideConcreteSpec` (drop-in upgrade of `sub25SealOutCorSpec` in `Frontier_Swarm_V13`). -/
theorem outCor_hP1A_v3_of_restore_and_wideConcreteSpec
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory outCorWideConcreteSpec)
    (hChildA : Sub25SealConcreteChildAFactory outCorWideConcreteSpec)
    (hChildB : Sub25SealConcreteChildBFactory outCorWideConcreteSpec) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub25Seal_hP1A_v3_of_restore_concreteSpec hRestore hBody hChildA hChildB

end CanonicalWideConcreteSpec

#print axioms outCor_exists_wideConcreteCert_limitClear
#print axioms outCor_exists_wideConcreteCert_closedLoc
#print axioms outCor_round1_of_caseA_limitClear_and_wideConcreteChildren
#print axioms outCor_hP1A_v3_of_restore_and_wideConcreteSpec

end Poincare4DModern.Core
