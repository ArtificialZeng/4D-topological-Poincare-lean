import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_02_Slot1SealedRootEndpoints4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_02_Pass1Close4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Round two from local Stage-2 data

The geometric witness describes only avoidance near the attaching seam and connectivity
of its obstacle-free open body. The radial pushout needed after Pass 1 is an explicit
separate hypothesis, quantified only over actual Whitney pairs.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Collar and path conditions at the signed base anchor. The collar is measured in the
base chart and includes the closed normal disk. -/
structure CdxAstraV3BBodyPaths {L : Set M} {b : FramedDiskBoundary M L}
    (G : SmoothModelGrope4D b 1) (obstacle : Set M) (anchor : BoundaryS1) : Prop where
  collar : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
    ∀ (u : Euc 2) (v : ClosedD2), 1 - δ ≤ ‖u‖ → ‖u‖ < 1 →
      G.stage.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ obstacle
  slide : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
    ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ x ∈ (G.bodyCarrier \ Set.range b.map) \ obstacle,
        JoinedIn ((G.bodyCarrier \ Set.range b.map) \ obstacle) x
          (G.stage.baseMap (euc2ProdToEuc4 ((1 - t) • anchor.1, 0)))

variable [SecondCountableTopology M] {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

abbrev CdxAstraV3BWitness
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) :=
  { _w : V0Round1WitnessV2 η_fill Qv hLift S1 S2 //
    (∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
    CdxAstraV3BBodyPaths (M := M) (b := (S1.T l).stage.toThickened.basisA j) (S2.GA l j) (v6StepDKbB Qv) r2bNegOrthoS1) ∧
    (∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
    CdxAstraV3BBodyPaths (M := M) (b := (S1.T l).stage.toThickened.basisB j) (S2.GB l j) (v6StepDKbB Qv) s32cOrthoS1)}

variable {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}

/-- Moving a Pass-1 disk past the Stage-2 bodies, for an actual pair in the raw collar
family. Both the shell bound and the literal vertical corridor enter the frozen Step D. -/
def CdxAstraV3BPass2 (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2) : Prop :=
  ∀ (C0 : Sub32Stage0CleanCaps (extra05_r1CapRadius η_fill)
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2 W)
    (B : S31CStageBRawCollars η_fill Qv hLift S1 S2 W C0) (i : B.Idx),
    let p₀ := (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
    let R := extra05_r2WhitRadius η_fill (r p₀)
    let far : Set M :=
      ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
        let body := if isB then (S2.GB l j).bodyCarrier else (S2.GA l j).bodyCarrier
        if (body ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else body
    ∀ f₁ : Euc 2 → M, ContinuousOn f₁ parabLens2D →
      (∀ p ∈ parabLensBdry2D, f₁ p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
      Disjoint (f₁ '' parabLens2D) (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪ far) →
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f₁ p)) < (1 / 4 : ℝ) * R) →
      ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (9 / 20 : ℝ) * R) ∧
        Disjoint (f '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2) ∧
        (∀ p ∈ parabLens2D, f p ∈ v6StepDKMB Qv W.M_B → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ v6StepDKbB Qv)

/-- A disjoint initial framing gives an empty set of Whitney pairs even after Stage-0
cleanup, which keeps each new framing inside the initial one. -/
theorem cdxAstraV3B_pass2_of_topFraming_disjoint
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2)
    (h : ∀ k t, Disjoint (Set.range (extra05_topCap S2 t).disc.framing)
      (Set.range (W.M_B k).disc.core)) : CdxAstraV3BPass2 W := by
  intro C0 B i
  exact False.elim (Set.disjoint_left.mp (h (B.capBIdx i) (B.topIdx i))
    (C0.hSub_framing _ ((C0.topCap0 _).disc.range_core_subset ⟨B.uPos i, rfl⟩))
    ⟨B.vPos i, (B.hHitPos i).symm⟩)

theorem cdxAstraV3B_finWhitney_of_pass2
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) (hExt : V0Stage1ExtClear S1)
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2)
    (hPass2 : CdxAstraV3BPass2 W) :
    Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2) := by
  obtain ⟨S', hCapClear⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
    η_fill Qv hLift hFull S1 hTorNS S2 W
  have hCorner_pw := hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  obtain ⟨C0, ⟨B⟩⟩ := s31c_stage0_and_stageB_of_witness Qv hLift S1 S2 W
  -- Per-disc Step C: Pass 1 (`hP2`) → Pass 2A `GA` (`hP3`) → Pass 2B `GB` one-pass (`hP4`).
  have hPerDisc : ∀ i : B.Idx,
      let p₀ : M := (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
      ∃ f_core : Euc 2 → M,
        ContinuousOn f_core parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_core p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
        Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2) ∧
        (∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB Qv W.M_B →
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ v6StepDKbB Qv) := by
    intro i
    let p₀ : M := (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
    have hΦ_disj : Disjoint (B.Φ_col i '' Metric.thickening (B.ρ_c i) parabLensBdry4D)
        (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2) :=
      Disjoint.union_right (B.hCol_disj_v0Obs i) (B.hCol_disj_stage1Obs i)
    have hf₀_disj : Disjoint (B.f_raw i '' parabLens2D)
        (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv) :=
      (B.hf_raw_disj_v0Obs i).mono_right
        (Set.union_subset (v0Stage4Obs_noCapBdy_subset_v0Stage4Obs Qv) fun y hy => by
          rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)))
    -- Pass 1 (`P₂`): clear all Stage-1 `S1.T l` + `K_S2_far` inside `< (1/4) * R`, 100% `b_B`-free.
    obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_sh⟩ :=
      Sub32Asm.sub32Asm_P2_pass1Stage1Clear_uncond η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt S2 W S' hCapClear
        p₀ (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i) (B.hΦ_inj i) (B.hΦ_bij i)
        hΦ_disj (B.hCol_shell i) (B.hf_raw_cont i) (B.hf_raw_bdry i) hf₀_disj (B.hf_raw_shell i)
    exact hPass2 C0 B i f₁ hf₁_c hf₁_b hf₁_d hf₁_sh
  choose f_core hf_cont hf_bdry hf_shell hf_disj_s1Obs hf_vert using hPerDisc
  -- Step D (`S31C_02D_StepDFinWhitney4D`): assemble `S31CSub32StepCHandoffFinWhitney` and invoke
  -- `s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff`!
  let H : S31CSub32StepCHandoffFinWhitney η_fill Qv hLift S1 S2 :=
    { M_B0 := W.M_B
      hMB0_collar := W.validMB.hCollar
      hMB0_small := W.validMB.hSmall
      hMB0_outerCollar := W.validMB.hOuterCollarCore
      hMB0_whitney := W.validMB.hWhitneyCore
      hMB0_tor := W.hTor_clear_exact
      hMB0_s2Body := W.hS2Body_clear_exact
      hMB0_finDP := W.hMB_finDP
      hMB0_finCross := W.hMB_finCross
      topCap0 := C0.topCap0
      hTop0_finDP := C0.hTop0_finDP
      hTop0_finCross := C0.hTop0_finCross
      hTop0_small := C0.hTop0_small
      hTop0_ownBranch := C0.hTop0_ownBranch
      hTop0_otherOwn := C0.hTop0_otherOwn
      hTop0_foreignBody := C0.hTop0_foreignBody
      hTop0_ownCollar := C0.hTop0_ownCollar
      hTop0_foreignCollar := C0.hTop0_foreignCollar
      hTop0_clear_neckSlab := C0.hTop0_clear_neckSlab
      hBT_finCross := fun k t => (C0.hTop0_pair k t).finite
      Idx := B.Idx
      topIdx := B.topIdx
      capBIdx := B.capBIdx
      uPos := B.uPos
      uNeg := B.uNeg
      vPos := B.vPos
      vNeg := B.vNeg
      hHitPos := B.hHitPos
      hHitNeg := B.hHitNeg
      hOppSign := B.hOppSign
      hCoverHits := B.hCoverHits
      ρ_c := B.ρ_c
      hρc0 := B.hρc0
      hρc1 := B.hρc1
      Φ_col := B.Φ_col
      hΦ_sm := B.hΦ_sm
      hΦ_inj := B.hΦ_inj
      hΦ_bij := B.hΦ_bij
      φ_F := B.φ_F
      φ_G := B.φ_G
      hφF_cd := B.hφF_cd
      hφF_inv := B.hφF_inv
      hφG_cd := B.hφG_cd
      hφG_inv := B.hφG_inv
      δ_strip := B.δ_strip
      hδs0 := B.hδs0
      hδs_lt := B.hδs_lt
      hφF_pts := B.hφF_pts
      hφG_pts := B.hφG_pts
      hφF_ball := B.hφF_ball
      hφG_ball := B.hφG_ball
      hΦ_sheetF := B.hΦ_sheetF
      hΦ_sheetG := B.hΦ_sheetG
      hF_strip_clean := B.hF_strip_clean
      hG_strip_clean_all := B.hG_strip_clean_global
      hCol_bdry_pw := B.hCol_bdry_pw
      hCol_disj_whitney := fun i l =>
        (B.hCol_disj_fullObs i).mono
          (Set.image_mono (Metric.self_subset_thickening (B.hρc0 i) parabLensBdry4D))
          (fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))
      p₀ := fun i => (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
      f_core := f_core
      hf_cont := hf_cont
      hf_bdry := hf_bdry
      hf_shell := hf_shell
      hf_disj_obs := fun i => (hf_disj_s1Obs i).mono_right (subset_union_left.trans subset_union_left)
      hf_disj_stage1 := fun i l =>
        (hf_disj_s1Obs i).mono_right fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))
      hf_disj_s2Body := fun i l j =>
        (hf_disj_s1Obs i).mono_right fun y hy => by
          right; refine Set.mem_iUnion.mpr ⟨l, ?_⟩
          rcases hy with hA | hB
          · exact Or.inl (Set.mem_iUnion.mpr ⟨j, hA⟩)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)
      hf_disj_collar := fun i l =>
        (hf_disj_s1Obs i).mono_right (s32c_outerCollar_subset_stage1Obstacle Qv hLift S1 S2 l)
      hf_vert_corridor := hf_vert }
  exact s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff H

end

/-- Monotone Stage-1 input and separated caps for the mixed-partner construction. -/
def CdxAstraV3BSupplyFor (I : P1AStage4Round1InvPred) : Prop :=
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
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          I η_fill Qv hLift S1 S2_r1

def CdxAstraV3BSupply : Prop := CdxAstraV3BSupplyFor
  (fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2 =>
    Nonempty (CdxAstraV3BWitness (η_fill := η_fill) Qv hLift S1 S2))

def CdxAstraV3BPass2Supply : Prop := CdxAstraV3BSupplyFor
  (fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2 =>
    ∃ W : V0Round1WitnessV2 η_fill Qv hLift S1 S2, CdxAstraV3BPass2 W)

/-- The analytic step remaining for the seam-and-path witness. The Stage-1 data needed
by the A and B pushouts are in scope. -/
def CdxAstraV3BPathToPass2 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      (∃ ownProbe : S2BOwnBaseProbe Qv hLift,
        ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W3 : CdxAstraV3BWitness (η_fill := η_fill) Qv hLift S1 S2_r1),
        CdxAstraV3BPass2 W3.val

theorem cdxAstraV3B_hP1A_v3_of_pass2_supply
    (hSupply : CdxAstraV3BPass2Supply) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClear, hHalfway, hSep⟩ :=
    swRootWire_sub24MonotoneAngularSupply_uncond η_fill Qv hLift hEx
  obtain ⟨S2_r1, W, hThisPass⟩ :=
    hSupply η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 hClear hHalfway hSep
  obtain ⟨ownProbe, hS1_own⟩ := hClear.1.2.2.2
  obtain ⟨D⟩ := cdxAstraV3B_finWhitney_of_pass2 hEx.toFull ownProbe hS1_own
    hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 W hThisPass
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  obtain ⟨U⟩ := swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W.hBody_small k j).2⟩) sep

  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

theorem cdxAstraV3B_hP1A_v3_of_v3b_supply_and_pass2
    (hSupply : CdxAstraV3BSupply) (hPass2 : CdxAstraV3BPathToPass2) :
    Poincare4DModern.Core.hP1A_v3 := by
  apply cdxAstraV3B_hP1A_v3_of_pass2_supply
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalfway hSep
  obtain ⟨S2, ⟨W⟩⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalfway hSep
  exact ⟨S2, W.val, hPass2 η_fill Qv hLift hFull S1 hClear.1.1.2.1 hClear.1.1.2.2.1
    hClear.1.2.1 hClear.1.2.2.2 S2 W⟩

#print axioms cdxAstraV3B_hP1A_v3_of_pass2_supply
#print axioms cdxAstraV3B_pass2_of_topFraming_disjoint
#print axioms cdxAstraV3B_finWhitney_of_pass2
#print axioms cdxAstraV3B_hP1A_v3_of_v3b_supply_and_pass2

end Poincare4DModern.Core
