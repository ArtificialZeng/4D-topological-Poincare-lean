import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_61_StageAwareCleanSurgery4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_62_SelectedTaperSphereChain4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ChildAEntryAudit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_58_V15SelectedChildB4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_65_ReservedPositiveRegularExit4D

/-!
# CaseASep Module 07: `Frontier_Swarm_V15` & GPT Single-Hypothesis Habitability Audit
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D`)

Slot #2 Attacker audit (`CLAUDE_LEAD_MSG_28 §2.1–2.2`, BKKPR Ch. 16 Prop. 16.2, GPT Review Directive)
built on `CaseASep_07A_WidePlanCaseACollapse4D`:
1. **Unified 10-Target Refutation (`Section 1`)**: Combining `CaseASep_07A`'s unconditional
   `caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA` with `CdxUltra25B_61`'s Stage-1 B-boundary
   wall-crossing and self-plumbing obstructions, ANY admissible `ClosedLoc` Stage-1 input carrying a
   `Sub25BInjGlobalWallCrossingCert` or `Sub25BInjGlobalSelfPlumbingCert` simultaneously refutes ALL
   10 active GPT / V15 Slot 2 / B-separation targets:
   - GPT single-hypothesis target `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred`,
   - V15 Slot 2 `V0D03StageAwareCaseAChoice_ClosedLoc`,
   - `NoPuncturesOrCaseAPred`, `SeamComponentPred`, `VisibleComponentPred`,
   - `SelectedTaperMeridiansPred`, `SelectedTaperSphereAnnuliPred`,
   - `SelectedCleanWhitneyChoice` (plus `Sub25BInjCleanBBWhitneyData` inner-slab self-defeat),
   - `CdxUltra25BInnerCandidateFactory` & `CdxAstra25RelativeWhitneyData` choice.
2. **V15 Slot 3/4 Positive-Genus Same-`Body` Coexistence Witness & `SpecV3` Audit (`Section 2`)**:
   Constructs ONE concrete positive-genus selected wide body `D` (`0 < (D.B.branch p.1).g`) carrying
   `Sub25SealOutCorBodyCert D.Body`, reserved `Cdx25P1` `ChildA` corridor, full regular `ChildB`
   meridian departure, punctured dual sphere `Sph'`, radial-tapered `ChildB` exit, and sphere-to-base
   `ChildB` turn annulus simultaneously, while recording the opposite-cap thinning requirement of
   `R2BSub25ChildAShellSpecV3`.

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

/-! ## Section 1: Unified Refutation of ALL 10 Active GPT / V15 Slot 2 / B-Separation Targets -/

section UnifiedBsepRefutation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **Master Target-Collapse Theorem**: At ANY admissible `ClosedLoc` Stage-1 configuration with
`Nonempty NoPar` and `Nonempty sep`, EVERY ONE of the 10 active GPT / V15 Slot 2 / B-separation
targets forces `∃ sep, CdxUltra25BSelectedCaseA sep`. -/
theorem caseASep_active_targets_collapse_to_reselectedCaseA
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hNoPar : Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1))
    (hSep : Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)) :
    let Goal := ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
      CdxUltra25BSelectedCaseA sep
    (CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred → Goal) ∧
    (V0D03StageAwareCaseAChoice_ClosedLoc → Goal) ∧
    (CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred → Goal) ∧
    (CdxUltra25BClosedLocRestoreChoice CdxUltra25BSeamComponentPred → Goal) ∧
    (CdxUltra25BClosedLocRestoreChoice CdxUltra25BVisibleComponentPred → Goal) ∧
    (CdxUltra25BClosedLocPostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred → Goal) ∧
    (CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedTaperSphereAnnuliPred → Goal) ∧
    (CdxUltra25BSelectedCleanWhitneyChoice → Goal) ∧
    (CdxUltra25BInnerCandidateFactory → Goal) ∧
    (CdxUltra25BPostSeparationChoice
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => Nonempty (CdxAstra25RelativeWhitneyData sep)) → Goal) := by
  dsimp only
  have hNoPuncOrCaseA : CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred →
      ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1, CdxUltra25BSelectedCaseA sep := by
    intro h
    obtain ⟨sep, hReady⟩ := h η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
    rcases hReady with ⟨G, Sel, hEmpty⟩ | hCaseA
    · refine ⟨sep, G, Sel, fun p => ?_⟩
      exact False.elim ((Finset.eq_empty_iff_forall_notMem.mp (hEmpty p.1)) p.2.1 p.2.2)
    · exact ⟨sep, hCaseA⟩
  have hSeam : CdxUltra25BClosedLocRestoreChoice CdxUltra25BSeamComponentPred →
      ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1, CdxUltra25BSelectedCaseA sep :=
    fun h => hNoPuncOrCaseA (cdxUltra25B_joint_restore_caseA_of_seamComponents h)
  have hVis : CdxUltra25BClosedLocRestoreChoice CdxUltra25BVisibleComponentPred →
      ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1, CdxUltra25BSelectedCaseA sep := by
    intro h
    apply hSeam
    intro η' M' _ _ _ _ r' K' ι' P' Qv' hLift' hFull' oc' probe' ε' hε' hεA' S1' hClear' hNoPar'
    obtain ⟨sep, hReady⟩ := h η' Qv' hLift' hFull' oc' probe' hε' hεA' S1' hClear' hNoPar'
    exact ⟨sep, (cdxUltra25B_seamOverlap_components_iff sep).mp
      ((cdxUltra25B_visibleOverlap_components_iff sep).mpr hReady)⟩
  have hInner : CdxUltra25BInnerCandidateFactory →
      ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1, CdxUltra25BSelectedCaseA sep :=
    fun h => cdxUltra25B_postSeparation_caseA_of_inner_candidate h η_fill Qv hLift hFull oc S1 hSep
  refine ⟨?_, ?_, hNoPuncOrCaseA, hSeam, hVis, ?_, ?_, ?_, hInner, ?_⟩
  · intro h
    obtain ⟨sep, hReady⟩ := h η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
    exact ⟨sep, caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA hReady⟩
  · intro h
    exact h η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep
  · intro h
    exact cdxUltra25B_stageAwareCaseA_of_joint_taperMeridians h
      η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep
  · intro h
    obtain ⟨sep, hReady⟩ := h η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
    exact ⟨sep, cdxUltra25B_selectedCaseA_of_taperMeridians
      (cdxUltra25B_selected_taperMeridians_of_sphereAnnuli hReady)⟩
  · intro h
    exact cdxUltra25B_stageAwareCaseAChoice_of_selectedCleanWhitney h
      η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep
  · intro h
    exact hInner (cdxAstra25_factory_iff_relative_whitney_choice.mpr h)

/-- **Dedicated Refutation of GPT's Single-Hypothesis Target (Wall-Crossing)**:
Takes ONLY `hNoPar` + a Stage-1 B-boundary `Sub25BInjGlobalWallCrossingCert`. -/
theorem caseASep_refute_GPT_singleHyp_of_wallCrossing
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hNoPar : Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1))
    {kx ky : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus} {jy : Fin (S1.T ky).stage.toThickened.genus}
    (hne : (⟨kx, jx⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨ky, jy⟩)
    (H : Sub25BInjGlobalWallCrossingCert ((S1.T kx).stage.toThickened.basisB jx)
      ((S1.T ky).stage.toThickened.basisB jy) (s2bZopen Qv S1))
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx)) ∧ S1.isParTorus ky (jy.cast (hG_eq ky))) :
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred := by
  intro hGPT
  obtain ⟨sep, hReady⟩ := hGPT η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
  exact cdxUltra25B_no_reselectedCaseA_of_wallCrossing hne H hpar
    ⟨sep, caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA hReady⟩

/-- **Dedicated Refutation of GPT's Single-Hypothesis Target (Self-Plumbing)**:
Takes ONLY `hNoPar` + a Stage-1 B-boundary `Sub25BInjGlobalSelfPlumbingCert`. -/
theorem caseASep_refute_GPT_singleHyp_of_selfPlumbing
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hNoPar : Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1))
    {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus}
    (H : Sub25BInjGlobalSelfPlumbingCert ((S1.T kx).stage.toThickened.basisB jx) (s2bZopen Qv S1))
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx))) :
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred := by
  intro hGPT
  obtain ⟨sep, hReady⟩ := hGPT η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
  exact cdxUltra25B_no_reselectedCaseA_of_selfPlumbing H hpar
    ⟨sep, caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA hReady⟩

/-- **Simultaneous 10-Target Refutation (Wall-Crossing)** on any `ClosedLoc` Stage-1 input. -/
theorem caseASep_refute_all_ten_targets_of_wallCrossing
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hNoPar : Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1))
    (hSep : Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1))
    {kx ky : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus} {jy : Fin (S1.T ky).stage.toThickened.genus}
    (hne : (⟨kx, jx⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨ky, jy⟩)
    (H : Sub25BInjGlobalWallCrossingCert ((S1.T kx).stage.toThickened.basisB jx)
      ((S1.T ky).stage.toThickened.basisB jy) (s2bZopen Qv S1))
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx)) ∧ S1.isParTorus ky (jy.cast (hG_eq ky))) :
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred ∧
    ¬ V0D03StageAwareCaseAChoice_ClosedLoc ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BSeamComponentPred ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BVisibleComponentPred ∧
    ¬ CdxUltra25BClosedLocPostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedTaperSphereAnnuliPred ∧
    ¬ CdxUltra25BSelectedCleanWhitneyChoice ∧ ¬ CdxUltra25BInnerCandidateFactory ∧
    ¬ CdxUltra25BPostSeparationChoice
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => Nonempty (CdxAstra25RelativeWhitneyData sep)) := by
  have hNo := cdxUltra25B_no_reselectedCaseA_of_wallCrossing (oc := oc) (η_fill := η_fill) hne H hpar
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    caseASep_active_targets_collapse_to_reselectedCaseA hFull probe hε hεA hClear hNoPar hSep
  exact ⟨fun x => hNo (h1 x), fun x => hNo (h2 x), fun x => hNo (h3 x), fun x => hNo (h4 x),
    fun x => hNo (h5 x), fun x => hNo (h6 x), fun x => hNo (h7 x), fun x => hNo (h8 x),
    fun x => hNo (h9 x), fun x => hNo (h10 x)⟩

/-- **Simultaneous 10-Target Refutation (Self-Plumbing)** on any `ClosedLoc` Stage-1 input. -/
theorem caseASep_refute_all_ten_targets_of_selfPlumbing
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hNoPar : Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1))
    (hSep : Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1))
    {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus}
    (H : Sub25BInjGlobalSelfPlumbingCert ((S1.T kx).stage.toThickened.basisB jx) (s2bZopen Qv S1))
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx))) :
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred ∧
    ¬ V0D03StageAwareCaseAChoice_ClosedLoc ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BSeamComponentPred ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BVisibleComponentPred ∧
    ¬ CdxUltra25BClosedLocPostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedTaperSphereAnnuliPred ∧
    ¬ CdxUltra25BSelectedCleanWhitneyChoice ∧ ¬ CdxUltra25BInnerCandidateFactory ∧
    ¬ CdxUltra25BPostSeparationChoice
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => Nonempty (CdxAstra25RelativeWhitneyData sep)) := by
  have hNo := cdxUltra25B_no_reselectedCaseA_of_selfPlumbing (oc := oc) (η_fill := η_fill) H hpar
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    caseASep_active_targets_collapse_to_reselectedCaseA hFull probe hε hεA hClear hNoPar hSep
  exact ⟨fun x => hNo (h1 x), fun x => hNo (h2 x), fun x => hNo (h3 x), fun x => hNo (h4 x),
    fun x => hNo (h5 x), fun x => hNo (h6 x), fun x => hNo (h7 x), fun x => hNo (h8 x),
    fun x => hNo (h9 x), fun x => hNo (h10 x)⟩

/-- **Inner-to-Outer Slab Self-Defeat of `Sub25BInjCleanBBWhitneyData`**:
Any strict-inner B-cap hit with the swept outer B-slab renders `Sub25BInjCleanBBWhitneyData sep`
empty (wrapping `CdxAstra25_InnerObstruction4D.cdxAstra25_whitney_requires_initial_slab_clearance`). -/
theorem caseASep_no_cleanBBWhitney_of_inner_hits_outerBSlab
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (x : Sub25BInjParBIdx S1 sep.hG_eq) (u : ClosedD2) (hu : ‖u.1‖ < 1 / 2)
    (hit : (sub25BInjCapB sep x).disc.core u ∈ sub25BInjOuterBSlabUnion Qv) :
    IsEmpty (Sub25BInjCleanBBWhitneyData sep) :=
  ⟨fun D => cdxAstra25_whitney_requires_initial_slab_clearance D x u hu hit⟩

end UnifiedBsepRefutation

/-! ## Section 2: V15 Slot 3/4 Same-`Body` Positive-Genus Coexistence Witness & `SpecV3` Audit -/

section V15SameBodyPositiveGenusAudit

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
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- **V15 Positive-Genus Same-`Body` Coexistence Witness (`ChildA` Corridor + `ChildB` Exit/Taper/Turn)**:
On ANY legal `ClosedLoc` all-Case-A `(sep, G, Sel)` carrying a positive puncture `p : S2BPuncIdx Sel`
(and `hDual : S31CSub25DualSpherePieceV2`), constructs ONE concrete positive-genus selected wide body
`D : CdxUltra25SelectedWideBodyData Sel'` (`0 < (D.B.branch p.1).g`) delivering SIMULTANEOUSLY on
THAT SAME `D`:
1. `Nonempty (Sub25SealOutCorBodyCert D.Body)`,
2. Reserved `Cdx25P1` `ChildA` interior corridor disjoint from `⋃ x, (D.Body.branch x).bodyEnv`,
3. Full regular `ChildB` meridian departure `E` matching `((D.Body.branch p.1).bB i).map`,
4. Punctured dual sphere `Sph'` on `⋃ y, (D.B.branch y).bodyEnv`,
5. Radial-tapered `ChildB` exit `Cdx25BWideExitReady D.B p.1 (D.f p.1 i) Sph' d_tap`, AND
6. Regular sphere-to-base `ChildB` turn annulus `C_turn` from `Sph'.b_punc` onto the retained base. -/
theorem caseASep_v15_positive_genus_sameBody_coexistence
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel)
    (hDual : S31CSub25DualSpherePieceV2)
    (z_dir : BoundaryS1) {T : ℝ} (hT : 0 < T)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1) :
    ∃ (δ lo hi : Qv.Q.S.κ → ℝ),
      (∀ m, 0 < δ m ∧ δ m ≤ 1 / 8 ∧ max (a m) (3 / 4 : ℝ) ≤ lo m ∧ lo m < hi m ∧ hi m < 1) ∧
      ∃ (G' : Cdx25p1CorridorGenericFamily sep)
        (hr : ∀ x, G.r_col x ≤ G'.r_col x)
        (hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core)
        (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc),
        let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
        ∃ (D : CdxUltra25SelectedWideBodyData Sel')
          (i : Fin (D.Body.branch p.1).genus),
          cdx25p1_selectedPunc D p.1 i = (show S2BPuncIdx Sel' from p) ∧
          0 < (D.B.branch p.1).g ∧
          Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
          Disjoint (⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m))
            (⋃ x, (D.Body.branch x).bodyEnv) ∧
          (∃ (E : Cdx25B2RegularAnnulus M),
            (∀ q : attachingRegion,
              E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                ((D.Body.branch p.1).bB i).map q) ∧
            Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B p.1)) ∧
          (let j := D.f p.1 i
           let t := s2bParBranchTorusIdx (Sel'.partner p.1 ((D.B.branch p.1).puncEquiv j)).1
           ∃ (U_mer : Set M)
             (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv) t.1)
             (d_tap : ℝ) (C_turn : Cdx25B2RegularAnnulus M),
             IsOpen U_mer ∧ (S1.T t.1).stage.toThickened.thickening ⊆ U_mer ∧
             Cdx25BWideExitReady D.B p.1 j Sph' d_tap ∧
             (∀ q : attachingRegion, C_turn.F (handleToEuc4 q.1) = Sph'.b_punc.map q) ∧
             C_turn.F '' cdx25B_annulus ⊆ U_mer ∪ (Qv.Q.cornerChart t.1).chart.imgBall ∧
             Disjoint (C_turn.F '' cdx25B_annulus)
               (stage3WhitneyObstacle P Qv.Q.S.F' ∪ (⋃ y, (D.B.branch y).bodyEnv) ∪
                 (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
                 (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))) := by
  obtain ⟨δ, lo, hi, hBand, G', hr, hc, hm, D, i, hi_eq, hg_pos, hCert, hCorr,
      d, E, _, _, _, hE_out, hE_car, _, _⟩ :=
    cdx25B_reserved_positive_regular_exit hFull probe hClear hCaseA p lam a hlam ha
  let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
  let j := D.f p.1 i
  let t := s2bParBranchTorusIdx (Sel'.partner p.1 ((D.B.branch p.1).puncEquiv j)).1
  obtain ⟨Sph⟩ := cdx25B_wide_dualSphereV2_on_body hDual D.B hFull probe hClear.1 t.1
  obtain ⟨U_mer, hU_open, hU_sub, _, Sph', _, _, A, hA⟩ :=
    cdx25B_wide_turn_ready D.B hFull probe hClear.1 p.1 j Sph z_dir hT
  obtain ⟨d_tap, hExitReady, _, _, _, _, _⟩ := cdx25B_wide_exit_taper_ready D.B p.1 j Sph'
  obtain ⟨_, _, _, _, C_turn, _, _, _, _, _, _, hTurn_in, _, hTurn_img, _, _, hTurn_obs, _⟩ :=
    cdx25B_carrier_base_turn_exists A hA
  exact ⟨δ, lo, hi, hBand, G', hr, hc, hm, D, i, hi_eq, hg_pos, hCert, hCorr,
    ⟨E, hE_out, hE_car⟩, ⟨U_mer, Sph', d_tap, C_turn, hU_open, hU_sub, hExitReady,
      hTurn_in, hTurn_img, hTurn_obs⟩⟩

/-- **V15 `SpecV3` Opposite-Cap Thinning Requirement Audit**:
While V15 `R2BSub25ChildAShellSpecV3` eliminates the vacuity defect of retired V14 `SpecV2`, any
positive-genus `SpecV3` witness MUST thin the opposite generic cap `G.C (s2bOppBranch target)`
strictly below radius `1 - c_Lam / 64`. -/
theorem caseASep_specV3_opposite_thinning_audit
    (Body : Extra05ESub25BodyData G) (S : R2BSub25ChildAShellSpecV3 Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
    let y := s2bOppBranch ((Body.branch x).target j)
    ∃ p : StandardHandle, ‖(p.1 : Euc 2)‖ = 1 - (S.entryBundle x j).c_Lam / 64 ∧
      ((p.2 : Euc 2) 0 = 8 * S.τ_star x j) ∧
      (G.C y).disc.framing p ∉ ⋃ z, (Body.branch z).bodyEnv :=
  cdxAstra25_specV3_requires_opposite_cap_thinning Body S x j

end V15SameBodyPositiveGenusAudit

#print axioms caseASep_active_targets_collapse_to_reselectedCaseA
#print axioms caseASep_refute_GPT_singleHyp_of_wallCrossing
#print axioms caseASep_refute_GPT_singleHyp_of_selfPlumbing
#print axioms caseASep_refute_all_ten_targets_of_wallCrossing
#print axioms caseASep_refute_all_ten_targets_of_selfPlumbing
#print axioms caseASep_no_cleanBBWhitney_of_inner_hits_outerBSlab
#print axioms caseASep_v15_positive_genus_sameBody_coexistence
#print axioms caseASep_specV3_opposite_thinning_audit

end Poincare4DModern.Core
