import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_30_SelectedWideDirectCapAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `V0_03D_03`: `Frontier_Swarm_V14` Witness-Chain Bridge to Frozen `hP1A_v3`
(`BKKPR15_16Stage4_SwarmP1AF3_V0_03D_03_V14WitnessChainBridge4D`)

Implements `CLAUDE_LEAD_MSG_28.md` §2 directly (with ZERO modification to frozen
`V0CanonicalInv2V3` or `Poincare4DModern.Core.hP1A_v3`, ZERO Pillar 1B assumptions, ZERO
`Cdx24RestoreSeparatedCaps` [retired by Obstruction 19], and ZERO `∀ Body` /
`Sub25SealOutCorBodyCert` 3-factory over-quantification!):

1. **Obstruction-19-Free `Sub2.4` Bridge (`Sub24NarrowShellStepC_ClosedLoc`)**:
   uses `Sub24_06A.sub24_v3_closedLoc_of_narrowShellStepC` directly on unconditionally inhabited
   `V0Stage1ClearV3_ClosedLoc` (`V0_03D_02B.v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond`).
2. **Stage-Aware B–B Separation / Case-A Choice (`V0D03StageAwareCaseAChoice_ClosedLoc`)**:
   given `Nonempty (Extra05Round1SeparatedCapsV2 ...)` and `V0Stage1ClearV3_ClosedLoc`, chooses a
   separated witness `sep'` admitting an all-Case-A `(G, Sel)` (`CdxUltra25BSelectedCaseA sep'`).
   Completely avoids fixed-`sep` perturbation (`CaseASep_04`) and Case-B 4D linking (`OutCor_03`),
   and is immediately implied by `CdxUltra25BInnerCandidateFactory` (proven below) or by BKKPR
   Prop. 16.2 dual-sphere parallel-copy replacement.
3. **Existential Witness-Chain Concrete Case-A Body with `R2BSub25ChildAShellSpecV2`
   (`V0D03CaseABodyWithR2BChildASpecV2`)**:
   for the chosen all-Case-A `(sep, G, Sel)`, existentially constructs ONE concrete selected wide
   Case-A body `D : CdxUltra25SelectedWideBodyData Sel'` together with `R2BSub25ChildAShellSpecV2 D.Body`.
   Already-compiled **`R2B_09C.r2b_09c_sub25_childA_concrete_uncond` (`k = 0`)** IMMEDIATELY
   discharges literal `Extra05ESub25ChildAData D.Body` (ZERO remaining `ChildA` cap-construction
   obligation!).
4. **Concrete Meridian (`ChildB`) Core-and-Entry Cap on THAT Selected Body
   (`V0D03SelectedCaseAChildBOnWideBody`)**:
   supplies `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)` on the exact concrete Case-A
   wide body `D` carrying `R2BSub25ChildAShellSpecV2 D.Body` (immediately implied by any literal
   `Extra05ESub25ChildBData D.Body`, proven below). Also exports the 3-hypothesis collapsed purely
   existential witness chain `V0D03JointCaseAR2BAndChildB` (ZERO `∀ D` quantifier).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Exact `Frontier_Swarm_V14` Witness-Chain Obligations -/

/-- **V14 Slot 2 (`Sub2.5` Stage A — B–B Elimination / Case-A Choice)**:
Stage-aware `ClosedLoc` post-separation choice producing ONE separated witness `sep'` admitting an
all-Case-A `(G, Sel)` (`CdxUltra25BSelectedCaseA sep'`). Completely eliminates fixed-`sep`
perturbation (`CaseASep_04`) and Case-B 4D linking (`OutCor_03`), and subsumes zero-puncture
choices vacuously. -/
def V0D03StageAwareCaseAChoice_ClosedLoc : Prop :=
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
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
        ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
          CdxUltra25BSelectedCaseA sep

/-- **V14 Slot 3 (`Sub2.5` Stage B — Concrete Witness Body with `R2BSub25ChildAShellSpecV2`)**:
Purely existential witness-chain body constructor: given an all-Case-A `(sep, G, Sel)` under
`V0Stage1ClearV3_ClosedLoc`, constructs ONE concrete selected wide Case-A body
`D : CdxUltra25SelectedWideBodyData Sel'` (allowing generic pre-thinning `G'`, `Sel'`) exporting
`R2BSub25ChildAShellSpecV2 D.Body`, which IMMEDIATELY fires already-compiled
`R2B_09C.r2b_09c_sub25_childA_concrete_uncond` (`k = 0`) to construct literal `ChildA`! -/
def V0D03CaseABodyWithR2BChildASpecV2 : Prop :=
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
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∃ (G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel' : Extra05EPunctureSelection G'),
            (∀ p : S2BPuncIdx Sel', (Sel'.partner p.1 p.2).1.2.1.isRight = false) ∧
            ∃ D : CdxUltra25SelectedWideBodyData Sel',
              Nonempty (R2BSub25ChildAShellSpecV2 D.Body)

/-- **V14 Slot 4 (`Sub2.5` Stage C — Concrete Meridian `ChildB` on Selected Wide Case-A Body)**:
Constructs the direct meridian core-and-entry cap `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`
on the concrete selected wide Case-A body `D` carrying `R2BSub25ChildAShellSpecV2 D.Body`
(with full `D.V`, `D.W`, `D.hTight`, `D.hOpenExt`, `D.GN`, `D.hOuterExt`, closed `D.B`, exact
`cdxUltra25_widePinchedA` `bB`, and `V0Stage1ClearV3_ClosedLoc` — ZERO `∀ Body` over-quantification!). -/
def V0D03SelectedCaseAChildBOnWideBody : Prop :=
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
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∀ (D : CdxUltra25SelectedWideBodyData Sel),
            R2BSub25ChildAShellSpecV2 D.Body →
            ∀ x (j : Fin (D.B.branch x).g),
              CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

/-- **Collapsed 3-Hypothesis Existential Witness Chain (`V0D03JointCaseAR2BAndChildB`)**:
Purely existential version combining Slots 3 & 4 onto ONE chosen `(G', Sel', D)` with ZERO `∀ D`
quantifier (in case `ChildB` ever requires an additional reservation field on `D`). -/
def V0D03JointCaseAR2BAndChildB : Prop :=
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
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∃ (G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel' : Extra05EPunctureSelection G')
            (D : CdxUltra25SelectedWideBodyData Sel'),
            Nonempty (R2BSub25ChildAShellSpecV2 D.Body) ∧
            ∀ x (j : Fin (D.B.branch x).g),
              CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

/-! ## Section 2: Helper Adapters & Witness-Chain Assembly to Untouched Frozen `hP1A_v3` -/

section WitnessChainAssembly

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

/-- Any literal `Extra05ESub25ChildAData D.Body` (e.g. produced unconditionally by `R2B_09C`!)
yields `CdxUltra25WideCoreEntryCap` on every longitude attachment of `D.B`. -/
theorem v0d03_wideChildA_of_literal
    (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Extra05ESub25ChildAData D.Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (D.B.branch x).g) :
    CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j) := by
  let k := (D.f x).symm j
  have he : (D.Body.branch x).bA k = (D.B.branch x).bA j := by
    simpa only [k, Equiv.apply_symm_apply] using (D.hSelected x k).1
  rw [← he]
  let C := A.CA x k
  have hExt := A.hOpen_disj_ext x k
  have hBody (y) := D.hEnv y ▸ A.hOpen_disj_body x k y
  have hOpen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (cdxUltra25_directChildCarrierObs D.B x) :=
    ((((disjoint_iUnion_right.mpr hBody).union_right
      (disjoint_iUnion_right.mpr (A.hOpen_disj_stage1 x k))).union_right
      (hExt.mono_right (cdx25p1_localFillGrope_sub_ext x.1))).union_right
      (hExt.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 x.1))).union_right
      (disjoint_iUnion_right.mpr fun l =>
        hExt.mono_right (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 l.2.symm))
  refine ⟨C, A.hFin x k, cdx25p1_literal_childA_good A x k, hOpen.mono_left ?_,
    1 / 2, by norm_num, by norm_num, hOpen.mono_left (Set.image_mono (by exact fun _ hp => hp.2))⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩

/-- Any literal `Extra05ESub25ChildBData D.Body` immediately yields `CdxUltra25WideCoreEntryCap`
on every meridian attachment of `D.B` (matching V14 Slot 4). -/
theorem v0d03_wideChildB_of_literal
    (D : CdxUltra25SelectedWideBodyData Sel)
    (B : Extra05ESub25ChildBData D.Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (D.B.branch x).g) :
    CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j) := by
  let k := (D.f x).symm j
  have he : (D.Body.branch x).bB k = (D.B.branch x).bB j := by
    simpa only [k, Equiv.apply_symm_apply] using (D.hSelected x k).2.1
  rw [← he]
  let C := B.CB x k
  have hExt := B.hOpen_disj_ext x k
  have hBody (y) := D.hEnv y ▸ B.hOpen_disj_body x k y
  have hOpen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (cdxUltra25_directChildCarrierObs D.B x) :=
    ((((disjoint_iUnion_right.mpr hBody).union_right
      (disjoint_iUnion_right.mpr (B.hOpen_disj_stage1 x k))).union_right
      (hExt.mono_right (cdx25p1_localFillGrope_sub_ext x.1))).union_right
      (hExt.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 x.1))).union_right
      (disjoint_iUnion_right.mpr fun l =>
        hExt.mono_right (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 l.2.symm))
  refine ⟨C, B.hFin x k, cdx25p1_literal_childB_good B x k, hOpen.mono_left ?_,
    1 / 2, by norm_num, by norm_num, hOpen.mono_left (Set.image_mono (by exact fun _ hp => hp.2))⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩

/-- Plugs already-compiled `R2B_09C.r2b_09c_sub25_childA_concrete_uncond` (`k = 0`) + direct
meridian `ChildB` core-and-entry caps on the SAME concrete `D` into literal `V0Round1WitnessV3`. -/
theorem v0d03_round1_of_r2bV2_and_childB
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Spec : R2BSub25ChildAShellSpecV2 D.Body)
    (hB : ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2) := by
  obtain ⟨A⟩ := r2b_09c_sub25_childA_concrete_uncond Qv hLift hFull outCaps probe hε hεA
    S1 hClear sep G D.Body Spec
  exact cdxUltra25_round1_of_wide_coreEntry probe hClear D.B
    (v0d03_wideChildA_of_literal D A) hB

end WitnessChainAssembly

/-- Adapter: `CdxUltra25BInnerCandidateFactory` immediately discharges V14 Slot 2! -/
theorem v0d03_stageAwareCaseAChoice_of_innerCandidate
    (hInner : CdxUltra25BInnerCandidateFactory) :
    V0D03StageAwareCaseAChoice_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc _ _ _ _ S1 _ hSep
  exact cdxUltra25B_postSeparation_caseA_of_inner_candidate hInner η_fill Qv hLift hFull oc S1 hSep

/-- Combines V14 Slot 3 (`V0D03CaseABodyWithR2BChildASpecV2`) and V14 Slot 4
(`V0D03SelectedCaseAChildBOnWideBody`) into `V0D03JointCaseAR2BAndChildB`. -/
theorem v0d03_jointCaseAR2BAndChildB_of_bodyR2B_and_childB
    (hBodyR2B : V0D03CaseABodyWithR2BChildASpecV2)
    (hChildB : V0D03SelectedCaseAChildBOnWideBody) :
    V0D03JointCaseAR2BAndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClearCL sep G Sel hCaseA
  obtain ⟨G', Sel', hCaseA', D, ⟨Spec⟩⟩ :=
    hBodyR2B η_fill Qv hLift hFull oc probe hε hεA S1 hClearCL sep G Sel hCaseA
  exact ⟨G', Sel', D, ⟨Spec⟩,
    hChildB η_fill Qv hLift hFull oc probe hε hεA S1 hClearCL sep G' Sel' hCaseA' D Spec⟩

/-- Combines ANY `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc` + V14 Slot 2 into
`CdxUltra25BSub24ClosedLocWithChoice CdxUltra25BSelectedCaseAPred`. -/
theorem v0d03_sub24ClosedLoc_caseAChoice
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc) :
    CdxUltra25BSub24ClosedLocWithChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, hBuild⟩ := h24 η_fill Qv hLift hFull oc probe
  refine ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, ?_⟩
  intro ε hε hεA S1 hClearCL F pair Z_slab hZs_cl hZs_disj hZs_disc
  exact hCaseA η_fill Qv hLift hFull oc probe hε hεA S1
    (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClearCL)
    (hBuild hε hεA S1 hClearCL pair Z_slab hZs_cl hZs_disj hZs_disc)

/-- Discharges `CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BSelectedCaseAPred` from
`V0D03JointCaseAR2BAndChildB` (using unconditionally compiled `R2B_09C` `ChildA` `k = 0`!). -/
theorem v0d03_sub25ClosedLoc_of_jointCaseAR2BAndChildB
    (hJoint : V0D03JointCaseAR2BAndChildB) :
    CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClearCL sep hSelA
  obtain ⟨G, Sel, hCaseA⟩ := hSelA
  obtain ⟨G', Sel', D, ⟨Spec⟩, hB⟩ :=
    hJoint η_fill Qv hLift hFull oc probe hε hεA S1 hClearCL sep G Sel hCaseA
  exact v0d03_round1_of_r2bV2_and_childB hFull probe hε hεA hClearCL.1.1 D Spec hB

/-- **Master 3-Hypothesis Witness-Chain Bridge to Untouched Frozen `hP1A_v3`** (arbitrary `Sub2.4`
`ClosedLoc` + Stage-Aware Case-A Choice + Joint Existential `Body+R2B_09C+ChildB`):
ZERO `Cdx24RestoreSeparatedCaps`, ZERO `∀ Body` / `Sub25SealOutCorBodyCert`, ZERO `Inv2` edits! -/
theorem v0d03_hP1A_v3_of_sub24ClosedLoc_three_witness_chain
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D03JointCaseAR2BAndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_closedLoc_choice
    (v0d03_sub24ClosedLoc_caseAChoice h24 hCaseA)
    (v0d03_sub25ClosedLoc_of_jointCaseAR2BAndChildB hJoint)

/-- **Master 4-Hypothesis Witness-Chain Bridge to Untouched Frozen `hP1A_v3`** (arbitrary `Sub2.4`
`ClosedLoc` + Stage-Aware Case-A Choice + Concrete `Body+R2B_09C` + Concrete `ChildB` on THAT `D`). -/
theorem v0d03_hP1A_v3_of_sub24ClosedLoc_four_witness_chain
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hBodyR2B : V0D03CaseABodyWithR2BChildASpecV2)
    (hChildB : V0D03SelectedCaseAChildBOnWideBody) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d03_hP1A_v3_of_sub24ClosedLoc_three_witness_chain h24 hCaseA
    (v0d03_jointCaseAR2BAndChildB_of_bodyR2B_and_childB hBodyR2B hChildB)

/-- **Primary `Frontier_Swarm_V14` 4-Slot Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Plugs Obstruction-19-free `Sub24NarrowShellStepC_ClosedLoc` (`Sub24_06A`), Stage-Aware Case-A Choice,
Existential Concrete Case-A Body with `R2BSub25ChildAShellSpecV2` (`R2B_09C` `ChildA` `k = 0` already
wired!), and Concrete Meridian `ChildB` on THAT Body directly into untouched frozen `hP1A_v3`! -/
theorem v0d03_hP1A_v3_of_narrowShell_four_witness_chain
    (hSub24_narrow : Sub24NarrowShellStepC_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hBodyR2B : V0D03CaseABodyWithR2BChildASpecV2)
    (hChildB : V0D03SelectedCaseAChildBOnWideBody) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d03_hP1A_v3_of_sub24ClosedLoc_four_witness_chain
    (sub24_v3_closedLoc_of_narrowShellStepC hSub24_narrow) hCaseA hBodyR2B hChildB

/-- **Collapsed `Frontier_Swarm_V14` 3-Slot Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Purely existential `Sub2.5` witness chain (`Sub24NarrowShellStepC_ClosedLoc` + Stage-Aware Case-A
Choice + Joint Existential `Body+R2B_09C+ChildB`) with ZERO `∀ D` quantifier! -/
theorem v0d03_hP1A_v3_of_narrowShell_three_witness_chain
    (hSub24_narrow : Sub24NarrowShellStepC_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D03JointCaseAR2BAndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d03_hP1A_v3_of_sub24ClosedLoc_three_witness_chain
    (sub24_v3_closedLoc_of_narrowShellStepC hSub24_narrow) hCaseA hJoint

#print axioms v0d03_wideChildA_of_literal
#print axioms v0d03_wideChildB_of_literal
#print axioms v0d03_round1_of_r2bV2_and_childB
#print axioms v0d03_stageAwareCaseAChoice_of_innerCandidate
#print axioms v0d03_jointCaseAR2BAndChildB_of_bodyR2B_and_childB
#print axioms v0d03_sub24ClosedLoc_caseAChoice
#print axioms v0d03_sub25ClosedLoc_of_jointCaseAR2BAndChildB
#print axioms v0d03_hP1A_v3_of_sub24ClosedLoc_three_witness_chain
#print axioms v0d03_hP1A_v3_of_sub24ClosedLoc_four_witness_chain
#print axioms v0d03_hP1A_v3_of_narrowShell_four_witness_chain
#print axioms v0d03_hP1A_v3_of_narrowShell_three_witness_chain

end Poincare4DModern.Core
