import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_01_TargetAndUncondExport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_01_ClosersAndAudit

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Top-Down Stage-4 Reduction (`BKKPR15_16Stage4_SwarmP1AExtra_03_Stage4Reduction4D`)

Implements Claude Lead Msg 10 §3.8 (`coord_lead/W2/CLAUDE_LEAD_MSG_10.md`) and incorporates all
audited obstruction fixes from `SwarmP1AV6Attack_01_AuditAndObstructions4D` (Obstructions 7A/7B,
Obstruction 8, Obstructions 9A–9D, and the 54x scale-budget gap):

- **NO `v7` interface version churn**: completely parametric over ANY decoupled Stage-3 extra
  predicate `Extra : P1AStage3ExtraPred` (instantiated below to Claude-gated
  `SwarmP1AStage3ExtraCore` and reused unchanged for strengthened `SwarmP1AStage3ExtraFull`).
- **NO wide-shell dependency** (`SwarmV5Geom.V5GeomWideShellSpec` is NOT traversed, avoiding
  Obstructions 9A–9D completely).
- **NO 54x `stage4LoopFillRadius_A3` weakening**: operates directly on `Qv` at native
  `stage4TwoRoundEta_v4 η_fill` (`≤ chain3(swarmTwoRoundTopCapRadius)`).
- **Witness-chain invariant `Inv2 : P1AStage4Round1InvPred`** (zero over-quantification over
  arbitrary Round-1 handoffs `S2_r1`; if Round-2 needs extra invariants carried from Round-1, only
  `Inv2` is strengthened, never the interface version).

## Six Named Stage-4 Sublemmas (4/6 Already Discharged by Compiled V5 Closers, 2/6 Open)
1. `P1AStage4Sub1_Stage1NeckHandoff` — Stage-1 neck handoff avoiding closed `Z_extra` within `ε > 0`
   (**CLOSED unconditionally** via `SwarmV5Geom.swarmV5Geom_stage1_exactClear_avoiding_closed`).
2. `P1AStage4Sub2_Round1BranchHandoff Extra Inv2` — **OPEN** (lane `f3-s2`): selects closed
   `Z_extra` (avoiding Whitney cores & outer collars, fixing Obstructions 7A/9B/9C) and `ε > 0`,
   and builds Round-1 Stage-2 branch handoff `S2_r1` satisfying `Inv2` (default `P1AStage4Round1CleanInv`:
   body carriers avoid every `swarmRound2ModelExactNeckAndSlab Qv k`, fixing Obstruction 9D).
3. `P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2` — **OPEN** (lane `f3-r2`): proves **existence**
   of `SwarmV5.SwarmRound2ExactCoreUpdateData` on `(S1, S2_r1)` given `Extra` and `Inv2`.
4. `P1AStage4Sub4_Round2ContractionSpheres` — Round-2 top-cap normal thinning & exact contraction
   spheres (**CLOSED unconditionally** via `SwarmV5.swarm_round2Prod_replaceTopCaps_and_exactContraction`).
5. `P1AStage4Sub5_BasisAttachmentsAndPieceControl` — `Stage2BasisAttachments` +
   `Prop16_2GropePieceControl` + tight diameter control
   (**CLOSED unconditionally** via `SwarmV5.swarm_guide_stage2_and_pieceControl`).
6. `P1AStage4Sub6_FreshDualData` — `P1AStage4FreshDualData` from disjoint contraction spheres
   (**CLOSED unconditionally** via `SwarmV5.swarm_twoRound_freshDual_unconditional_of_disjoint_spheres`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage4NamedSublemmas

/-- Bundled `P1AStage3ExtraPred` alias for Claude-gated `SwarmP1AStage3ExtraCore` (zero change to `01`). -/
abbrev SwarmP1AStage3ExtraCorePred : P1AStage3ExtraPred :=
  fun η_fill _ _ _ _ _ _ _ _ P Qv hLift => SwarmP1AStage3ExtraCore η_fill P Qv hLift

/-- Extensible witness-chain invariant passed from Round-1 (`Sub2`) into Round-2 (`Sub3`),
preventing over-quantification over arbitrary `SwarmTorusStage2BranchHandoff` witnesses. -/
abbrev P1AStage4Round1InvPred : Type 1 :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
    SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill) → Prop

/-- Minimal necessary exact-neck/slab body-clearance invariant on a Round-1 Stage-2 branch handoff
`S2_r1` (uses post-puncture `bodyCarrier`, avoiding Obstruction 9D's unpunctured `coarseBodyEnv`). -/
def P1AStage4Round1CleanInv : P1AStage4Round1InvPred :=
  fun _ _ _ _ _ _ _ _ _ _ Qv _ S1 S2_r1 =>
    ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
      Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∧
      Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)

/-- Combined clearance predicate satisfied by every Stage-1 neck handoff `S1` constructed avoiding
a pre-declared closed obstacle `Z_extra` within offset margin `ε`. -/
def P1AStage4Stage1Clear
    {η : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (Z_extra : Set M)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  (∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
    let l := S1.parTorusLabel x.1 x.2.1 x.2.2
    let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
    let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
    0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
    |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
    |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) ∧
  (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
    (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
  SwarmV5.SwarmOblig2BStage1KindClear S1 ∧
  SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 Z_extra ∧
  (∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z_extra) ∧
  (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
    (Set.range (Qv.capSmooth m c).disc.framing))

/-- **Named Sublemma 1 (`P1AStage4Sub1_Stage1NeckHandoff`)**:
Obstruction-7A/9B/9C-free Stage-1 neck handoff avoiding any closed `Z_extra` disjoint from all
Whitney cores and outer collars, within any positive offset margin `ε`. -/
def P1AStage4Sub1_Stage1NeckHandoff : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (_hε : ∀ i, 0 < ε i)
    (Z_extra : Set M) (_hZ_cl : IsClosed Z_extra)
    (_hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (_hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra),
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      P1AStage4Stage1Clear ε Z_extra S1

/-- **Named Sublemma 2 (`P1AStage4Sub2_Round1BranchHandoff`)** — *OPEN (`f3-s2`)*:
At native `stage4TwoRoundEta_v4 η_fill` (no 54x weakening, no wide-shell contract), chooses closed
`Z_extra` (e.g. outward-bent base caps) and `ε > 0`, and converts any `Z_extra`-clear Stage-1
handoff `S1` into a Round-1 Stage-2 branch handoff `S2_r1` satisfying `Inv2`. -/
def P1AStage4Sub2_Round1BranchHandoff
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (Z_extra : Set M),
      (∀ i, 0 < ε i) ∧
      IsClosed Z_extra ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) ∧
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε Z_extra S1 →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Inv2 η_fill Qv hLift S1 S2_r1

/-- **Named Sublemma 3 (`P1AStage4Sub3_Round2ExactCoreUpdate`)** — *OPEN (`f3-r2`)*:
Proves **existence** of `SwarmV5.SwarmRound2ExactCoreUpdateData` on the Round-1 handoff `S2_r1`
produced by `Sub2` (carrying witness-chain invariant `Inv2` and Stage-1 clearances). -/
def P1AStage4Sub3_Round2ExactCoreUpdate
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        Inv2 η_fill Qv hLift S1 S2_r1 →
        Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
          (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
          (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
          S2_r1)

/-- **Named Sublemma 4 (`P1AStage4Sub4_Round2ContractionSpheres`)**:
Upgrades `SwarmRound2ExactCoreUpdateData S2_r1` to body-preserving `S2'` and disjoint Round-2
exact contraction spheres `D_round2`. -/
def P1AStage4Sub4_Round2ContractionSpheres : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
    SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1 →
    ∃ (S2' : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
      (D_round2 : ∀ k : Qv.Q.S.κ,
        SwarmV5.SwarmGuideContractionSphere Qv k (SwarmV5.swarmGuideDualCoreRadius η_fill)),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (D_round2 k).sphere.core)) ∧
      (∀ k l,
        (∀ j, Disjoint (S2'.GA l j).carrier (Set.range (D_round2 k).sphere.core)) ∧
        (∀ j, Disjoint (S2'.GB l j).carrier (Set.range (D_round2 k).sphere.core)))

/-- **Named Sublemma 5 (`P1AStage4Sub5_BasisAttachmentsAndPieceControl`)**:
Assembles `Stage2BasisAttachments`, `Prop16_2GropePieceControl`, and tight diameter control
`swarmGuideGropeTightRadius η_fill` from `(S1, S2')`. -/
def P1AStage4Sub5_BasisAttachmentsAndPieceControl : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2' : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
    ∃ A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (S1.T k).stage,
      (∀ k j, (A k).A j = S2'.GA k j) ∧
      (∀ k j, (A k).B j = S2'.GB k j) ∧
      Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A) ∧
      (∀ k, HasControlDiameter r (SwarmV5.swarmGuideGropeTightRadius η_fill)
        ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier))

/-- **Named Sublemma 6 (`P1AStage4Sub6_FreshDualData`)**:
Constructs `P1AStage4FreshDualData` from `(S1, S2', A)` and disjoint contraction spheres `D_round2`. -/
def P1AStage4Sub6_FreshDualData : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2' : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (S1.T k).stage),
    (∀ k j, (A k).A j = S2'.GA k j) →
    (∀ k j, (A k).B j = S2'.GB k j) →
    Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A →
    (∀ k, HasControlDiameter r (SwarmV5.swarmGuideGropeTightRadius η_fill)
      ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier)) →
    ∀ (D_round2 : ∀ k : Qv.Q.S.κ,
        SwarmV5.SwarmGuideContractionSphere Qv k (SwarmV5.swarmGuideDualCoreRadius η_fill)),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (D_round2 k).sphere.core)) →
      (∀ k l,
        (∀ j, Disjoint (S2'.GA l j).carrier (Set.range (D_round2 k).sphere.core)) ∧
        (∀ j, Disjoint (S2'.GB l j).carrier (Set.range (D_round2 k).sphere.core))) →
      Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
        (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))

/-- Full 6-sublemma Stage-4 bundle parametric over `(Extra, Inv2)`. -/
structure P1AStage4TorusExtraSublemmasOfInv
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop where
  sub1_stage1Neck : P1AStage4Sub1_Stage1NeckHandoff
  sub2_round1Branch : P1AStage4Sub2_Round1BranchHandoff Extra Inv2
  sub3_round2ExactCore : P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2
  sub4_round2Spheres : P1AStage4Sub4_Round2ContractionSpheres
  sub5_basisAndPieces : P1AStage4Sub5_BasisAttachmentsAndPieceControl
  sub6_freshDual : P1AStage4Sub6_FreshDualData

/-- Witness-chain 6-sublemma Stage-4 hypothesis on any `Extra : P1AStage3ExtraPred`
(existentially quantifying `Inv2` to avoid over-quantification over arbitrary `S2_r1`). -/
def P1AStage4TorusExtraSublemmasHypFor (Extra : P1AStage3ExtraPred) : Prop :=
  ∃ Inv2 : P1AStage4Round1InvPred, P1AStage4TorusExtraSublemmasOfInv Extra Inv2

/-- Canonical Claude Msg 10 §3.8 named 6-sublemma hypothesis targeting `SwarmP1AStage3ExtraCore`. -/
abbrev P1AStage4TorusExtraSublemmasHyp : Prop :=
  P1AStage4TorusExtraSublemmasOfInv SwarmP1AStage3ExtraCorePred P1AStage4Round1CleanInv

end Stage4NamedSublemmas

section UncondDischargedSublemmas

/-- **Unconditional discharge of Sublemma 1** from `SwarmV5Geom.swarmV5Geom_stage1_exactClear_avoiding_closed`. -/
theorem swarmP1AExtra_sub1_stage1NeckHandoff_uncond : P1AStage4Sub1_Stage1NeckHandoff := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift ε hε Z_extra hZ_cl hZ_whit hZ_col
  exact SwarmV5Geom.swarmV5Geom_stage1_exactClear_avoiding_closed Qv hLift ε hε hZ_cl hZ_whit hZ_col

/-- **Unconditional discharge of Sublemma 4** from `SwarmV5.swarm_round2Prod_replaceTopCaps_and_exactContraction`. -/
theorem swarmP1AExtra_sub4_round2ContractionSpheres_uncond : P1AStage4Sub4_Round2ContractionSpheres := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift S1 S2_r1 U
  obtain ⟨S2', -, D_round2, -, -, -, -, -, hTor, hS2c⟩ :=
    SwarmV5.swarm_round2Prod_replaceTopCaps_and_exactContraction S2_r1 U
  exact ⟨S2', D_round2, hTor, hS2c⟩

/-- **Unconditional discharge of Sublemma 5** from `SwarmV5.swarm_guide_stage2_and_pieceControl`. -/
theorem swarmP1AExtra_sub5_basisAttachments_uncond : P1AStage4Sub5_BasisAttachmentsAndPieceControl := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift S1 S2'
  obtain ⟨A, hA_eq, hB_eq, _, _, hPieces, hTight⟩ := SwarmV5.swarm_guide_stage2_and_pieceControl S1 S2'
  exact ⟨A, fun k j => congrFun (hA_eq k) j, fun k j => congrFun (hB_eq k) j, hPieces, hTight⟩

/-- **Unconditional discharge of Sublemma 6** from `SwarmV5.swarm_twoRound_freshDual_unconditional_of_disjoint_spheres`. -/
theorem swarmP1AExtra_sub6_freshDualData_uncond : P1AStage4Sub6_FreshDualData := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift S1 S2' A hA hB hPieces hTight D_round2 hTor hS2c
  exact SwarmV5.swarm_twoRound_freshDual_unconditional_of_disjoint_spheres
    Qv S1 S2' A hA hB hPieces hTight D_round2 hTor hS2c

/-- Helper wiring `SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches` into `Sub2` directly
(with post-puncture `R.totalBodyEnv` exact-slab clearance, zero `V5GeomWideShellSpec`). -/
theorem swarmP1AExtra_sub2_round1Branch_of_resolution
    {Extra : P1AStage3ExtraPred}
    (hRes : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∃ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (Z_extra : Set M),
        (∀ i, 0 < ε i) ∧
        IsClosed Z_extra ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) ∧
        ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
          P1AStage4Stage1Clear ε Z_extra S1 →
          ∃ R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill),
            ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
              Disjoint (R.totalBodyEnv l (.inl j)) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∧
              Disjoint (R.totalBodyEnv l (.inr j)) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) :
    P1AStage4Sub2_Round1BranchHandoff Extra P1AStage4Round1CleanInv := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨ε, Z_extra, hε, hZ_cl, hZ_whit, hZ_col, hBuild⟩ := hRes η_fill Qv hLift hEx
  refine ⟨ε, Z_extra, hε, hZ_cl, hZ_whit, hZ_col, fun S1 hClear => ?_⟩
  obtain ⟨R, hR_slab⟩ := hBuild S1 hClear
  obtain ⟨S2_r1, hBA, hBB, -, -⟩ := SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches S1
    (SwarmV5.swarmGuide_twoRound_loopFill_le_pieceRadius η_fill) R
  exact ⟨S2_r1, fun k l j =>
    ⟨(hR_slab k l j).1.mono_left (hBA l j), (hR_slab k l j).2.mono_left (hBB l j)⟩⟩

end UncondDischargedSublemmas

section TopDownReductions

/-- **Parametric Top-Down Stage-4 Reduction (all 6 named sublemmas)** for ANY `(Extra, Inv2)`. -/
theorem swarmP1AExtra_torus_of_sublemmas
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hSub : P1AStage4TorusExtraSublemmasOfInv Extra Inv2) :
    P1AStage4TorusAttachmentsWithExtraHyp Extra := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨ε, Z_extra, hε, hZ_cl, hZ_whit, hZ_col, hS2⟩ :=
    hSub.sub2_round1Branch η_fill Qv hLift hEx
  obtain ⟨S1, hClear⟩ :=
    hSub.sub1_stage1Neck η_fill Qv hLift ε hε Z_extra hZ_cl hZ_whit hZ_col
  obtain ⟨S2_r1, hInv2⟩ := hS2 S1 hClear
  obtain ⟨U⟩ := hSub.sub3_round2ExactCore η_fill Qv hLift hEx S1 hClear.2.1 hClear.2.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ := hSub.sub4_round2Spheres η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ := hSub.sub5_basisAndPieces η_fill S1 S2'
  have hFresh := hSub.sub6_freshDual η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **Parametric 2-Sublemma Stage-4 Reduction** (with Sub1, Sub4, Sub5, Sub6 already unconditionally
discharged!): reduces `P1AStage4TorusAttachmentsWithExtraHyp Extra` strictly to the **2 open**
geometric sublemmas (`Sub2` Round-1 branch handoff + `Sub3` Round-2 exact core update). -/
theorem swarmP1AExtra_torus_of_sub2_sub3
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff Extra Inv2)
    (hSub3 : P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2) :
    P1AStage4TorusAttachmentsWithExtraHyp Extra :=
  swarmP1AExtra_torus_of_sublemmas {
    sub1_stage1Neck := swarmP1AExtra_sub1_stage1NeckHandoff_uncond
    sub2_round1Branch := hSub2
    sub3_round2ExactCore := hSub3
    sub4_round2Spheres := swarmP1AExtra_sub4_round2ContractionSpheres_uncond
    sub5_basisAndPieces := swarmP1AExtra_sub5_basisAttachments_uncond
    sub6_freshDual := swarmP1AExtra_sub6_freshDualData_uncond
  }

/-- **Parametric Witness-Chain Reduction** for any `Extra : P1AStage3ExtraPred`. -/
theorem swarmP1AExtra_torus_of_witnessSublemmas
    {Extra : P1AStage3ExtraPred}
    (hW : P1AStage4TorusExtraSublemmasHypFor Extra) :
    P1AStage4TorusAttachmentsWithExtraHyp Extra := by
  obtain ⟨_, hSub⟩ := hW
  exact swarmP1AExtra_torus_of_sublemmas hSub

/-- **Claude Msg 10 §3.8 Flagship Top-Down Reduction (`ExtraCore`)**:
`P1AStage4TorusExtraSublemmasHyp → P1AStage4TorusAttachmentsWithExtraHyp ExtraCore`. -/
theorem swarmP1AExtra_torusExtraCore_of_sublemmas
    (hSub : P1AStage4TorusExtraSublemmasHyp) :
    P1AStage4TorusAttachmentsWithExtraHyp SwarmP1AStage3ExtraCorePred :=
  swarmP1AExtra_torus_of_sublemmas hSub

/-- **End-to-End Reduction to Untouched Frozen `hP1A_v3`** from the 6 named Stage-4 sublemmas
over Claude-gated `SwarmP1AStage3ExtraCore`. -/
theorem swarmP1AExtra_hP1A_v3_of_stage4Sublemmas_extraCore
    (hSub : P1AStage4TorusExtraSublemmasHyp) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_torusExtraCore (swarmP1AExtra_torusExtraCore_of_sublemmas hSub)

/-- **End-to-End 2-Sublemma Reduction to Untouched Frozen `hP1A_v3`** (for any witness-chain `Inv2`,
with Sub1/4/5/6 already unconditionally discharged!). -/
theorem swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraCore
    {Inv2 : P1AStage4Round1InvPred}
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraCorePred Inv2)
    (hSub3 : P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraCorePred Inv2) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_torusExtraCore (swarmP1AExtra_torus_of_sub2_sub3 hSub2 hSub3)

/-- **End-to-End Parametric 2-Sublemma Reduction to Untouched Frozen `hP1A_v3`** for ANY strengthened
`Extra : P1AStage3ExtraPred` exported from Frontier #2. -/
theorem swarmP1AExtra_hP1A_v3_of_extra_and_sub2_sub3
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hW : P1AWhitneyCompletionWithExtraHyp Extra)
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff Extra Inv2)
    (hSub3 : P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra hW (swarmP1AExtra_torus_of_sub2_sub3 hSub2 hSub3)

end TopDownReductions

#print axioms swarmP1AExtra_sub1_stage1NeckHandoff_uncond
#print axioms swarmP1AExtra_sub4_round2ContractionSpheres_uncond
#print axioms swarmP1AExtra_sub5_basisAttachments_uncond
#print axioms swarmP1AExtra_sub6_freshDualData_uncond
#print axioms swarmP1AExtra_torus_of_sublemmas
#print axioms swarmP1AExtra_torus_of_sub2_sub3
#print axioms swarmP1AExtra_torusExtraCore_of_sublemmas
#print axioms swarmP1AExtra_hP1A_v3_of_stage4Sublemmas_extraCore
#print axioms swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraCore
#print axioms swarmP1AExtra_hP1A_v3_of_extra_and_sub2_sub3

end Poincare4DModern.Core
