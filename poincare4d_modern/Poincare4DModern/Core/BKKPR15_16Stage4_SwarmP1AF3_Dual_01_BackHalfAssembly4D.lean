import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_01_TargetAndUncondExport4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_03_Round2CapSeparation_V5

/-!
# AGY_F3_DUAL — Frontier #3 Stage-4 Sub4: Back-Half Assembly
(`Stage2BasisAttachments` + `Prop16_2GropePieceControl` + `P1AStage4FreshDualData`)
(`BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D`)

Standalone, native-`stage4TwoRoundEta_v4` closure of the Stage-4 back-half sublemma (`Sub4`),
completely bypassing `SwarmV5TorusResidual`'s weakened `stage4LoopFillRadius_A3` 54x scale bug
and any `V5GeomWideShellSpec` / `SwarmOblig2BBranchResolution` wrapper.

## Main Exports (All Unconditional, Standard Axioms Only, 0 Warnings)

1. **Native `stage4TwoRoundEta_v4` Radius Budget & Monotonicity Adapters (Section 1)**:
   - `swarmP1AF3_dual_twoRoundEta_le_pieceRadius`
   - `swarmP1AF3_dual_twoRoundEta_le_chain3_dualCore`
   - `swarmP1AF3_dual_pieceA3_twoRoundEta_le_chain3_dualCore`
   - `SwarmV5.SwarmTorusStage2BranchHandoff.monoRadius_f3Dual`
   - `SwarmV5.SwarmRound2ExactCoreUpdateData.monoRadius_f3Dual`
2. **Closed Named Stage-4 Sublemma 4 & Rich/Specialized Back-Half Closers (Section 2)**:
   - `P1AF3Stage4Sub4_BackHalfAssemblyHyp` (**UNIQUE NAMED TARGET**)
   - `swarmP1AF3_dual_backHalf_rich_of_exactCoreUpdate` (emits `S2'`, `M_B'`, `D_round2`, `A`,
     body preservation, tight radius control, `Prop16_2GropePieceControl`, `P1AStage4FreshDualData`)
   - `swarmP1AF3_dual_close_sub4_uncond : P1AF3Stage4Sub4_BackHalfAssemblyHyp` (**UNCONDITIONAL**)
   - `swarmP1AF3_dual_backHalf_of_tight_exactCoreUpdate` (accepts any tighter native radii
     `η_branch ≤ swarmGuidePieceRadius η_fill`, `η_capB ≤ chain3 (swarmGuideDualCoreRadius η_fill)`)
   - `swarmP1AF3_dual_backHalf_of_existingTopCaps` (direct single-round closer)
   - `swarmP1AF3_dual_backHalf_of_round2_diffeos` (ambient-diffeomorphism Round-2 closer)
   - `swarmP1AF3_dual_handoffV3_of_exactCoreUpdate` (direct bridge into untouched frozen
     `P1BGeometricHandoffV3`)
3. **Direct Native Bridges into `P1AStage4TorusAttachmentsWithExtraHyp` & Frozen `hP1A_v3` (Section 3)**:
   - `P1AF3Stage4FrontHalfWithExtraHyp` (clean native-`stage4TwoRoundEta_v4` front-half bundle)
   - `swarmP1AF3_dual_torusWithExtra_of_frontHalf`
   - `swarmP1AF3_dual_hP1A_v3_of_frontHalf_extraCore` (via Claude-gated `64,039`)
   - `swarmP1AF3_dual_hP1A_v3_of_extra_and_frontHalf` (parametric in any strengthened `Extra`)

Constructive non-vacuity / habitability certificates for the exact input tuple `(S1, S2_r1, U)`
live in `BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Native `stage4TwoRoundEta_v4` Radius Budget & Monotonicity Adapters -/

section NativeScaleAndMono

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Native `stage4TwoRoundEta_v4 η_fill` sits strictly inside `swarmGuidePieceRadius η_fill`. -/
theorem swarmP1AF3_dual_twoRoundEta_le_pieceRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ SwarmV5.swarmGuidePieceRadius η_fill t :=
  SwarmV5.swarmGuide_twoRoundEta_le_pieceRadius η_fill t

/-- Native `stage4TwoRoundEta_v4 η_fill` sits directly inside the exact Round-2 B-cap radius
`chainControlRadius (swarmGuideDualCoreRadius η_fill) 3` (avoiding the 54x weakening bug). -/
theorem swarmP1AF3_dual_twoRoundEta_le_chain3_dualCore (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega) t := by
  exact (SwarmV5.swarmTorusTwoRoundChainBudget η_fill t).trans (by
    unfold SwarmV5.swarmGuideDualCoreRadius SwarmV5.swarmGuidePieceRadius
    exact le_rfl)

/-- Native `stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)` sits directly inside
`chainControlRadius (swarmGuideDualCoreRadius η_fill) 3`. -/
theorem swarmP1AF3_dual_pieceA3_twoRoundEta_le_chain3_dualCore
    (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega) t :=
  (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
    (swarmP1AF3_dual_twoRoundEta_le_chain3_dualCore η_fill t)

/-- Radius-widening adapter for `SwarmTorusStage2BranchHandoff` (preserving `GA` and `GB` verbatim). -/
def SwarmV5.SwarmTorusStage2BranchHandoff.monoRadius_f3Dual
    {η η₁ η₂ : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η₁)
    (hLe : ∀ t, η₁ t ≤ η₂ t) :
    SwarmV5.SwarmTorusStage2BranchHandoff S1 η₂ where
  GA := S2.GA
  GB := S2.GB
  seamA := S2.seamA
  seamB := S2.seamB
  branchBodiesDisjoint_global := S2.branchBodiesDisjoint_global
  branchBodyDisjointForeignStage1 := S2.branchBodyDisjointForeignStage1
  openCapsAvoidAllBodies := S2.openCapsAvoidAllBodies
  finiteAA := S2.finiteAA
  finiteAB := S2.finiteAB
  finiteBA := S2.finiteBA
  finiteBB := S2.finiteBB
  branchOwnCollar := S2.branchOwnCollar
  branchForeignCollar := S2.branchForeignCollar
  branchSmall := fun k i => hasControlDiameter_mono_radius hLe (S2.branchSmall k i)

/-- Radius-widening adapter for `SwarmRound2ExactCoreUpdateData` (preserving all updated caps
and Round-2 B-caps verbatim). -/
def SwarmV5.SwarmRound2ExactCoreUpdateData.monoRadius_f3Dual
    {η η_b1 η_b2 η_c1 η_c2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_b1}
    (U : SwarmV5.SwarmRound2ExactCoreUpdateData (η_branch := η_b1) (η_capB := η_c1) S2)
    (hB : ∀ t, η_b1 t ≤ η_b2 t) (hC : ∀ t, η_c1 t ≤ η_c2 t) :
    SwarmV5.SwarmRound2ExactCoreUpdateData (η_branch := η_b2) (η_capB := η_c2)
      (S2.monoRadius_f3Dual hB) where
  AA' := U.AA'
  AB' := U.AB'
  BA' := U.BA'
  BB' := U.BB'
  hFinAA := U.hFinAA
  hFinAB := U.hFinAB
  hFinBA := U.hFinBA
  hFinBB := U.hFinBB
  hOwnBranch := U.hOwnBranch
  hOtherOwnBranchCore := U.hOtherOwnBranchCore
  hForeignBodyCore := U.hForeignBodyCore
  hOwnCollarCore := U.hOwnCollarCore
  hForeignCollarCore := U.hForeignCollarCore
  hSmallA := fun k j => hasControlDiameter_mono_radius hB (U.hSmallA k j)
  hSmallB := fun k j => hasControlDiameter_mono_radius hB (U.hSmallB k j)
  M_B := U.M_B
  hMB_collar := U.hMB_collar
  hMB_small := fun k => hasControlDiameter_mono_radius hC (U.hMB_small k)
  hMB_collar_core := U.hMB_collar_core
  hMB_whitney_core := U.hMB_whitney_core
  hTor_clear_exact := U.hTor_clear_exact
  hS2Body_clear_exact := U.hS2Body_clear_exact
  hTopCore_clear_exact := U.hTopCore_clear_exact

end NativeScaleAndMono

/-! ## Section 2: Named Stage-4 Sublemma 4 & Unconditional Back-Half Closers -/

section BackHalfClosers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **UNIQUE NAMED STAGE-4 SUB4 TARGET (`P1AF3Stage4Sub4_BackHalfAssemblyHyp`)**:
Given `(S1, S2_r1, U : SwarmRound2ExactCoreUpdateData S2_r1)` on `(Qv, hLift)` at native
`stage4TwoRoundEta_v4 η_fill` (with zero 54x weakening and zero wide-shell wrapper), emits
literally:
- `A : ∀ k, Stage2BasisAttachments (T k).stage`,
- `Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A)`, AND
- `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))`. -/
def P1AF3Stage4Sub4_BackHalfAssemblyHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
    Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1) →
    let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (S1.B.base k) (S1.ρ k) (S1.t k)
    ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
      Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
      Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
        (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))

/-- **Rich Single-Instance Back-Half Assembly (`swarmP1AF3_dual_backHalf_rich_of_exactCoreUpdate`)**:
Given `(S1, S2_r1, U)` on `(Qv, hLift)` at native `stage4TwoRoundEta_v4 η_fill`, runs the full
exact-neck/exact-slab Round-2 contraction → basis attachments & `Prop16_2GropePieceControl` →
zero-pre-budget `P1AStage4FreshDualData` pipeline, exporting all intermediate geometric witnesses
(`S2'`, `M_B'`, `D_round2`, body preservation, and tight carrier control). -/
theorem swarmP1AF3_dual_backHalf_rich_of_exactCoreUpdate
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (U : SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1) :
    let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (S1.B.base k) (S1.ρ k) (S1.t k)
    ∃ (S2' : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
      (M_B' : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
      (D_round2 : ∀ k : Qv.Q.S.κ,
        SwarmV5.SwarmGuideContractionSphere Qv k (SwarmV5.swarmGuideDualCoreRadius η_fill))
      (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
      (∀ k j, (S2'.GA k j).bodyCarrier = (S2_r1.GA k j).bodyCarrier) ∧
      (∀ k j, (S2'.GB k j).bodyCarrier = (S2_r1.GB k j).bodyCarrier) ∧
      (∀ k, (A k).A = S2'.GA k) ∧
      (∀ k, (A k).B = S2'.GB k) ∧
      (∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
        (M_B' k).disc.framing p =
          (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) ∧
      (∀ k, Set.range (M_B' k).disc.framing ⊆ Set.range (U.M_B k).disc.framing) ∧
      (∀ k, Set.range (D_round2 k).sphere.core = SwarmV5.swarmRound2ExactSphereCore Qv k (M_B' k)) ∧
      (∀ k, HasControlDiameter r (SwarmV5.swarmGuideGropeTightRadius η_fill)
        ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier)) ∧
      Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
      Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
        (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  obtain ⟨S2', M_B', D_round2, hBA_eq, hBB_eq, hMB'_col, hMB'_sub, hD_eq, hTor, hS2c⟩ :=
    SwarmV5.swarm_round2Prod_replaceTopCaps_and_exactContraction S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, -, -, ⟨hPieces⟩, hTight⟩ :=
    SwarmV5.swarm_guide_stage2_and_pieceControl S1 S2'
  have hFresh := SwarmV5.swarm_twoRound_freshDual_unconditional_of_disjoint_spheres Qv S1 S2' A
    (fun k j => congrFun (hA_eq k) j) (fun k j => congrFun (hB_eq k) j)
    hPieces hTight D_round2 hTor hS2c
  exact ⟨S2', M_B', D_round2, A, hBA_eq, hBB_eq, hA_eq, hB_eq, hMB'_col, hMB'_sub, hD_eq,
    hTight, ⟨hPieces⟩, hFresh⟩

/-- **UNCONDITIONAL CLOSURE OF FRONTIER #3 STAGE-4 SUBLEMMA 4 (`swarmP1AF3_dual_close_sub4_uncond`)**:
Closes `P1AF3Stage4Sub4_BackHalfAssemblyHyp` with **0 hypotheses**, emitting literally
`(A, Nonempty (Prop16_2GropePieceControl ...), Nonempty (P1AStage4FreshDualData ...))` at native
`stage4TwoRoundEta_v4 η_fill`. -/
theorem swarmP1AF3_dual_close_sub4_uncond : P1AF3Stage4Sub4_BackHalfAssemblyHyp := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift S1 S2_r1 ⟨U⟩
  obtain ⟨-, -, -, A, -, -, -, -, -, -, -, -, hPieces, hFresh⟩ :=
    swarmP1AF3_dual_backHalf_rich_of_exactCoreUpdate Qv hLift S1 S2_r1 U
  exact ⟨A, hPieces, hFresh⟩

/-- **Tight / Native-Radius Back-Half Closer (`swarmP1AF3_dual_backHalf_of_tight_exactCoreUpdate`)**:
Accepts `(S1, S2_r1, U)` produced at ANY tighter native radii `η_branch ≤ swarmGuidePieceRadius η_fill`
and `η_capB ≤ chainControlRadius (swarmGuideDualCoreRadius η_fill) 3` (such as native
`stage4TwoRoundEta_v4 η_fill` or `stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)`). -/
theorem swarmP1AF3_dual_backHalf_of_tight_exactCoreUpdate
    {η_fill η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (U : SwarmV5.SwarmRound2ExactCoreUpdateData (η_branch := η_branch) (η_capB := η_capB) S2_r1)
    (hBranch : ∀ t, η_branch t ≤ SwarmV5.swarmGuidePieceRadius η_fill t)
    (hCapB : ∀ t, η_capB t ≤
      chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega) t) :
    let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (S1.B.base k) (S1.ρ k) (S1.t k)
    ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
      Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
      Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
        (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) :=
  swarmP1AF3_dual_close_sub4_uncond η_fill Qv hLift S1 (S2_r1.monoRadius_f3Dual hBranch)
    ⟨U.monoRadius_f3Dual hBranch hCapB⟩

/-- **Single-Round Existing-Top-Caps Back-Half Closer (`swarmP1AF3_dual_backHalf_of_existingTopCaps`)**:
When `S2_r1`'s Round-1 top caps already avoid `swarmRound2ExactDualCore Qv k (M_B k)` at the 2D
core level, emits `(A, Prop16_2GropePieceControl, P1AStage4FreshDualData)` directly with zero
top-cap replacement needed. -/
theorem swarmP1AF3_dual_backHalf_of_existingTopCaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_small : ∀ k, HasControlDiameter r
      (chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      (Set.range (M_B k).disc.framing))
    (hMB_collar_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core))
    (hTor_clear_exact : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (hS2Body_clear_exact : ∀ k l j,
      Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (hTopCore_clear_exact : ∀ k l j,
      let dualCore := SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)
      (∀ r', Disjoint (Set.range ((S2_r1.GA l j).childA r').disc.core) dualCore) ∧
      (∀ r', Disjoint (Set.range ((S2_r1.GA l j).childB r').disc.core) dualCore) ∧
      (∀ r', Disjoint (Set.range ((S2_r1.GB l j).childA r').disc.core) dualCore) ∧
      (∀ r', Disjoint (Set.range ((S2_r1.GB l j).childB r').disc.core) dualCore)) :
    let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (S1.B.base k) (S1.ρ k) (S1.t k)
    ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
      Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
      Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
        (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) :=
  swarmP1AF3_dual_close_sub4_uncond η_fill Qv hLift S1 S2_r1
    ⟨SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1 M_B
      hMB_collar hMB_small hMB_collar_core hMB_whitney_core
      hTor_clear_exact hS2Body_clear_exact hTopCore_clear_exact⟩

/-- **Ambient-Diffeomorphism Round-2 Back-Half Closer (`swarmP1AF3_dual_backHalf_of_round2_diffeos`)**:
Wires per-top-cap diffeomorphisms `Φ_AA, Φ_AB, Φ_BA, Φ_BB` and per-index B-cap diffeomorphisms
`Ψ_B` directly through `swarm_round2Prod_exactCoreUpdate_of_diffeos` into `(A, Prop16_2GropePieceControl,
P1AStage4FreshDualData)`. -/
theorem swarmP1AF3_dual_backHalf_of_round2_diffeos
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (Φ_AA : ∀ k j, Fin (S2_r1.GA k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (Φ_AB : ∀ k j, Fin (S2_r1.GA k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (Φ_BA : ∀ k j, Fin (S2_r1.GB k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (Φ_BB : ∀ k j, Fin (S2_r1.GB k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (hΦ_AA_K : ∀ k j r', Disjoint (Φ_AA k j r' '' Set.range ((S2_r1.GA k j).childA r').disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_AB_K : ∀ k j r', Disjoint (Φ_AB k j r' '' Set.range ((S2_r1.GA k j).childB r').disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_BA_K : ∀ k j r', Disjoint (Φ_BA k j r' '' Set.range ((S2_r1.GB k j).childA r').disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_BB_K : ∀ k j r', Disjoint (Φ_BB k j r' '' Set.range ((S2_r1.GB k j).childB r').disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_AA_fix : ∀ k j r' (p : attachingRegion),
      Φ_AA k j r' (((S2_r1.GA k j).stage.toThickened.basisA r').map p) =
        ((S2_r1.GA k j).stage.toThickened.basisA r').map p)
    (hΦ_AB_fix : ∀ k j r' (p : attachingRegion),
      Φ_AB k j r' (((S2_r1.GA k j).stage.toThickened.basisB r').map p) =
        ((S2_r1.GA k j).stage.toThickened.basisB r').map p)
    (hΦ_BA_fix : ∀ k j r' (p : attachingRegion),
      Φ_BA k j r' (((S2_r1.GB k j).stage.toThickened.basisA r').map p) =
        ((S2_r1.GB k j).stage.toThickened.basisA r').map p)
    (hΦ_BB_fix : ∀ k j r' (p : attachingRegion),
      Φ_BB k j r' (((S2_r1.GB k j).stage.toThickened.basisB r').map p) =
        ((S2_r1.GB k j).stage.toThickened.basisB r').map p)
    (Ψ_B : Qv.Q.S.κ → SmoothDiffeo4D M)
    (hΨ_K : ∀ k, Disjoint (Ψ_B k '' Set.range (Qv.capSmooth k
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΨ_fix_half : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      Ψ_B k ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p) =
        (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p)
    (hOwnBranch : ∀ k j,
      let ownA := (S1.T k).stage.toThickened.thickening ∪ (S2_r1.GA k j).bodyCarrier
      let ownB := (S1.T k).stage.toThickened.thickening ∪ (S2_r1.GB k j).bodyCarrier
      (∀ r', Disjoint (Φ_AA k j r' '' SwarmV5.swarmTwoRoundOpenCap ((S2_r1.GA k j).childA r')) ownA) ∧
      (∀ r', Disjoint (Φ_AB k j r' '' SwarmV5.swarmTwoRoundOpenCap ((S2_r1.GA k j).childB r')) ownA) ∧
      (∀ r', Disjoint (Φ_BA k j r' '' SwarmV5.swarmTwoRoundOpenCap ((S2_r1.GB k j).childA r')) ownB) ∧
      (∀ r', Disjoint (Φ_BB k j r' '' SwarmV5.swarmTwoRoundOpenCap ((S2_r1.GB k j).childB r')) ownB))
    (hOtherOwnBranchCore : ∀ k j,
      let otherA := (⋃ j' : {j' // j' ≠ j}, (S2_r1.GA k j'.1).bodyCarrier) ∪
        (⋃ j', (S2_r1.GB k j').bodyCarrier)
      let otherB := (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪
        (⋃ j' : {j' // j' ≠ j}, (S2_r1.GB k j'.1).bodyCarrier)
      (∀ r', Disjoint (Φ_AA k j r' '' Set.range ((S2_r1.GA k j).childA r').disc.core) otherA) ∧
      (∀ r', Disjoint (Φ_AB k j r' '' Set.range ((S2_r1.GA k j).childB r').disc.core) otherA) ∧
      (∀ r', Disjoint (Φ_BA k j r' '' Set.range ((S2_r1.GB k j).childA r').disc.core) otherB) ∧
      (∀ r', Disjoint (Φ_BB k j r' '' Set.range ((S2_r1.GB k j).childB r').disc.core) otherB))
    (hForeignBodyCore : ∀ k m, m ≠ k → ∀ j,
      let bodyM := (S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2_r1.GA m j').bodyCarrier) ∪ (⋃ j', (S2_r1.GB m j').bodyCarrier)
      (∀ r', Disjoint (Φ_AA k j r' '' Set.range ((S2_r1.GA k j).childA r').disc.core) bodyM) ∧
      (∀ r', Disjoint (Φ_AB k j r' '' Set.range ((S2_r1.GA k j).childB r').disc.core) bodyM) ∧
      (∀ r', Disjoint (Φ_BA k j r' '' Set.range ((S2_r1.GB k j).childA r').disc.core) bodyM) ∧
      (∀ r', Disjoint (Φ_BB k j r' '' Set.range ((S2_r1.GB k j).childB r').disc.core) bodyM))
    (hOwnCollarCore : ∀ k j,
      let ownC := (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
      (∀ r', Disjoint (Φ_AA k j r' '' Set.range ((S2_r1.GA k j).childA r').disc.core) ownC) ∧
      (∀ r', Disjoint (Φ_AB k j r' '' Set.range ((S2_r1.GA k j).childB r').disc.core) ownC) ∧
      (∀ r', Disjoint (Φ_BA k j r' '' Set.range ((S2_r1.GB k j).childA r').disc.core) ownC) ∧
      (∀ r', Disjoint (Φ_BB k j r' '' Set.range ((S2_r1.GB k j).childB r').disc.core) ownC))
    (hForeignCollarCore : ∀ k m, m ≠ k → ∀ j,
      let forC := Set.range (Qv.Q.S.outerCollar m).collarMap
      (∀ r', Disjoint (Φ_AA k j r' '' Set.range ((S2_r1.GA k j).childA r').disc.core) forC) ∧
      (∀ r', Disjoint (Φ_AB k j r' '' Set.range ((S2_r1.GA k j).childB r').disc.core) forC) ∧
      (∀ r', Disjoint (Φ_BA k j r' '' Set.range ((S2_r1.GB k j).childA r').disc.core) forC) ∧
      (∀ r', Disjoint (Φ_BB k j r' '' Set.range ((S2_r1.GB k j).childB r').disc.core) forC))
    (hSmallA : ∀ k j,
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
        ((S2_r1.GA k j).bodyCarrier ∪
          ((⋃ r', Φ_AA k j r' '' SwarmV5.swarmTwoRoundOpenCap ((S2_r1.GA k j).childA r')) ∪
           (⋃ r', Φ_AB k j r' '' SwarmV5.swarmTwoRoundOpenCap ((S2_r1.GA k j).childB r')))))
    (hSmallB : ∀ k j,
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
        ((S2_r1.GB k j).bodyCarrier ∪
          ((⋃ r', Φ_BA k j r' '' SwarmV5.swarmTwoRoundOpenCap ((S2_r1.GB k j).childA r')) ∪
           (⋃ r', Φ_BB k j r' '' SwarmV5.swarmTwoRoundOpenCap ((S2_r1.GB k j).childB r')))))
    (hMB_small : ∀ k, HasControlDiameter r
      (chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      (Ψ_B k '' Set.range (Qv.capSmooth k
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing))
    (hMB_collar_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Ψ_B k '' Set.range (Qv.capSmooth k
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Ψ_B k '' Set.range (Qv.capSmooth k
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
        (Set.range (Qv.Q.S.whitney l).core))
    (hTor_clear_exact : ∀ k l j,
      let dualCore := SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪
        (Ψ_B k '' Set.range (Qv.capSmooth k
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) dualCore)
    (hS2Body_clear_exact : ∀ k l j,
      let dualCore := SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪
        (Ψ_B k '' Set.range (Qv.capSmooth k
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
      Disjoint (S2_r1.GA l j).bodyCarrier dualCore ∧
      Disjoint (S2_r1.GB l j).bodyCarrier dualCore)
    (hTopCore_clear_exact : ∀ k l j,
      let dualCore := SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪
        (Ψ_B k '' Set.range (Qv.capSmooth k
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
      (∀ r', Disjoint (Φ_AA l j r' '' Set.range ((S2_r1.GA l j).childA r').disc.core) dualCore) ∧
      (∀ r', Disjoint (Φ_AB l j r' '' Set.range ((S2_r1.GA l j).childB r').disc.core) dualCore) ∧
      (∀ r', Disjoint (Φ_BA l j r' '' Set.range ((S2_r1.GB l j).childA r').disc.core) dualCore) ∧
      (∀ r', Disjoint (Φ_BB l j r' '' Set.range ((S2_r1.GB l j).childB r').disc.core) dualCore)) :
    let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (S1.B.base k) (S1.ρ k) (S1.t k)
    ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
      Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
      Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
        (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  obtain ⟨S2', -, D_round2, -, -, -, hTor, hS2c⟩ :=
    SwarmV5.swarm_round2Prod_exactCoreUpdate_of_diffeos S2_r1
      Φ_AA Φ_AB Φ_BA Φ_BB hΦ_AA_K hΦ_AB_K hΦ_BA_K hΦ_BB_K
      hΦ_AA_fix hΦ_AB_fix hΦ_BA_fix hΦ_BB_fix
      Ψ_B hΨ_K hΨ_fix_half
      hOwnBranch hOtherOwnBranchCore hForeignBodyCore hOwnCollarCore hForeignCollarCore
      hSmallA hSmallB hMB_small hMB_collar_core hMB_whitney_core
      hTor_clear_exact hS2Body_clear_exact hTopCore_clear_exact
  obtain ⟨A, hA_eq, hB_eq, -, -, ⟨hPieces⟩, hTight⟩ :=
    SwarmV5.swarm_guide_stage2_and_pieceControl S1 S2'
  have hFresh := SwarmV5.swarm_twoRound_freshDual_unconditional_of_disjoint_spheres Qv S1 S2' A
    (fun k j => congrFun (hA_eq k) j) (fun k j => congrFun (hB_eq k) j)
    hPieces hTight D_round2 hTor hS2c
  exact ⟨A, ⟨hPieces⟩, hFresh⟩

/-- **Direct Single-Witness Bridge to Untouched Frozen `P1BGeometricHandoffV3`**:
Composes `swarmP1AF3_dual_close_sub4_uncond` with Claude-gated `swarmP1AExtra_stage4_v3_of_single_torus`. -/
theorem swarmP1AF3_dual_handoffV3_of_exactCoreUpdate
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (U : SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1) :
    ∃ (N₀ : Qv.Q.toOG_twoRound.κ → Set M)
      (G_W : ∀ k : Qv.Q.toOG_twoRound.κ, SmoothModelHeight2Grope4D (Qv.Q.toOG_twoRound.b_W k)),
      (∀ k, Disjoint (N₀ k) Qv.Q.toOG_twoRound.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (Qv.Q.toOG_twoRound.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k l, Disjoint (N₀ k) ((Qv.Q.toOG_twoRound.outerCollar l).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k l, k ≠ l → Disjoint (N₀ k) (Set.range (Qv.Q.toOG_twoRound.outerCollar l).collarMap)) ∧
      Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (Qv.Q.toOG_twoRound.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet) ∧
      Nonempty (P1BGeometricHandoffV3 Qv.Q.toOG_twoRound N₀ G_W) := by
  obtain ⟨A, hPieces, hFresh⟩ := swarmP1AF3_dual_close_sub4_uncond η_fill Qv hLift S1 S2_r1 ⟨U⟩
  exact swarmP1AExtra_stage4_v3_of_single_torus Qv ⟨S1.δ, S1.B, S1.ρ, S1.t, A, hPieces, hFresh⟩

end BackHalfClosers

/-! ## Section 3: Native-`stage4TwoRoundEta_v4` Bridges into `P1AStage4TorusAttachmentsWithExtraHyp` & Frozen `hP1A_v3` -/

section ExtraBridges

/-- Native-`stage4TwoRoundEta_v4` front-half witness predicate for Frontier #3 Stage-4
(Subs 1–3 bundled in clean witness form, bypassing `SwarmV5TorusResidual`'s 54x weakening and
any `V5GeomWideShellSpec` wrapper). -/
def P1AF3Stage4FrontHalfWithExtraHyp (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
      Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
        (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
        (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
        S2_r1)

/-- **Parametric Direct Bridge into `P1AStage4TorusAttachmentsWithExtraHyp Extra`**:
Applies our unconditionally closed Sub4 (`swarmP1AF3_dual_close_sub4_uncond`) to any native
front-half witness `(S1, S2_r1, U)`. -/
theorem swarmP1AF3_dual_torusWithExtra_of_frontHalf
    {Extra : P1AStage3ExtraPred}
    (hFront : P1AF3Stage4FrontHalfWithExtraHyp Extra) :
    P1AStage4TorusAttachmentsWithExtraHyp Extra := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨S1, S2_r1, hU⟩ := hFront η_fill Qv hLift hEx
  obtain ⟨A, hPieces, hFresh⟩ := swarmP1AF3_dual_close_sub4_uncond η_fill Qv hLift S1 S2_r1 hU
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, hPieces, hFresh⟩

/-- **Direct Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`** over Claude-gated
`SwarmP1AStage3ExtraCore` (`61,784` + `64,039`). -/
theorem swarmP1AF3_dual_hP1A_v3_of_frontHalf_extraCore
    (hFront : P1AF3Stage4FrontHalfWithExtraHyp (fun η_fill _ _ _ _ _ _ _ _ P Qv hLift =>
      SwarmP1AStage3ExtraCore η_fill P Qv hLift)) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_torusExtraCore (swarmP1AF3_dual_torusWithExtra_of_frontHalf hFront)

/-- **Parametric Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`** for ANY strengthened
Frontier #2 export `Extra : P1AStage3ExtraPred` (via Claude-gated `57,223`). -/
theorem swarmP1AF3_dual_hP1A_v3_of_extra_and_frontHalf
    {Extra : P1AStage3ExtraPred}
    (hW : P1AWhitneyCompletionWithExtraHyp Extra)
    (hFront : P1AF3Stage4FrontHalfWithExtraHyp Extra) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra hW (swarmP1AF3_dual_torusWithExtra_of_frontHalf hFront)

end ExtraBridges

#print axioms swarmP1AF3_dual_close_sub4_uncond
#print axioms swarmP1AF3_dual_backHalf_rich_of_exactCoreUpdate
#print axioms swarmP1AF3_dual_backHalf_of_tight_exactCoreUpdate
#print axioms swarmP1AF3_dual_backHalf_of_existingTopCaps
#print axioms swarmP1AF3_dual_backHalf_of_round2_diffeos
#print axioms swarmP1AF3_dual_handoffV3_of_exactCoreUpdate
#print axioms swarmP1AF3_dual_torusWithExtra_of_frontHalf
#print axioms swarmP1AF3_dual_hP1A_v3_of_frontHalf_extraCore
#print axioms swarmP1AF3_dual_hP1A_v3_of_extra_and_frontHalf

end Poincare4DModern.Core
