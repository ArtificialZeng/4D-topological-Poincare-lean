import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B2B_CloseChildB4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1B_ChildACloseSpecV3_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D
import Poincare4DModern.Final.Frontier_Swarm_V15

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 08: Joint Same-Body Closure & `Frontier_Swarm_V15` Slot #3
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_08_CloseJointV15_4D`)

Final assembly for the `Sub25ChildAGlue_*` lane, discharging simultaneously on ONE concrete selected
wide Case-A body `D : CdxUltra25SelectedWideBodyData Sel`:
1. **`sub25ChildAGlue_exists_joint_sameBody_specV3_childA_childB`**:
   For every legal Case-A input on `(G, Sel)`, constructs ONE concrete `D` carrying
   `R2BSub25ChildAShellSpecV3 D.Body`, `Extra05ESub25ChildAData D.Body` (via compiled `R2B_09D1B`),
   AND `∀ x j, CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`.
2. **`sub25ChildAGlue_positive_genus_joint_sameBody`** (GPT Review Directive Priority #1):
   Given an explicit puncture `p : S2BPuncIdx Sel`, delivers ONE concrete `D` realizing `p` via
   an explicit `j : Fin (D.B.branch p.1).g` (hence `0 < (D.B.branch p.1).g`) together with BOTH
   full `ChildA` (`R2BSub25ChildAShellSpecV3` + `Extra05ESub25ChildAData`) AND full `ChildB`
   (`∀ x j', CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j')`) on that same `D`.
   (Honest scope: `p : S2BPuncIdx Sel` is an explicit input; this theorem does NOT assert
   unconditional nonemptiness of `S2BPuncIdx Sel`.)
3. **`sub25ChildAGlue_v15_joint_uncond`**:
   Unconditionally inhabits `V0D04JointCaseAR2BV3AndChildB` (the 3rd witness-chain hypothesis of
   `Frontier_Swarm_V15`).
4. **`sub25ChildAGlue_poincare4d_of_two_open_slots`**:
   Plugs `sub25ChildAGlue_v15_joint_uncond` into
   `Poincare4DModern.Final.poincare_4d_topological_of_three_witness_chain_sublemmas_SwarmV15`,
   leaving ONLY the two remaining open Pillar-1A slots (`hSub24_narrow` and `hSub25_caseA`).
   (Honest scope: conditional on `hSub24_narrow` and `hSub25_caseA`; NOT an unconditional proof
   of the 4D topological Poincaré conjecture.)

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section JointClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Joint Same-Body `ChildA + ChildB` Closure on the Original `(G, Sel)`**:
constructs ONE concrete selected wide Case-A body `D : CdxUltra25SelectedWideBodyData Sel`
simultaneously carrying `R2BSub25ChildAShellSpecV3 D.Body`, `Extra05ESub25ChildAData D.Body`,
and `∀ x j, CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`. -/
theorem sub25ChildAGlue_exists_joint_sameBody_specV3_childA_childB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      Nonempty (Extra05ESub25ChildAData D.Body) ∧
      (∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)) := by
  obtain ⟨J⟩ := sub25ChildAGlue_exists_joint_reserved_wide_body Qv hLift hFull outCaps probe S1
    hS1_clear hExt sep G Sel hCaseA
  have hChildA : Nonempty (Extra05ESub25ChildAData J.D.Body) :=
    r2b_09d1b_sub25_childA_of_specV3 Qv hLift hFull outCaps probe hε hεA S1 hS1_clear sep G J.D.Body J.Spec
  have hChildB : ∀ x (j : Fin (J.D.B.branch x).g), CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j) :=
    fun x j => sub25ChildAGlue_jointBody_childB_coreEntry J hFull subset_union_right hS1_clear x j
  exact ⟨J.D, ⟨J.Spec⟩, hChildA, hChildB⟩

/-- **GPT Review Directive Priority #1 — Explicit Positive-Genus Same-Body Joint Instance**:
given any explicit puncture `p : S2BPuncIdx Sel`, delivers ONE concrete selected wide Case-A body
`D : CdxUltra25SelectedWideBodyData Sel` on the original `(G, Sel)` together with an explicit index
`j : Fin (D.B.branch p.1).g` realizing `p` (so `0 < (D.B.branch p.1).g`), preserving BOTH full
`ChildA` (`R2BSub25ChildAShellSpecV3` + `Extra05ESub25ChildAData`) AND full `ChildB`
(`∀ x j', CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j')`) on that same `D`. -/
theorem sub25ChildAGlue_positive_genus_joint_sameBody
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel) :
    ∃ (D : CdxUltra25SelectedWideBodyData Sel) (j : Fin (D.B.branch p.1).g),
      0 < (D.B.branch p.1).g ∧
      (D.B.branch p.1).puncEquiv j = p.2 ∧
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      Nonempty (Extra05ESub25ChildAData D.Body) ∧
      (∀ x (j' : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j')) := by
  obtain ⟨D, hSpec, hChildA, hChildB⟩ :=
    sub25ChildAGlue_exists_joint_sameBody_specV3_childA_childB Qv hLift hFull outCaps probe
      hε hεA S1 hS1_clear hExt sep G Sel hCaseA
  let j : Fin (D.B.branch p.1).g := (D.B.branch p.1).puncEquiv.symm p.2
  exact ⟨D, j, Fin.pos j, (D.B.branch p.1).puncEquiv.apply_symm_apply p.2, hSpec, hChildA, hChildB⟩

/-- **Unconditional Closure of `Frontier_Swarm_V15` Slot #3 (`V0D04JointCaseAR2BV3AndChildB`)**:
discharges the collapsed purely-existential `SpecV3` + `ChildB` witness chain with ZERO `∀ D`! -/
theorem sub25ChildAGlue_v15_joint_uncond : V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClearCL sep G Sel hCaseA
  obtain ⟨D, hSpec, _, hChildB⟩ :=
    sub25ChildAGlue_exists_joint_sameBody_specV3_childA_childB Qv hLift hFull outCaps probe
      hε hεA S1 hClearCL.1.1 hClearCL.1.2.1 sep G Sel hCaseA
  exact ⟨G, Sel, D, hSpec, hChildB⟩

end JointClosure

/-- **Conditional 4D Topological Poincaré Reduction to 2 Open Pillar-1A Slots**:
plugs `sub25ChildAGlue_v15_joint_uncond` directly into `Frontier_Swarm_V15`, leaving ONLY
`hSub24_narrow : Sub24NarrowShellStepC_ClosedLoc` and
`hSub25_caseA : V0D03StageAwareCaseAChoice_ClosedLoc`. -/
theorem sub25ChildAGlue_poincare4d_of_two_open_slots
    (hSub24_narrow : Sub24NarrowShellStepC_ClosedLoc)
    (hSub25_caseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  Poincare4DModern.Final.poincare_4d_topological_of_three_witness_chain_sublemmas_SwarmV15
    hSub24_narrow hSub25_caseA sub25ChildAGlue_v15_joint_uncond h

#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_joint_sameBody_specV3_childA_childB
#print axioms Poincare4DModern.Core.sub25ChildAGlue_positive_genus_joint_sameBody
#print axioms Poincare4DModern.Core.sub25ChildAGlue_v15_joint_uncond
#print axioms Poincare4DModern.Core.sub25ChildAGlue_poincare4d_of_two_open_slots

end Poincare4DModern.Core
