import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D3_CloseSelectedWideCaseAChildA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D

/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_09E1: Independent V15 Slot-3 Closure & Reserved Endgame Bridge (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_09E1_V15Slot3AndReservedEndgame4D`)

Wires our compiled `R2B_08A`–`R2B_09D3` concrete `ChildA` closure directly into:
1. Literal frozen V15 Slot 3 (`V0D04CaseABodyWithR2BChildASpecV3`, `V0_03D_04`), independently
   of `Sub25ChildAGlue_*` and `ChildALead_03`, while keeping the **original** `(G, Sel)` untouched.
2. Same-body `ChildB`-reservation supply under `V0Stage1ClearV3_ClosedLoc`: for any closed
   core-disjoint obstacle `Z_extra_res` (off Stage-1) and positive torus-indexed ceiling `b_extra`,
   builds ONE selected-wide Case-A body `D` simultaneously carrying `Sub25SealOutCorBodyCert D.Body`,
   `R2BSub25ChildAShellSpecV3 D.Body`, literal `Extra05ESub25ChildAData D.Body`, direct wide
   core-entry caps `∀ x j, CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j)`,
   `Disjoint Z_extra_res (⋃ x, (D.Body.branch x).bodyEnv)`, and `ε_s < b_extra`.
3. Direct Slot-1 + Slot-3 sealed reductions into untouched frozen `Poincare4DModern.Core.hP1A_v3`
   via compiled `Sub24Prot_03B_CloseHP1A_4D` (both with and without `∀ D`, eliminating `Sub2.4`
   and `ChildA` completely at `k = 0`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section R2B09E1Endgame

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Independent Unconditional V15 Slot-3 Closure (`r2b_09e1_v15_slot3_uncond`)**:
Proves literal `V0D04CaseABodyWithR2BChildASpecV3` purely from the `R2B_08A..09D3` chain,
preserving the original `(G, Sel)` with zero pre-thinning and zero `Sub25ChildAGlue_*` dependency. -/
theorem r2b_09e1_v15_slot3_uncond : V0D04CaseABodyWithR2BChildASpecV3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClearCL sep G Sel hCaseA
  obtain ⟨D, _, hSpec, _, _⟩ :=
    r2b_09d3_selectedWide_caseA_body_and_childA_of_closedLoc
      Qv hLift hFull outCaps probe hε hεA S1 hClearCL.1 hClearCL.2 sep G Sel hCaseA
  exact ⟨G, Sel, hCaseA, D, hSpec⟩

/-- **Same-Body `ChildA + ChildB`-Reservation Supply under `V0Stage1ClearV3_ClosedLoc` (`k = 0`)**:
For any admissible Case-A `(sep, G, Sel)` under `V0Stage1ClearV3_ClosedLoc` and any closed
core-disjoint obstacle `Z_extra_res` (off Stage-1) and positive torus-indexed ceiling `b_extra`,
builds ONE concrete selected-wide body `D` on the **original `(G, Sel)`** simultaneously carrying
`Sub25SealOutCorBodyCert`, `R2BSub25ChildAShellSpecV3`, literal `Extra05ESub25ChildAData`, direct
wide `ChildA` core-entry caps, `ε_s < b_extra`, and `Disjoint Z_extra_res (⋃ x, (D.Body.branch x).bodyEnv)`. -/
theorem r2b_09e1_selectedWide_caseA_body_childA_reserve_of_closedLoc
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
    (hClearCL : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (Z_extra_res : Set M) (hZres_cl : IsClosed Z_extra_res)
    (hZres_stage : ∀ k, Disjoint Z_extra_res (S1.T k).stage.toThickened.thickening)
    (hZres_core : Disjoint Z_extra_res (cdxUltra25_genericCoreSeamUnion G))
    (b_extra : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb_extra : ∀ t, 0 < b_extra t) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      Nonempty (Extra05ESub25ChildAData D.Body) ∧
      (∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j)) ∧
      (∀ p : S2BPuncIdx Sel, D.W.old.ε_s p < b_extra (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      Disjoint Z_extra_res (⋃ x, (D.Body.branch x).bodyEnv) :=
  r2b_09d3_exists_selectedWide_caseA_body_and_childA_reserve
    Qv hLift hFull outCaps probe hε hεA S1 hClearCL.1 sep G Sel hCaseA
    (cdxUltra25_selectedLimitClear_of_closedLoc hClearCL.2)
    Z_extra_res hZres_cl hZres_stage hZres_core b_extra hb_extra

/-- **Slot-1 + Slot-3 Sealed Reduction to Untouched Frozen `hP1A_v3` (4-Slot V15 Form)**:
Unconditionally discharges BOTH Slot 1 (`Sub2.4` via `Sub24Prot_03B`) and Slot 3
(`V0D04CaseABodyWithR2BChildASpecV3` via `R2B_09D3`), reducing frozen `Poincare4DModern.Core.hP1A_v3`
to `(V0D03StageAwareCaseAChoice_ClosedLoc, V0D04SelectedCaseAChildBOnWideBodyV3)`. -/
theorem r2b_09e1_hP1A_v3_of_v15_caseA_and_childB_uncond_slot1_slot3
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hChildB : V0D04SelectedCaseAChildBOnWideBodyV3) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Prot_hP1A_v3_of_v15_caseA_bodyR2BV3_childB hCaseA r2b_09e1_v15_slot3_uncond hChildB

/-- **Reserved Single-Body `ChildB` Provider Predicate (ZERO `∀ D` Over-Quantification)**:
Given any legal Case-A `(sep, G, Sel)` under `V0Stage1ClearV3_ClosedLoc`, the `ChildB` lane chooses
its own closed core-disjoint reservation `(Z_extra_res, b_extra)` and constructs meridian
`CdxUltra25WideCoreEntryCap` ONLY on the resulting `R2B_09D3` reserved body `D` carrying
`R2BSub25ChildAShellSpecV3 D.Body` + literal `Extra05ESub25ChildAData D.Body`! -/
def R2B09E1ReservedChildBProvider : Prop :=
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
          (G : Cdx25p1CorridorGenericFamily sep)
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∃ (Z_extra_res : Set M) (b_extra : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ),
            IsClosed Z_extra_res ∧
            (∀ k, Disjoint Z_extra_res (S1.T k).stage.toThickened.thickening) ∧
            Disjoint Z_extra_res (cdxUltra25_genericCoreSeamUnion G) ∧
            (∀ t, 0 < b_extra t) ∧
            ∀ (D : CdxUltra25SelectedWideBodyData Sel),
              Nonempty (R2BSub25ChildAShellSpecV3 D.Body) →
              Nonempty (Extra05ESub25ChildAData D.Body) →
              (∀ p : S2BPuncIdx Sel,
                D.W.old.ε_s p < b_extra (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) →
              Disjoint Z_extra_res (⋃ x, (D.Body.branch x).bodyEnv) →
              ∀ x (j : Fin (D.B.branch x).g),
                CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

/-- **V15 Joint Closure (`V0D04JointCaseAR2BV3AndChildB`) from `R2B09E1ReservedChildBProvider`**:
Eliminates `∀ D` and supplies `D` + `R2BSub25ChildAShellSpecV3 D.Body` + literal `ChildA`
unconditionally via `R2B_09D3` on the original `(G, Sel)`. -/
theorem r2b_09e1_v15_joint_of_reserved_childB
    (hB : R2B09E1ReservedChildBProvider) :
    V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClearCL sep G Sel hCaseA
  obtain ⟨Z_res, b_ex, hZcl, hZst, hZcor, hb0, hBuildB⟩ :=
    hB η_fill Qv hLift hFull outCaps probe hε hεA S1 hClearCL sep G Sel hCaseA
  obtain ⟨D, _, hSpec, hA, _, hEps, hDisj⟩ :=
    r2b_09e1_selectedWide_caseA_body_childA_reserve_of_closedLoc
      Qv hLift hFull outCaps probe hε hεA S1 hClearCL sep G Sel hCaseA
      Z_res hZcl hZst hZcor b_ex hb0
  exact ⟨G, Sel, D, hSpec, hBuildB D hSpec hA hEps hDisj⟩

/-- **Slot-1 + `ChildA` Sealed Reduction to Untouched Frozen `hP1A_v3` (No `∀ D`)**:
Combines unconditional Slot-1 closure (`Sub24Prot_03B`) + unconditional `ChildA` reserved body
closure (`R2B_09D3`) to prove untouched frozen `Poincare4DModern.Core.hP1A_v3` assuming ONLY
`(V0D03StageAwareCaseAChoice_ClosedLoc, R2B09E1ReservedChildBProvider)`. -/
theorem r2b_09e1_hP1A_v3_of_v15_caseA_and_reserved_childB
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hB : R2B09E1ReservedChildBProvider) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Prot_hP1A_v3_of_v15_caseA_and_joint hCaseA (r2b_09e1_v15_joint_of_reserved_childB hB)

end R2B09E1Endgame

#print axioms Poincare4DModern.Core.r2b_09e1_v15_slot3_uncond
#print axioms Poincare4DModern.Core.r2b_09e1_selectedWide_caseA_body_childA_reserve_of_closedLoc
#print axioms Poincare4DModern.Core.r2b_09e1_hP1A_v3_of_v15_caseA_and_childB_uncond_slot1_slot3
#print axioms Poincare4DModern.Core.r2b_09e1_v15_joint_of_reserved_childB
#print axioms Poincare4DModern.Core.r2b_09e1_hP1A_v3_of_v15_caseA_and_reserved_childB

end Poincare4DModern.Core
