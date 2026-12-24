import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C2_Stage1ExtHandoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_01_Sub2V2Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Unified V3 Reduction — Module 03C: Unconditional `Sub1Ext`, `Sub2_V3` Reduction & 3-Leaf `hP1A_v3` Wiring
(`BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D`)

Locks the unified Frontier #3 V3 producer-consumer interface (`V0Stage1ExtClear` +
`V0Stage1NeckSplit516` + Obstruction-14 `S2BOwnBaseProbe` + `V0CanonicalInv2V3` from `V0_03B`),
plugging unconditionally closed `Sub1` (`V0_03C2`), `Sub2.1..2.3` (`Sub24_01` + `05E_01`),
`Sub3.1` (`V0_02B`), `Sub3.3` (`BdyV2_02`), `Sub3.4` (`V0_01B`), and `Sub4..6` (`SwarmP1AExtra_03`)
directly into untouched frozen `Poincare4DModern.Core.hP1A_v3`:

1. **Unconditional `Sub1` exports**:
   - `v0_sub1_stage1NeckHandoffV3_uncond : V0Sub1_Stage1NeckHandoffV3` (`P1AStage4Stage1Clear` +
     `(a)` `V0Stage1ExtClear` + `(a')` `V0Stage1NeckSplit516` + `(c)` `S2BOwnBaseProbe`),
   - `v0_sub1_stage1NeckHandoffExt_uncond : V0Sub1_Stage1NeckHandoffExt` (`V0_03B`).
2. **Unified V3 `Sub2` & `Sub3` interfaces**:
   - `V0Sub2_4_Round1CapSeparation_V3` (monotonically implied by `P1AExtraSub2_4_Round1CapSeparation_V2`
     via `v0_sub24V3_of_sub24V2`, additionally receiving `(a)`, `(a')`, `(c)`),
   - `V0Sub2_5_Stage2GropeResolution_V3` (producing literal `V0Round1WitnessV3` / `V0CanonicalInv2V3`),
   - `V0BdyV2Sub32FinWhitneyV3_Own` (monotonically implied by `V0_03B.V0BdyV2Sub32FinWhitneyV3`,
     additionally receiving Stage-1's `S2BOwnBaseProbe` + `hS1_own` matching `R2B_05B4B2` & `BdyV2_06A`!),
   - `v0_sub2V3_extraFull_of_sub24V3_sub25V3` & `v0_sub2Ext_extraFull_of_sub24V2_sub25V3Ext`
     (reusing closed `Sub2.1..2.3`),
   - `v0_sub3V3_extraFull_of_finWhitneySub32V3Own` (reusing closed `V0_02B` + `BdyV2_02` + `V0_01B`).
3. **Master 3-Leaf F3 V3 Reductions → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
   - `v0_hP1A_v3_of_sub2V3_sub3V3_extraFull`,
   - `v0_hP1A_v3_of_sub2Ext_sub3Ext_extraFull`,
   - `v0_hP1A_v3_of_3_v3_leaves_extraFull` (`Sub2.4_V3 + Sub2.5_V3 + Sub3.2_V3_Own → hP1A_v3`),
   - `v0_hP1A_v3_of_3_v3_leaves_strict_extraFull` (`Sub2.4_V3 + Sub2.5_V3 + V0BdyV2Sub32FinWhitneyV3 → hP1A_v3`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Unified V3 `Sub2`, `Sub3`, and `Sub3.2` Interfaces -/

section UnifiedV3Interfaces

/-- Monotonicity of `V0Stage1ClearV3` in the closed obstacle `Z_extra`. -/
lemma v0Stage1ClearV3_mono_Z
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z₁ Z₂ : Set M} (hsub : Z₁ ⊆ Z₂)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3 ε Z₂ S1) :
    V0Stage1ClearV3 ε Z₁ S1 :=
  ⟨extra05E_stage1Clear_mono_Z hsub hClear.1,
   hClear.2.1,
   v0Stage1NeckSplit516_mono_Z hsub hClear.2.2.1,
   hClear.2.2.2⟩

/-- **Unified V3 Sublemma 2 (`V0Sub2_Round1BranchHandoffV3`)**:
Takes full `V0Stage1ClearV3 ε Z_extra S1` (`P1AStage4Stage1Clear` + `(a)` `V0Stage1ExtClear` +
`(a')` `V0Stage1NeckSplit516` + `(c)` `S2BOwnBaseProbe`) and produces `S2_r1` satisfying `Inv2`. -/
def V0Sub2_Round1BranchHandoffV3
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
        V0Stage1ClearV3 ε Z_extra S1 →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Inv2 η_fill Qv hLift S1 S2_r1

/-- Zero-friction bridge: `V0Sub2_Round1BranchHandoffExt → V0Sub2_Round1BranchHandoffV3`. -/
theorem v0_sub2V3_of_sub2Ext
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hSub2 : V0Sub2_Round1BranchHandoffExt Extra Inv2) :
    V0Sub2_Round1BranchHandoffV3 Extra Inv2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨ε, Z_extra, hε, hZ_cl, hZ_w, hZ_c, hBuild⟩ := hSub2 η_fill Qv hLift hEx
  exact ⟨ε, Z_extra, hε, hZ_cl, hZ_w, hZ_c, fun S1 hV3 => hBuild S1 ⟨hV3.1, hV3.2.1⟩⟩

/-- Zero-friction bridge: `P1AStage4Sub2_Round1BranchHandoff → V0Sub2_Round1BranchHandoffV3`. -/
theorem v0_sub2V3_of_sub2
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff Extra Inv2) :
    V0Sub2_Round1BranchHandoffV3 Extra Inv2 :=
  v0_sub2V3_of_sub2Ext (v0_sub2Ext_of_sub2 hSub2)

/-- **Unified V3 Sublemma 3 (`V0Sub3_Round2ExactCoreUpdateV3`)**:
Identical to `V0_03B.V0Sub3_Round2ExactCoreUpdateExt` additionally supplying Stage-1's
`S2BOwnBaseProbe` and retained-base clearance `hS1_own` (`#106`). -/
def V0Sub3_Round2ExactCoreUpdateV3
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        Inv2 η_fill Qv hLift S1 S2_r1 →
        Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
          (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
          (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
          S2_r1)

/-- Zero-friction bridge: `V0Sub3_Round2ExactCoreUpdateExt → V0Sub3_Round2ExactCoreUpdateV3`. -/
theorem v0_sub3V3_of_sub3Ext
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hSub3 : V0Sub3_Round2ExactCoreUpdateExt Extra Inv2) :
    V0Sub3_Round2ExactCoreUpdateV3 Extra Inv2 :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hEx _ S1 _ hTorNS hKind hExt S2_r1 hInv =>
    hSub3 η_fill Qv hLift hEx S1 hTorNS hKind hExt S2_r1 hInv

/-- **Unified V3 `Sub3.2` Leaf with Stage-1 `ownProbe` (`V0BdyV2Sub32FinWhitneyV3_Own`)**:
Exact `V0_03B.V0BdyV2Sub32FinWhitneyV3` plus Stage-1's `(ownProbe : S2BOwnBaseProbe Qv hLift)` and
`hS1_own`, matching `R2B_05B4B2.r2b_stepC_pass1_clear_stage1_nobB` and
`BdyV2_06A.bdyV2_stage2_GA_all_caps_str_nobB` word for word! -/
def V0BdyV2Sub32FinWhitneyV3_Own (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
        (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B),
        (∀ m k : Qv.Q.S.κ,
          Disjoint (Set.range (S'.sphere m).core)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
             Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
        Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)

/-- Monotonicity: `V0BdyV2Sub32FinWhitneyV3 Extra → V0BdyV2Sub32FinWhitneyV3_Own Extra`. -/
theorem v0_sub32V3Own_of_sub32V3 {Extra : P1AStage3ExtraPred}
    (h32 : V0BdyV2Sub32FinWhitneyV3 Extra) :
    V0BdyV2Sub32FinWhitneyV3_Own Extra :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hEx _ S1 _ hTorNS hKind hExt S2_r1 W3 S' hCapClear =>
    h32 η_fill Qv hLift hEx S1 hTorNS hKind hExt S2_r1 W3 S' hCapClear

/-- **Monotonic `V0_02B` + `BdyV2_02` + `V0_01B` Closure of `V0Sub3_Round2ExactCoreUpdateV3` (`ExtraFull`)**:
Closes ALL of `F3-Sub3` (`Sub3.1 + Sub3.3 + Sub3.4` unconditionally plugged in) from the single
leaf `V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`! -/
theorem v0_sub3V3_extraFull_of_finWhitneySub32V3Own
    (h32 : V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred) :
    V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 hInv3
  obtain ⟨W3⟩ := hInv3
  obtain ⟨S', hCapClear⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
    η_fill Qv hLift hFull S1 hTorNS S2_r1 W3.toV2
  obtain ⟨D'⟩ := h32 η_fill Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).2⟩) sep

/-- **Monotonic `V0_02B` + `BdyV2_02` + `V0_01B` Closure of `V0Sub3_Round2ExactCoreUpdateV3` (`ExtraCore`)**! -/
theorem v0_sub3V3_extraCore_of_finWhitneySub32V3Own
    (h32 : V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraCorePred) :
    V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraCorePred V0CanonicalInv2V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCore ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 hInv3
  obtain ⟨W3⟩ := hInv3
  obtain ⟨S', hCapClear⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraCore
    η_fill Qv hLift hCore S1 hTorNS S2_r1 W3.toV2
  obtain ⟨D'⟩ := h32 η_fill Qv hLift hCore ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).2⟩) sep

end UnifiedV3Interfaces

/-! ## Section 2: Unified V3 `Sub2.4_V3`, `Sub2.5_V3` & Master `Sub2` Reduction (Reusing Closed `Sub2.1..2.3`) -/

section UnifiedV3Sub2Leaves

/-- **Unified V3 `Sub2.4` Leaf (`V0Sub2_4_Round1CapSeparation_V3`)** (owned by `@f3-sub2-45`):
Exact V3 upgrade of `05E_01.P1AExtraSub2_4_Round1CapSeparation_V2`, supplying full `V0Stage1ClearV3`
(`P1AStage4Stage1Clear` + `(a)` `V0Stage1ExtClear` + `(a')` `V0Stage1NeckSplit516` + `(c)` `ownProbe`)
and targeting `Extra05Round1SeparatedCapsV2` (whose `C_parA/B` open cores already avoid `b_A ∪ b_B`!). -/
def V0Sub2_4_Round1CapSeparation_V3 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift),
      ∃ Z_sub24 : Set M,
        IsClosed Z_sub24 ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_sub24) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_sub24) ∧
        ∀ {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
          (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4),
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (hClearV3 : V0Stage1ClearV3 ε
              (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
                extra05E_crescentUnion Qv ∪ Z_sub24) S1),
            let F := extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClearV3.1.1 x).2.2.2.1, (hClearV3.1.1 x).2.2.2.2⟩)
            ∀ (pair : ∀ a b : F.Idx,
                SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill) Qv.Q.bodyObstacle_v4
                  (F.cap a).disc.core (F.cap b).disc.core
                  {p : ClosedD2 × ClosedD2 |
                    (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                    (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                  (fun p => manifoldTransverseSign4D P.orient
                    (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
              (Z_slab : Set M),
              IsClosed Z_slab →
              Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
              (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
                ∃ D' : C(ClosedD2, M),
                  (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
                    whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                      p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                      ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                  Set.range D' ⊆ Z_slab ∧
                  HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) →
              Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

/-- Zero-friction bridge: any proof of `P1AExtraSub2_4_Round1CapSeparation_V2` immediately implies
`V0Sub2_4_Round1CapSeparation_V3`! -/
theorem v0_sub24V3_of_sub24V2
    (h24 : P1AExtraSub2_4_Round1CapSeparation_V2) :
    V0Sub2_4_Round1CapSeparation_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, hBuild⟩ := h24 η_fill Qv hLift hFull oc probe
  exact ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, fun hε hεA S1 hClearV3 pair Z_slab hZs_cl hZs_disj hZs_disc =>
    hBuild hε hεA S1 hClearV3.1 pair Z_slab hZs_cl hZs_disj hZs_disc⟩

/-- **Unified V3 `Sub2.5` Leaf (`V0Sub2_5_Stage2GropeResolution_V3`)** (owned by `@f3-sub2-123`):
Exact V3 upgrade of `05E_01.P1AExtraSub2_5_Stage2GropeResolution_V2`, supplying full `V0Stage1ClearV3`
and `Extra05Round1SeparatedCapsV2`, and outputting literal **`V0Round1WitnessV3`**
(`V0CanonicalInv2V3` from `V0_03B` — adding `hGA_openBody_clear_bB` and `hGB_openBody_clear_bB`)! -/
def V0Sub2_5_Stage2GropeResolution_V3 : Prop :=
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
        Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

/-- Variant of `V0Sub2_5_Stage2GropeResolution_V3` taking only `V0Stage1ClearExt` (`V0_03B`). -/
def V0Sub2_5_Stage2GropeResolution_V3_Ext : Prop :=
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
        V0Stage1ClearExt ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

/-- Zero-friction bridge: `V0Sub2_5_Stage2GropeResolution_V3_Ext → V0Sub2_5_Stage2GropeResolution_V3`. -/
theorem v0_sub25V3_of_sub25V3Ext
    (h25 : V0Sub2_5_Stage2GropeResolution_V3_Ext) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull oc probe _ hε hεA S1 hClearV3 sep =>
    h25 η_fill Qv hLift hFull oc probe hε hεA S1 ⟨hClearV3.1, hClearV3.2.1⟩ sep

/-- **Unified V3 `Sub2` Master Reduction (`ExtraFull`, literal `V0CanonicalInv2V3`)**:
Reuses ALL unconditionally closed `Sub2.1..2.3` machinery (`Sub24_01` + `05E_01`) to reduce
`V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` strictly to
`V0Sub2_4_Round1CapSeparation_V3` + `V0Sub2_5_Stage2GropeResolution_V3`! -/
theorem v0_sub2V3_extraFull_of_sub24V3_sub25V3
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨Z_sub24, hZ24_cl, hZ24_whit, hZ24_col, h24_build⟩ :=
    h24 η_fill Qv hLift hFull oc probe
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j =>
        exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
          (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    min_le_right _ _
  let Z_core : Set M :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right
      (hZ24_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right
      (hZ24_col k)
  refine ⟨ε, Z_extra, fun i => (hε_bounds i).1, hZextra_cl, hZextra_whit, hZextra_col,
    fun S1 hClearV3 => ?_⟩
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearV3.1.1 x).2.2.2.1, (hClearV3.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨sep⟩ := h24_build hε_bounds hε_capA S1 hClearV3 pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  exact h25 η_fill Qv hLift hFull oc probe hε_bounds hε_capA S1
    (v0Stage1ClearV3_mono_Z subset_union_left hClearV3) sep

/-- Direct reduction to `V0_03B.V0Sub2_Round1BranchHandoffExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`
from `P1AExtraSub2_4_Round1CapSeparation_V2` + `V0Sub2_5_Stage2GropeResolution_V3_Ext`. -/
theorem v0_sub2Ext_extraFull_of_sub24V2_sub25V3Ext
    (h24 : P1AExtraSub2_4_Round1CapSeparation_V2)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3_Ext) :
    V0Sub2_Round1BranchHandoffExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨Z_sub24, hZ24_cl, hZ24_whit, hZ24_col, h24_build⟩ :=
    h24 η_fill Qv hLift hFull oc probe
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j =>
        exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
          (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    min_le_right _ _
  let Z_core : Set M :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right
      (hZ24_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right
      (hZ24_col k)
  refine ⟨ε, Z_extra, fun i => (hε_bounds i).1, hZextra_cl, hZextra_whit, hZextra_col,
    fun S1 hClearExt => ?_⟩
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearExt.1.1 x).2.2.2.1, (hClearExt.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨sep⟩ := h24_build hε_bounds hε_capA S1 hClearExt.1 pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  exact h25 η_fill Qv hLift hFull oc probe hε_bounds hε_capA S1
    ⟨extra05E_stage1Clear_mono_Z subset_union_left hClearExt.1, hClearExt.2⟩ sep

end UnifiedV3Sub2Leaves

/-! ## Section 3: Master Unconditional-`Sub1` V3 Reductions → Untouched Frozen `Poincare4DModern.Core.hP1A_v3` -/

section MasterV3Reductions

/-- **Parametric Unified V3 Stage-4 Reduction (plugging unconditional `v0_sub1_stage1NeckHandoffV3_uncond`)**! -/
theorem v0_torus_of_sub2V3_sub3V3
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hSub2 : V0Sub2_Round1BranchHandoffV3 Extra Inv2)
    (hSub3 : V0Sub3_Round2ExactCoreUpdateV3 Extra Inv2) :
    P1AStage4TorusAttachmentsWithExtraHyp Extra := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨ε, Z_extra, hε, hZ_cl, hZ_whit, hZ_col, hS2⟩ :=
    hSub2 η_fill Qv hLift hEx
  obtain ⟨S1, hClear, hExt, hSplit, ownProbe, hS1_own⟩ :=
    v0_sub1_stage1NeckHandoffV3_uncond η_fill Qv hLift ε hε Z_extra hZ_cl hZ_whit hZ_col
  obtain ⟨S2_r1, hInv2⟩ := hS2 S1 ⟨hClear, hExt, hSplit, ownProbe, hS1_own⟩
  obtain ⟨U⟩ :=
    hSub3 η_fill Qv hLift hEx ownProbe S1 hS1_own hClear.2.1 hClear.2.2.1 hExt S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **2-Sublemma Unified V3 Reduction → Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (`ExtraFull`)**! -/
theorem v0_hP1A_v3_of_sub2V3_sub3V3_extraFull
    {Inv2 : P1AStage4Round1InvPred}
    (hSub2 : V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred Inv2)
    (hSub3 : V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred Inv2) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra swarmP1AExtra_exists_v5_and_extraFull
    (v0_torus_of_sub2V3_sub3V3 hSub2 hSub3)

/-- **2-Sublemma `V0_03B` Reduction → Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (`ExtraFull`)**,
plugging unconditional `v0_sub1_stage1NeckHandoffExt_uncond`! -/
theorem v0_hP1A_v3_of_sub2Ext_sub3Ext_extraFull
    {Inv2 : P1AStage4Round1InvPred}
    (hSub2 : V0Sub2_Round1BranchHandoffExt SwarmP1AStage3ExtraFullPred Inv2)
    (hSub3 : V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred Inv2) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraFull
    v0_sub1_stage1NeckHandoffExt_uncond hSub2 hSub3

/-- **MASTER 3-LEAF UNIFIED V3 REDUCTION → UNTOUCHED FROZEN `Poincare4DModern.Core.hP1A_v3`**:
Plugs unconditionally closed `Sub1V3`, `Sub2.1..2.3`, `Sub3.1` (`V0_02B`), `Sub3.3` (`BdyV2_02`),
`Sub3.4` (`V0_01B`), and `Sub4..6` (`SwarmP1AExtra_03`), leaving ONLY the 3 open F3 leaves:
`V0Sub2_4_Round1CapSeparation_V3`, `V0Sub2_5_Stage2GropeResolution_V3`, and
`V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`! -/
theorem v0_hP1A_v3_of_3_v3_leaves_extraFull
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3)
    (h32 : V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_sub2V3_sub3V3_extraFull
    (v0_sub2V3_extraFull_of_sub24V3_sub25V3 h24 h25)
    (v0_sub3V3_extraFull_of_finWhitneySub32V3Own h32)

/-- Strict variant taking `V0_03B.V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred` verbatim. -/
theorem v0_hP1A_v3_of_3_v3_leaves_strict_extraFull
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3)
    (h32 : V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_3_v3_leaves_extraFull h24 h25 (v0_sub32V3Own_of_sub32V3 h32)

end MasterV3Reductions

#print axioms v0Stage1ClearV3_mono_Z
#print axioms v0_sub2V3_of_sub2Ext
#print axioms v0_sub3V3_of_sub3Ext
#print axioms v0_sub32V3Own_of_sub32V3
#print axioms v0_sub3V3_extraFull_of_finWhitneySub32V3Own
#print axioms v0_sub24V3_of_sub24V2
#print axioms v0_sub25V3_of_sub25V3Ext
#print axioms v0_sub2V3_extraFull_of_sub24V3_sub25V3
#print axioms v0_sub2Ext_extraFull_of_sub24V2_sub25V3Ext
#print axioms v0_hP1A_v3_of_sub2V3_sub3V3_extraFull
#print axioms v0_hP1A_v3_of_sub2Ext_sub3Ext_extraFull
#print axioms v0_hP1A_v3_of_3_v3_leaves_extraFull
#print axioms v0_hP1A_v3_of_3_v3_leaves_strict_extraFull

end Poincare4DModern.Core
