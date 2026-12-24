import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_31_HitFreeExactLeaf4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Only actual Step-C fillings are required for the frozen V3 conclusion.
The C0 and B data may be chosen together with the fills. No UF or closed local
normal-face obligation is baked into this sufficient endpoint. -/
def Cdx24ActualFullShellStepC : Prop :=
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
              ∃ (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
                (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0),
                Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
                  (s24cParTorusShellUnion Qv))
/-- An actual full-shell Step-C construction suffices directly for the untouched V3
leaf. The extra admissible obstacle can be chosen before S1, as required. -/
theorem cdx24_sub24_v3_of_actualFullShellStepC
    (hStep : Cdx24ActualFullShellStepC) : V0Sub2_4_Round1CapSeparation_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
  obtain ⟨Z, hZcl, hZw, hZc, hBuild⟩ := hStep η_fill Qv hLift hFull outCaps probe
  refine ⟨Z ∪ s24cAngZoneUnion Qv,
    hZcl.union (s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf),
    fun k => (hZw k).union_right (s24cAngZoneUnion_disj_whitney Qv hLift k),
    fun k => (hZc k).union_right (s24cAngZoneUnion_disj_collar Qv hLift k), ?_⟩
  intro ε hε hεA S1 hClear F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hClearZ : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ Z) S1 :=
    v0Stage1ClearV3_mono_Z (Set.union_subset_union_right _ Set.subset_union_left) hClear
  have hClearAng : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv) S1 :=
    (v0Stage1ClearV3_mono_Z (Set.union_subset_union_right _ Set.subset_union_right) hClear).1
  obtain ⟨C0, B, ⟨SC⟩⟩ := hBuild hε hεA S1 hClearZ pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull outCaps S1 C0 B
    (s24cParTorusShellUnion_isClosed Qv hFull.cornerChart_lf) SC
  exact sub24_piece2_pushOffAndMove_uncond η_fill Qv hLift hFull outCaps probe hε hεA S1
    hClearAng Z_slab hZsl_cl hZsl_disj C0 B SD

/-! Exact hit-free restriction of the V3 target, with the original full shell and unchanged output. -/
def Cdx24Sub24V3_AllLocalFill : Prop :=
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
            (∀ l j, ¬ S1.isParTorus l j) →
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
theorem cdx24_sub24_v3_allLocalFill_uncond : Cdx24Sub24V3_AllLocalFill := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
  refine ⟨s24cAngZoneUnion Qv, s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf,
    fun k => s24cAngZoneUnion_disj_whitney Qv hLift k,
    fun k => s24cAngZoneUnion_disj_collar Qv hLift k, ?_⟩
  intro ε hε hεA S1 hClear hNoPar F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hClear_car := extra05E_stage1Clear_mono_Z hCar_sub hClear.1
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull outCaps hε hεA S1
    hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull outCaps S1 hClear_car C0
  apply cdx24_exact_separatedCaps_of_no_hits hFull probe hε hεA hClear.1 hZsl_cl hZsl_disj B
  intro c
  exact (hNoPar c.1.1 c.1.2.1 c.1.2.2).elim

#print axioms cdx24_sub24_v3_of_actualFullShellStepC
#print axioms cdx24_sub24_v3_allLocalFill_uncond
end Poincare4DModern.Core
