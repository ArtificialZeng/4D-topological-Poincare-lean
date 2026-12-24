import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_08_NeckGuardAudit4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The precise remaining body-preserving repair interface on selected
ClosedLoc inputs. Only genuine residual contacts of actual raw collars
require a new fill; all the frozen output fields are retained. -/
def Cdx24P2ActualBodyResidualRepair : Prop :=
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
            (hClearV3 : V0Stage1ClearV3_ClosedLoc ε
              (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
                extra05E_crescentUnion Qv ∪ Z_sub24) S1),
            let F := extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClearV3.1.1.1 x).2.2.2.1, (hClearV3.1.1.1 x).2.2.2.2⟩)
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
                ∀ i : B.Idx,
                  ¬ Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1) →
                  ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
                    (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
                    Disjoint (f '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv) ∧
                    Disjoint (f '' parabLens2D) (cdx24BodyClearResidual S1) ∧
                    (∀ p ∈ parabLens2D,
                      dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
                        (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
                          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))))

/-- The body-preserving repair directly gives the untouched exact ClosedLoc
leaf, not its relaxed NoPar counterpart. -/
theorem cdx24P2_sub24_closedLoc_of_bodyResidualRepair
    (hRepair : Cdx24P2ActualBodyResidualRepair) : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hZcl,hZw,hZc,hBuild⟩ := hRepair η_fill Qv hLift hFull oc probe
  refine ⟨Z,hZcl,hZw,hZc,?_⟩
  intro ε hε hεA S1 hClear F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨C0,B,hB⟩ := hBuild hε hεA S1 hClear pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨SC⟩ := cdx24_stepC_fullShell_of_bodyClearResidual_repair B hClear.1.2.2.1 hB
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆
      oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  exact cdx24_exact_sep_of_protected_stepC hFull (extra05E_stage1Clear_mono_Z hCar_sub hClear.1.1)
    hZsl_cl hZsl_disj B (s24cParTorusShellUnion_isClosed Qv hFull.cornerChart_lf)
    Set.Subset.rfl (cdx24_fullTorProtected_of_shell_cover S1 Set.subset_union_right) SC

/-- Exact frozen Pillar A endpoint, using the native selected ClosedLoc handoff.
The body-residual repair and Sub2.5 remain explicit independent premises. -/
theorem cdx24P2_hP1A_v3_of_bodyResidualRepair_sub25
    (hRepair : Cdx24P2ActualBodyResidualRepair)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) : Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (cdx24P2_sub24_closedLoc_of_bodyResidualRepair hRepair) h25

#print axioms cdx24P2_sub24_closedLoc_of_bodyResidualRepair
#print axioms cdx24P2_hP1A_v3_of_bodyResidualRepair_sub25
end Poincare4DModern.Core
