import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_59_StaticGuardAllLocalObstruction4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Exact protected-fill interface with no guard choice left. The least
closed postguard is fixed by the actual handoff, not selected as part of
the filling proof. -/
def Cdx24ActualLeastGuardStepC : Prop :=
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
                Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B (cdx24LeastPostGuard S1))


theorem cdx24_actualLeastGuardStepC_iff_protected :
    Cdx24ActualLeastGuardStepC ↔ Cdx24ActualProtectedStepC := by
  constructor
  · intro hStep η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
    obtain ⟨Z,hZcl,hZw,hZc,hBuild⟩ := hStep η_fill Qv hLift hFull outCaps probe
    refine ⟨Z,hZcl,hZw,hZc,?_⟩
    intro ε hε hεA S1 hClear F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
    obtain ⟨C0,B,SC⟩ := hBuild hε hεA S1 hClear pair Z_slab hZsl_cl hZsl_disj hZsl_disc
    have hLeast := cdx24_leastPostGuard_spec hFull S1
    exact ⟨C0,B,cdx24LeastPostGuard S1,hLeast.1,
      hLeast.2.1.trans (cdx24_exactClosedParGuardUnion_sub_narrow.trans (s24cNarrowParShellClUnion_sub_shell Qv)),
      hLeast.2.2.1,SC⟩
  · intro hStep η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
    obtain ⟨Z,hZcl,hZw,hZc,hBuild⟩ := hStep η_fill Qv hLift hFull outCaps probe
    refine ⟨Z,hZcl,hZw,hZc,?_⟩
    intro ε hε hεA S1 hClear F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
    obtain ⟨C0,B,K_par,hK,_hsub,hCov,⟨SC⟩⟩ := hBuild hε hεA S1 hClear pair Z_slab hZsl_cl hZsl_disj hZsl_disc
    have hLeast := cdx24_leastPostGuard_spec hFull S1
    have hSub := hLeast.2.2.2 hK hCov
    have hObs : s24cStage1Obs Qv hLift S1 (cdx24LeastPostGuard S1) ⊆
        s24cStage1Obs Qv hLift S1 K_par := by
      rw [cdx24_stage1Obs_eq_empty_union S1 (cdx24LeastPostGuard S1),cdx24_stage1Obs_eq_empty_union S1 K_par]
      exact Set.union_subset_union_right _ hSub
    exact ⟨C0,B,⟨{
      f_core := SC.f_core
      hf_cont := SC.hf_cont
      hf_bdry := SC.hf_bdry
      hf_disj := fun i => (SC.hf_disj i).mono_right hObs
      hf_shell := SC.hf_shell }⟩⟩

/-- Literal frozen V3 target with its original universal quantifiers and
all original separated-cap fields. The least-guard filling proposition
is the sole still-required premise of this bridge. -/
theorem cdx24_sub24_v3_of_actualLeastGuardStepC
    (hStep : Cdx24ActualLeastGuardStepC) : V0Sub2_4_Round1CapSeparation_V3 :=
  cdx24_sub24_v3_of_actualProtectedStepC (cdx24_actualLeastGuardStepC_iff_protected.mp hStep)

#print axioms cdx24_actualLeastGuardStepC_iff_protected
#print axioms cdx24_sub24_v3_of_actualLeastGuardStepC
end Poincare4DModern.Core
