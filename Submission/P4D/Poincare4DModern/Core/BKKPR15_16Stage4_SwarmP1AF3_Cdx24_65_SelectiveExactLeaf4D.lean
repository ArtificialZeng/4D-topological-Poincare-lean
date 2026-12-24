import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_64_SelectiveCoreProtection4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Actual selective Whitney protection. Compared with the full guard
interface, this permits all discs without original interior B hits to cross the
parallel-torus guard. It keeps the native V3 quantifiers and the exact output. -/
def Cdx24ActualSelectiveWhitneyProtection : Prop :=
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
                (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
                (K_par : Set M), IsClosed K_par ∧
                ∃ D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par,
                  ∀ i : B.Idx, (∃ k p v, p ∈ parabLensInt2D ∧
                    (D.W i).wCore p = (outCaps.toF3S2.clean.capB k).disc.core v) →
                    Disjoint ((D.W i).wCore '' parabLens2D) (cdx24ExactClosedParGuardUnion Qv)


theorem cdx24_sub24_v3_of_selectiveWhitneyProtection
    (hStep : Cdx24ActualSelectiveWhitneyProtection) : V0Sub2_4_Round1CapSeparation_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hZcl,hZw,hZc,hBuild⟩ := hStep η_fill Qv hLift hFull oc probe
  refine ⟨Z,hZcl,hZw,hZc,?_⟩
  intro ε hε hεA S1 hClear F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨C0,B,Kpar,hK,D,hD⟩ := hBuild hε hεA S1 hClear pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆
      oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  exact cdx24_exact_sep_of_Bhit_core_clear hFull (extra05E_stage1Clear_mono_Z hCar_sub hClear.1)
    hZsl_cl hZsl_disj hK D hD

/-- The earlier least-guard construction implies the selective hypothesis.
This direction follows by reusing its actual Step D / E.1 data. -/
theorem cdx24_selectiveWhitneyProtection_of_leastGuard
    (hStep : Cdx24ActualLeastGuardStepC) : Cdx24ActualSelectiveWhitneyProtection := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hZcl,hZw,hZc,hBuild⟩ := hStep η_fill Qv hLift hFull oc probe
  refine ⟨Z,hZcl,hZw,hZc,?_⟩
  intro ε hε hεA S1 hClear F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨C0,B,⟨SC⟩⟩ := hBuild hε hεA S1 hClear pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆
      oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hK := cdx24_leastPostGuard_spec hFull S1
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull oc S1 C0 B hK.1 SC
  obtain ⟨D_sub⟩ := sub24_pullIn_outerAnnulus_hits Qv hLift hFull oc S1
    (extra05E_stage1Clear_mono_Z hCar_sub hClear.1) C0 B hK.1
    (hK.2.1.trans (cdx24_exactClosedParGuardUnion_sub_narrow.trans (s24cNarrowParShellClUnion_sub_shell Qv))) SD
  let D := sub24_innerHits_to_s24c D_sub
  refine ⟨C0,B,cdx24LeastPostGuard S1,hK.1,D,?_⟩
  intro i _
  have hSub : cdx24ExactClosedParGuardUnion Qv ⊆ s24cStage1Obs Qv hLift S1 (cdx24LeastPostGuard S1) :=
    (cdx24_fullTorProtected_iff_exactClosedGuard hFull S1 hK.1).1 hK.2.2.1
  exact ((D.W i).disj_K.mono_left (fun y hy => by
    obtain ⟨p,hp,rfl⟩ := hy
    exact v6attack_wCore_mem_thickening (D.W i) hp)).mono_right hSub

#print axioms cdx24_sub24_v3_of_selectiveWhitneyProtection
#print axioms cdx24_selectiveWhitneyProtection_of_leastGuard
end Poincare4DModern.Core
