import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_78_GuardedStepRoot4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Literal V3 input with a guarded local Step E.2 transition. This accepts
the original universal handoff, and keeps every exact separated-cap field. -/
def Cdx24ActualGuardedBhitSteps : Prop :=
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
                  Cdx24GuardedBhitStep Qv hLift outCaps S1 Z_slab C0 B D


theorem cdx24_sub24_v3_of_actualGuardedBhitSteps
    (hStep : Cdx24ActualGuardedBhitSteps) : V0Sub2_4_Round1CapSeparation_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hZcl,hZw,hZc,hBuild⟩ := hStep η_fill Qv hLift hFull oc probe
  refine ⟨Z,hZcl,hZw,hZc,?_⟩
  intro ε hε hεA S1 hClear F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨C0,B,Kpar,hK,D,hD⟩ := hBuild hε hεA S1 hClear pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆
      oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  obtain ⟨E2,hE2⟩ := cdx24_stepE2_of_guardedBhitStep Qv hLift oc S1 Z_slab
    hZsl_cl hZsl_disj C0 B D hD
  apply cdx24_stepF_exact_of_MB_clear Qv hLift hFull oc S1
    (extra05E_stage1Clear_mono_Z hCar_sub hClear.1) C0 B hK D E2
  intro k l sgn a ρ ha0 ha hρ0 hρ
  rw [Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ hy
  rcases hE2 k u with he | hm
  · exact Set.disjoint_left.mp (oc.toF3S2.validB.hCoreDisjPar k l sgn ha0 ha hρ0 hρ)
      ⟨u,he.symm⟩ hy
  · apply hm
    obtain ⟨z,hz,heq⟩ := hy
    rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le ha0 ha) hρ0 (extra05_rho_le_32_of_le ha hρ)).torusMap_eq] at heq
    exact Set.mem_iUnion.mpr ⟨l,_,⟨sgn,a,ρ,ha0,ha,hρ0,hρ,z,hz,rfl⟩,heq⟩


#print axioms cdx24_sub24_v3_of_actualGuardedBhitSteps
end Poincare4DModern.Core
