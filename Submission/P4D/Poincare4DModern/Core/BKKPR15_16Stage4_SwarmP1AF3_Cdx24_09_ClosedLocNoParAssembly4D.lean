import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_08_SweepPass2AndInnerHits4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- End-to-end assembly of the closed-local-fill NoPar variant with the actual sweep guard.
This is a conditional result, not the frozen V3 leaf. -/
theorem cdx24_v3_closedLoc_noPar_of_parTorSweepStep
    (hParTor :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
        (outCaps : Sub24OutwardCaps Qv hLift)
        (probe : Sub24ForeignBaseProbe Qv hLift)
        {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
        (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
        (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (_hClearV3 : V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
            extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv) S1)
        (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅),
        Cdx24ParTorSweepStepEmpty η_fill Qv hLift S1 sph) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
  refine ⟨s24cAngZoneUnion Qv,
    s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf,
    fun k => s24cAngZoneUnion_disj_whitney Qv hLift k,
    fun k => s24cAngZoneUnion_disj_collar Qv hLift k, ?_⟩
  intro ε hε hεA S1 hClearV3 F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hProbe_sub : probe.Z_probe ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hCresc_sub : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right.trans Set.subset_union_left
  have hAng_sub : s24cAngZoneUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right
  have hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClearV3.1.1
  have hS1_f3s2 : F3S2Stage1ClearHyp outCaps.toF3S2.clean ε S1 := {
    par_bounds := hClear_car.1
    tor_exact_clear := hClear_car.2.1
    kind_clear := hClear_car.2.2.1
    extra_clear := hClear_car.2.2.2.1
    retained_disj_outCaps := hClear_car.2.2.2.2.1
    retained_disj_origCaps := hClear_car.2.2.2.2.2
  }
  have hS1_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClearV3.1.1.2.2.2.2.1 l).mono_right hProbe_sub
  have hS1_ang : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 (s24cAngZoneUnion Qv) :=
    (extra05E_stage1Clear_mono_Z hAng_sub hClearV3.1.1).2.2.2.1
  -- Engine 1 (`S24C_01B`): global Round-1 contraction spheres `sph m`:
  obtain ⟨sph⟩ := s24c_exists_round1Spheres_all Qv hLift hFull outCaps probe S1
    hS1_f3s2 hS1_probe hS1_ang (fun _ => ∅)
    (fun _ => isClosed_empty) (fun _ => disjoint_empty _)
    (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
  -- Engine 2 (`Sub24_03A2`): Stage-0 clean parallel caps `C0`:
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull outCaps hε hεA S1
    hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  -- Engine 3 (`S24C_03B2`): Round-1 Step-B raw collars & fills `B`:
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull outCaps S1 hClear_car C0
  -- Engines 4–6 (`V0_03D_02B`): Steps C + D + E.1 at `K_par = ∅`:
  obtain ⟨D_empty⟩ := cdx24_stepE1_innerHits_empty_of_parTorSweepStep Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3 C0 B sph
    (hParTor η_fill Qv hLift hFull outCaps probe hε hεA S1 hClearV3 sph)
  -- Engines 7–8 (`Sub24_05D1B` + `Sub24_05D2`): Steps E.2 + F at `K_par = ∅`:
  exact sub24_innerHitsEmpty_to_separatedCapsNoPar Qv hLift hFull outCaps S1
    hClear_car hZsl_cl hZsl_disj C0 B D_empty


#print axioms cdx24_v3_closedLoc_noPar_of_parTorSweepStep
end Poincare4DModern.Core
