import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_77_GuardedE2Driver4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Selected actual E.1 family with guard-clear B-hit transitions.
Neither a full protected shell nor full Whitney-core clearance is required. -/
def Cdx24SelectedGuardedBhitSteps : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
            extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv) S1 →
        ∀ (Z_slab : Set M), IsClosed Z_slab → Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
        ∀ (C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab)
          (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0),
          Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B ∅ →
          ∃ D' : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B ∅,
            Cdx24GuardedBhitStep Qv hLift oc S1 Z_slab C0 B D' 

theorem cdx24_sub24_closedLoc_of_selectedGuardedBhitSteps
    (hRepair : Cdx24SelectedGuardedBhitSteps) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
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
    (cdx24_parTorSweepStep_of_wallPreclear cdx24_twoWallPreclear_uncond Qv hLift hFull outCaps probe
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3 sph)
  obtain ⟨D',hD'⟩ := hRepair η_fill Qv hLift hFull outCaps probe hε hεA S1 hClearV3
    Z_slab hZsl_cl hZsl_disj C0 B D_empty
  obtain ⟨E2,hE2⟩ := cdx24_stepE2_of_guardedBhitStep Qv hLift outCaps S1 Z_slab
    hZsl_cl hZsl_disj C0 B D' hD'
  apply cdx24_stepF_exact_of_MB_clear Qv hLift hFull outCaps S1 hClear_car C0 B isClosed_empty D' E2
  intro k l sgn a ρ ha0 ha hρ0 hρ
  rw [Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ hy
  rcases hE2 k u with he | hm
  · exact Set.disjoint_left.mp (outCaps.toF3S2.validB.hCoreDisjPar k l sgn ha0 ha hρ0 hρ)
      ⟨u,he.symm⟩ hy
  · apply hm
    obtain ⟨z,hz,heq⟩ := hy
    rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le ha0 ha) hρ0 (extra05_rho_le_32_of_le ha hρ)).torusMap_eq] at heq
    exact Set.mem_iUnion.mpr ⟨l,_,⟨sgn,a,ρ,ha0,ha,hρ0,hρ,z,hz,rfl⟩,heq⟩

/-- Exact frozen root-facing Pillar A theorem with the selected repair and
the unchanged Sub2.5 leaf. No global cap-restoration premise is used. -/
theorem cdx24_hP1A_v3_of_selectedGuardedBhitSteps_sub25
    (hRepair : Cdx24SelectedGuardedBhitSteps)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) : Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (cdx24_sub24_closedLoc_of_selectedGuardedBhitSteps hRepair) h25

#print axioms cdx24_sub24_closedLoc_of_selectedGuardedBhitSteps
#print axioms cdx24_hP1A_v3_of_selectedGuardedBhitSteps_sub25
end Poincare4DModern.Core
