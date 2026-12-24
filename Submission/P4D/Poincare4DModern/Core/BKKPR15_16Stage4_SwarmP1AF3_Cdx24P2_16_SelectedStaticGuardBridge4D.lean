import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The remaining static contact force, with the correct pre-Stage-1
quantifier order. No dynamic sweep, cap, or meridian oracle remains. -/
def Cdx24P2ExposedContactForce : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ Z : Set M, IsClosed Z ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z) ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) ∧
      ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε Z S1 → Cdx24P2ExposedContactsClear S1

/-- The selected exact interface follows from the three static exposed
contact tests alone. All geometric sweeps and exact D/E/F are discharged. -/
theorem cdx24P2_sub24_closedLoc_of_exposedContactForce
    (hForce : Cdx24P2ExposedContactForce) : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
  obtain ⟨Z,hZcl,hZw,hZc,hZforce⟩ := hForce η_fill Qv hLift hFull
  refine ⟨Z ∪ s24cAngZoneUnion Qv,
    hZcl.union (s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf),
    fun k => (hZw k).union_right (s24cAngZoneUnion_disj_whitney Qv hLift k),
    fun k => (hZc k).union_right (s24cAngZoneUnion_disj_collar Qv hLift k), ?_⟩
  intro ε hε hεA S1 hClearV3 F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ (Z ∪ s24cAngZoneUnion Qv) :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hProbe_sub : probe.Z_probe ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ (Z ∪ s24cAngZoneUnion Qv) :=
    Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hCresc_sub : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ (Z ∪ s24cAngZoneUnion Qv) :=
    Set.subset_union_right.trans Set.subset_union_left
  have hAng_sub : s24cAngZoneUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ (Z ∪ s24cAngZoneUnion Qv) :=
    Set.subset_union_right.trans Set.subset_union_right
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

  have hZ_sub : Z ⊆ outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
      extra05E_crescentUnion Qv ∪ (Z ∪ s24cAngZoneUnion Qv) :=
    Set.subset_union_left.trans Set.subset_union_right
  have hContacts := hZforce ε S1 (v0Stage1ClearV3_closedLoc_mono_Z hZ_sub hClearV3)
  obtain ⟨G,hGuard,hCover⟩ := (cdx24P2_exists_exact_postGuard_iff hFull S1
    hClearV3.1.2.2.1 hClearV3.1.1.2.2.1 hClearV3.2).2 hContacts
  exact cdx24P2_exact_sep_of_postGuard hFull outCaps probe S1
    hCar_sub hProbe_sub hCresc_sub hClearV3 sph hGuard hCover hZsl_cl hZsl_disj C0 B

theorem cdx24P2_hP1A_v3_of_exposedContactForce_sub25
    (hForce : Cdx24P2ExposedContactForce)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) : Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (cdx24P2_sub24_closedLoc_of_exposedContactForce hForce) h25

#print axioms cdx24P2_sub24_closedLoc_of_exposedContactForce
#print axioms cdx24P2_hP1A_v3_of_exposedContactForce_sub25
end Poincare4DModern.Core
