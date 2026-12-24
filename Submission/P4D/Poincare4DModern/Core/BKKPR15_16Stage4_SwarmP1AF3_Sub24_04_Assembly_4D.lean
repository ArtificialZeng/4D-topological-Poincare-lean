import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04B2_Round1StepDFinWhitney4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.4` — Assembly Theorem (`Sub24_04_Assembly_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_04_Assembly_4D`)

Assembles the full compiled Round-1 cap-separation pipeline for Frontier #3 `Sub2.4`
(`P1AExtraSub2_4_Round1CapSeparation_V2`), executing all 6 compiled engines in sequence:
1. `S24C_01A` (`s24cAngZoneUnion`, `s24cParTorusShellUnion`),
2. `S24C_01B` (`s24c_exists_round1Spheres_all` — Round-1 contraction spheres `sph m`),
3. `Sub24_03A2` (`sub24_stage0_clean_family_exists` — Stage-0 clean parallel caps `C0`),
4. `S24C_03B2` (`s24c_stageB_collar_and_raw_fill` — Round-1 Step-B raw collars & fills `B`),
5. `S24C_04B1` (`s24c_stepC_clear_all` — Round-1 Step-C Stage-1 clearing `SC`),
6. `S24C_04B2` (`s24c_stepD_finWhitney_sweep` — Round-1 Step-D `FinWhitney` family `SD`),

reducing `P1AExtraSub2_4_Round1CapSeparation_V2` to **`k = 2`** explicit named hypotheses:
- `Sub24Piece1_StepCOracle`: discharge `S24CRound1StepCOracle` for `(S1, sph, s24cParTorusShellUnion Qv)`;
- `Sub24Piece2_PushOffAndMove`: Step-E/F embedding, Fig. 15.9 push-off + pairing update, and
  sequential Whitney move `SD → Extra05Round1SeparatedCapsV2`.

Also proves `sub24_sep_openCpar_clear_capBdy`, certifying that any `Extra05Round1SeparatedCapsV2`
natively satisfies the `V0CanonicalInv2V3` `b_A / b_B` open-core clearance requirement.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Sub24Assembly

/-- **Named Piece 1 (`Sub24Piece1_StepCOracle`)**:
Discharges the Round-1 Step-C clearing oracle `S24CRound1StepCOracle` for the global contraction
sphere family `sph` and parallel-torus shell obstacle `s24cParTorusShellUnion Qv`. -/
def Sub24Piece1_StepCOracle : Prop :=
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
        P1AStage4Stage1Clear ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
            extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv) S1 →
        ∀ (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅),
          S24CRound1StepCOracle η_fill Qv hLift S1 sph (s24cParTorusShellUnion Qv)

/-- **Named Piece 2 (`Sub24Piece2_PushOffAndMove`)**:
Given the Stage-0 clean parallel caps `C0`, Step-B raw collars `B`, and Step-D `FinWhitney`
disc family `SD` clearing `s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)`, executes
Whitney-disc embedding, Fig. 15.9 push-off + pairing update (`M_0 → M_1`), and sequential
Whitney moves (`C_par → (C_parA, C_parB)`) to package `Extra05Round1SeparatedCapsV2`. -/
def Sub24Piece2_PushOffAndMove : Prop :=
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
        P1AStage4Stage1Clear ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
            extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv) S1 →
        ∀ (Z_slab : Set M),
          IsClosed Z_slab →
          Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
          ∀ (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
            (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0),
            S24CStepDFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B
              (s24cParTorusShellUnion Qv) →
            Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

/-- Monotonicity of `SwarmV5GeomStage1ExtraClear` in the closed obstacle `Z_extra`. -/
private lemma sub24_stage1ExtraClear_mono
    {η : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {A B : Set M} (hAB : A ⊆ B)
    (hB : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 B) :
    SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 A := fun l j => by
  have h := hB l j
  revert h
  generalize S1.kind l j = kd
  intro h
  cases kd with
  | localFill =>
    exact ⟨h.1.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hAB)),
           h.2.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hAB))⟩
  | parallelTorus =>
    rcases h with ⟨K_n, hKc, hsub, hdisj⟩
    exact ⟨K_n, hKc, hsub,
      hdisj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hAB))⟩

/-- Monotonicity of `P1AStage4Stage1Clear` in the obstacle `Z_extra`. -/
private lemma sub24_stage1Clear_mono
    {η : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {A B : Set M} (hAB : A ⊆ B)
    (hB : P1AStage4Stage1Clear ε B S1) :
    P1AStage4Stage1Clear ε A S1 :=
  ⟨hB.1, hB.2.1, hB.2.2.1, sub24_stage1ExtraClear_mono hAB hB.2.2.2.1,
   fun k => (hB.2.2.2.2.1 k).mono_right hAB, hB.2.2.2.2.2⟩

/-- **Frontier #3 `Sub2.4` Assembly Theorem (`sub24_of_pieces`)**:
Wires all 6 compiled Round-1 engines (`S24C_01A`, `S24C_01B`, `Sub24_03A2`, `S24C_03B2`,
`S24C_04B1`, `S24C_04B2`) end-to-end into `P1AExtraSub2_4_Round1CapSeparation_V2` modulo
`k = 2` explicit named hypotheses (`Sub24Piece1_StepCOracle`, `Sub24Piece2_PushOffAndMove`). -/
theorem sub24_of_pieces
    (hP1 : Sub24Piece1_StepCOracle)
    (hP2 : Sub24Piece2_PushOffAndMove) :
    P1AExtraSub2_4_Round1CapSeparation_V2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
  refine ⟨s24cAngZoneUnion Qv,
    s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf,
    fun k => s24cAngZoneUnion_disj_whitney Qv hLift k,
    fun k => s24cAngZoneUnion_disj_collar Qv hLift k, ?_⟩
  intro ε hε hεA S1 hClear F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  -- Extract individual obstacle clearances from `hClear`:
  have hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hProbe_sub : probe.Z_probe ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hAng_sub : s24cAngZoneUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right
  have hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1 :=
    sub24_stage1Clear_mono hCar_sub hClear
  have hS1_f3s2 : F3S2Stage1ClearHyp outCaps.toF3S2.clean ε S1 := {
    par_bounds := hClear_car.1
    tor_exact_clear := hClear_car.2.1
    kind_clear := hClear_car.2.2.1
    extra_clear := hClear_car.2.2.2.1
    retained_disj_outCaps := hClear_car.2.2.2.2.1
    retained_disj_origCaps := hClear_car.2.2.2.2.2
  }
  have hS1_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.2.2.2.2.1 l).mono_right hProbe_sub
  have hS1_ang : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 (s24cAngZoneUnion Qv) :=
    sub24_stage1ExtraClear_mono hAng_sub hClear.2.2.2.1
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
  -- Piece 1 + Engine 4 (`S24C_04B1`): Round-1 Step-C Stage-1 clearing `SC`:
  have hOr : S24CRound1StepCOracle η_fill Qv hLift S1 sph (s24cParTorusShellUnion Qv) :=
    hP1 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sph
  obtain ⟨SC⟩ := s24c_stepC_clear_all Qv hLift hFull outCaps S1 C0 B hOr
  -- Engine 5 (`S24C_04B2`): Round-1 Step-D `FinWhitney` sweep `SD`:
  have hKpar_cl : IsClosed (s24cParTorusShellUnion Qv) :=
    s24cParTorusShellUnion_isClosed Qv hFull.cornerChart_lf
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull outCaps S1 C0 B hKpar_cl SC
  -- Piece 2: Step-E/F embedding, Fig. 15.9 push-off + pairing update, and Whitney moves:
  exact hP2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear Z_slab hZsl_cl hZsl_disj C0 B SD

/-- **V3 `b_A / b_B` Open-Core Compatibility Check (`sub24_sep_openCpar_clear_capBdy`)**:
Every `sep : Extra05Round1SeparatedCapsV2` ALREADY guarantees that all open cores of
`sep.C_parA` and `sep.C_parB` avoid every 3D cap boundary `b_A m ∪ b_B m` (hence downstream
`Sub2.5` branches built from `sep.C_parA / sep.C_parB` natively satisfy `V0CanonicalInv2V3`
clause (b) from `#100`!). -/
lemma sub24_sep_openCpar_clear_capBdy
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) (m : Qv.Q.S.κ) :
    Disjoint ((sep.C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∧
    Disjoint ((sep.C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
  have hSub : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
      v0Stage4Obs Qv := fun _ hx =>
    Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩))
  exact ⟨(sep.hCpar_open_clear_v0Stage4Obs k j h).1.mono_right hSub,
         (sep.hCpar_open_clear_v0Stage4Obs k j h).2.mono_right hSub⟩

end Sub24Assembly

#print axioms sub24_of_pieces
#print axioms sub24_sep_openCpar_clear_capBdy

end Poincare4DModern.Core
