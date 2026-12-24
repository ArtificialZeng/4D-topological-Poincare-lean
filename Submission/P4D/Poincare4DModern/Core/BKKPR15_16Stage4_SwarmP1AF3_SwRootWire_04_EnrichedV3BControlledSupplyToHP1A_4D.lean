import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01A_EnrichedSepSupply4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07B_HalfIdMultiPuncture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Root Integration — Module 04: Enriched (`SwM1DonorSepExtra`) Path Alpha `V3B` Root Endpoint
(`BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D`)

Bridges ALL compiled Path Alpha `V3B` producer/supply invariants directly into the compiled
full-width `b_B` `V3B` `Sub3.2` closer (`CdxAstraV3B_01B5` / `CdxAstraV3B_01G5` / `CdxAstraV3B_01`)
and untouched frozen `Poincare4DModern.Core.hP1A_v3`:

1. **Exact 4-Field Stage-Clearance Adapters** (eliminating any outer-radius or struct mismatch):
   - `swRootWire_stagePaths_of_sub24_07B`: `Sub24V3BStageClearAt st R_out wall` (`R_out ≤ 3/4`)
     → `CdxAstraV3BStagePaths st wall`.
   - `swRootWire_stagePaths_of_sub24Seal`: `Sub24SealV3BStageClear st wall ρ_out` (`ρ_out ≤ 3/4`)
     → `CdxAstraV3BStagePaths st wall`.
2. **Enriched 1-Leaf Root Endpoint (`SwRootWireEnrichedV3BControlledSupply`)**:
   - Identical to `CdxAstraV3B_01B5.CdxAstraV3BControlledSupply`, EXCEPT it additionally supplies
     **`SwM1DonorSepExtra sep`** unconditionally (from compiled `SwM1Donor_01A`, giving
     `hM1_inner_clear_narrow512_global`, `hMA1_clear_parTorus`, `hMA1_dp_inner`, `hMA1_self_transv`
     for free!).
   - `swRootWire_hP1A_v3_of_enriched_v3b_supply`: directly closes untouched frozen
     `Poincare4DModern.Core.hP1A_v3` via `SwM1Donor_01A` + `Sub3.1` + compiled
     `CdxAstraV3B_01G5.pass2_of_stagePaths` + compiled `CdxAstraV3B_01.cdxAstraV3B_finWhitney_of_pass2`
     + `BdyV2_02 L803` + `Sub3.4` + `Sub4..6` (**ZERO** `V0_03B` L161/164, **ZERO** `S'.hDisj_MB`).
   - `swRootWire_hP1A_v3_of_enriched_sub24_07B_supply` and
     `swRootWire_hP1A_v3_of_enriched_sub24Seal_supply`: direct 1-call root endpoints for producers
     emitting `Sub24V3BStageClearAt` or `Sub24SealV3BStageClear` at any `R_out ≤ 3/4`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section StageAdapters

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Exact adapter from `Sub24_07B.Sub24V3BStageClearAt` (at any `R_out ≤ 3/4`, e.g. `1/2` or `3/4`)
to compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths`. -/
theorem swRootWire_stagePaths_of_sub24_07B
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {R_out : ℝ} {wall : Set M}
    (hR : R_out ≤ (3 / 4 : ℝ))
    (h : Sub24V3BStageClearAt st R_out wall) :
    CdxAstraV3BStagePaths st wall where
  hTor_clear := h.hTor_clear
  hOuter_clear := fun u v hlo hhi => h.hOuter_clear u v (hR.trans hlo) hhi
  hFiber_iff := h.hFiber_iff
  hPath_clear := fun u₀ u₁ hu₀ hu₁ h0 h1 => by
    obtain ⟨α, hα0, hα1, hαok⟩ := h.hPath_clear u₀ u₁ hu₀.1 hu₁.1 hu₀.2 hu₁.2 h0 h1
    exact ⟨α, hα0, hα1, fun s => ⟨⟨(hαok s).1, (hαok s).2.1⟩, (hαok s).2.2⟩⟩

/-- Exact adapter from `Sub24Seal_03.Sub24SealV3BStageClear` (at any `ρ_out ≤ 3/4`, e.g. `1/2` or `3/4`)
to compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths`. -/
theorem swRootWire_stagePaths_of_sub24Seal
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {wall : Set M} {ρ_out : ℝ}
    (hρ : ρ_out ≤ (3 / 4 : ℝ))
    (h : Sub24SealV3BStageClear st wall ρ_out) :
    CdxAstraV3BStagePaths st wall where
  hTor_clear := h.hTor_clear
  hOuter_clear := fun u v hlo hhi => h.hOuter_clear u v (hρ.trans hlo) hhi
  hFiber_iff := h.hFiber_iff
  hPath_clear := fun u₀ u₁ hu₀ hu₁ h0 h1 => by
    obtain ⟨α, hα0, hα1, hαok⟩ := h.hPath_clear u₀ u₁ hu₀.1 hu₁.1 hu₀.2 hu₁.2 h0 h1
    exact ⟨α, hα0, hα1, fun s => ⟨⟨(hαok s).1, (hαok s).2.1⟩, (hαok s).2.2⟩⟩

end StageAdapters

section EnrichedV3BRoot

/-- **Enriched Path Alpha `V3B` Controlled Supply (`SwRootWireEnrichedV3BControlledSupply`)**:
Upgrades `CdxAstraV3B_01B5.CdxAstraV3BControlledSupply` by supplying `SwM1DonorSepExtra sep`
unconditionally (via compiled `SwM1Donor_01A`) alongside monotone angular-reserve `S1`,
`Sub24ProtStage1HalfwayNeck`, and `sep`. -/
def SwRootWireEnrichedV3BControlledSupply : Prop :=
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        SwM1DonorSepExtra sep →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2_r1

/-- **ENRICHED FULL-WIDTH `b_B` `V3B` ROOT ENDPOINT (`swRootWire_hP1A_v3_of_enriched_v3b_supply`)**:
Closes untouched frozen `Poincare4DModern.Core.hP1A_v3` directly from
`SwRootWireEnrichedV3BControlledSupply` using compiled `SwM1Donor_01A` + `Sub3.1` + compiled
`CdxAstraV3B_01G5.pass2_of_stagePaths` + compiled `CdxAstraV3B_01.cdxAstraV3B_finWhitney_of_pass2`
+ `BdyV2_02 L803` + `Sub3.4` + `Sub4..6`. -/
theorem swRootWire_hP1A_v3_of_enriched_v3b_supply
    (hSupply : SwRootWireEnrichedV3BControlledSupply) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, sep, hClear, hHalfway, hExtra⟩ :=
    swM1Donor_monotoneAngularSupply_with_extra_uncond η_fill Qv hLift hEx
  obtain ⟨S2_r1, ⟨W⟩, F⟩ :=
    hSupply η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 sep hClear hHalfway hExtra
  obtain ⟨ownProbe, hS1_own⟩ := hClear.1.2.2.2
  obtain ⟨S', hSph_capBdy⟩ :=
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
      η_fill Qv hLift hEx.toFull S1 hClear.1.1.2.1 S2_r1 W
  have hPass2 : CdxAstraV3BPass2 W :=
    CdxAstraV3B.pass2_of_stagePaths Qv hLift
      hEx.toFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint ownProbe S1 hS1_own
      hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 S2_r1 W S' hSph_capBdy F
  obtain ⟨D⟩ := cdxAstraV3B_finWhitney_of_pass2 hEx.toFull ownProbe hS1_own
    hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 W hPass2
  obtain ⟨sep2⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  obtain ⟨U⟩ := swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W.hBody_small k j).2⟩) sep2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- Direct specialization for producers supplying `Sub24_07B.Sub24V3BStageClearAt` at any `R_out ≤ 3/4`. -/
theorem swRootWire_hP1A_v3_of_enriched_sub24_07B_supply
    {R_out : ℝ} (hR : R_out ≤ (3 / 4 : ℝ))
    (hSupply : ∀ (η_fill : ControlRadius)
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
        ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
          (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
          V0Stage1ClearV3_ClosedLoc ε
            ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
              cdxUltra25B_angularReserveUnion Qv) S1 →
          Sub24ProtStage1HalfwayNeck Qv hLift S1 →
          SwM1DonorSepExtra sep →
          ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
            Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) ∧
            (∀ l j, Sub24V3BStageClearAt (S2_r1.GA l j).stage R_out (v6StepDKbB Qv)) ∧
            (∀ l j, Sub24V3BStageClearAt (S2_r1.GB l j).stage R_out (v6StepDKbB Qv))) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_enriched_v3b_supply fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull oc probe _ hε hεA S1 sep hClear hHalf hExtra => by
    obtain ⟨S2_r1, hW, hGA, hGB⟩ := hSupply η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra
    refine ⟨S2_r1, hW, ?_⟩
    rintro ⟨l, j | j⟩
    · exact swRootWire_stagePaths_of_sub24_07B hR (hGA l j)
    · exact swRootWire_stagePaths_of_sub24_07B hR (hGB l j)

/-- Direct specialization for producers supplying `Sub24Seal_03.Sub24SealV3BStageClear` at any `ρ_out ≤ 3/4`. -/
theorem swRootWire_hP1A_v3_of_enriched_sub24Seal_supply
    {ρ_out : ℝ} (hρ : ρ_out ≤ (3 / 4 : ℝ))
    (hSupply : ∀ (η_fill : ControlRadius)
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
        ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
          (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
          V0Stage1ClearV3_ClosedLoc ε
            ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
              cdxUltra25B_angularReserveUnion Qv) S1 →
          Sub24ProtStage1HalfwayNeck Qv hLift S1 →
          SwM1DonorSepExtra sep →
          ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
            Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) ∧
            (∀ l j, Sub24SealV3BStageClear (S2_r1.GA l j).stage (v6StepDKbB Qv) ρ_out) ∧
            (∀ l j, Sub24SealV3BStageClear (S2_r1.GB l j).stage (v6StepDKbB Qv) ρ_out)) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_enriched_v3b_supply fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull oc probe _ hε hεA S1 sep hClear hHalf hExtra => by
    obtain ⟨S2_r1, hW, hGA, hGB⟩ := hSupply η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra
    refine ⟨S2_r1, hW, ?_⟩
    rintro ⟨l, j | j⟩
    · exact swRootWire_stagePaths_of_sub24Seal hρ (hGA l j)
    · exact swRootWire_stagePaths_of_sub24Seal hρ (hGB l j)

end EnrichedV3BRoot

#print axioms swRootWire_stagePaths_of_sub24_07B
#print axioms swRootWire_stagePaths_of_sub24Seal
#print axioms swRootWire_hP1A_v3_of_enriched_v3b_supply
#print axioms swRootWire_hP1A_v3_of_enriched_sub24_07B_supply
#print axioms swRootWire_hP1A_v3_of_enriched_sub24Seal_supply

end Poincare4DModern.Core
