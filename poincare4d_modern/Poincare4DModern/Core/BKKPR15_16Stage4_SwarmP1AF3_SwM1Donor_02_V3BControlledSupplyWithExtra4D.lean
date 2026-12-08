/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01A_EnrichedSepSupply4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D

/-!
# Frontier #3 Path Alpha — `SwM1Donor_02`: `SwM1DonorSepExtra`-Enriched `CdxAstraV3BControlledSupply → hP1A_v3`
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_02_V3BControlledSupplyWithExtra4D`)

Upgrades compiled `CdxAstraV3B_01B5.cdxAstraV3B_hP1A_v3_of_controlled_supply` by feeding
`SwM1Donor_01A.swM1Donor_monotoneAngularSupply_with_extra_uncond` (`k = 0`) so upstream
Cluster A producers receive `hExtra : SwM1DonorSepExtra sep` (`1/512` narrow-shell clearance,
full-core `M_A1` parallel-torus clearance, `M_A1` inner self-double-point isolation &
manifold transversality) for FREE alongside `S1`, `hClear`, `hHalfway`, and `sep`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Enriched `CdxAstraV3BControlledSupply` With `SwM1DonorSepExtra` Supplied Unconditionally (`k = 0`)**:
Exact full-width `b_B` `V3B` obligation (`V0Round1WitnessV2` + 4-field `CdxAstraV3BStagePaths` at
`3/4 ≤ ‖u‖ < 1` on every branch) WITH `hExtra : SwM1DonorSepExtra sep` handed directly to the producer! -/
def SwM1DonorV3BControlledSupplyWithExtra : Prop :=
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

/-- **FULL-WIDTH `b_B` `V3B` ROOT ENDPOINT WITH `SwM1DonorSepExtra` (`k = 0`, ZERO Frozen Edits)**:
Plugs directly into untouched frozen `Poincare4DModern.Core.hP1A_v3` → `poincare_4d_topological`
via `SwM1Donor_01A` + `CdxAstraV3B_01G5` + `CdxAstraV3B_01` + `BdyV2_02` + `V0_01B` + `Sub4..6`! -/
theorem swM1Donor_hP1A_v3_of_v3b_controlled_supply_with_extra
    (supply : SwM1DonorV3BControlledSupplyWithExtra) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, sep, hClear, hHalfway, hExtra⟩ :=
    swM1Donor_monotoneAngularSupply_with_extra_uncond η_fill Qv hLift hEx
  obtain ⟨S2_r1, ⟨W⟩, F⟩ :=
    supply η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 sep hClear hHalfway hExtra
  obtain ⟨ownProbe, hS1_own⟩ := hClear.1.2.2.2
  obtain ⟨S', hSph_capBdy⟩ :=
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
      η_fill Qv hLift hEx.toFull S1 hClear.1.1.2.1 S2_r1 W
  have hThisPass := CdxAstraV3B.pass2_of_stagePaths Qv hLift
    hEx.toFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint ownProbe S1 hS1_own
    hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 S2_r1 W S' hSph_capBdy F
  obtain ⟨D⟩ := cdxAstraV3B_finWhitney_of_pass2 hEx.toFull ownProbe hS1_own
    hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 W hThisPass
  obtain ⟨r2sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  obtain ⟨U⟩ := swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W.hBody_small k j).2⟩) r2sep
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

#print axioms swM1Donor_hP1A_v3_of_v3b_controlled_supply_with_extra

end Poincare4DModern.Core
