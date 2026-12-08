import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_01_PuncturedSurfaceSlide4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D

/-!
# Path Alpha `SwAlphaBody_01` ↔ `CdxAstraV3B_01B5` / `SwRootWire_04` Bridge (`SwV3BGlue_03`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_03_SwAlphaBodyToControlledSupply4D`)

Zero-impedance 1-call bridge between compiled `SwAlphaBody_01.SwAlphaBodyV3BStageClear`
and compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths` / `CdxAstraV3B_01B5.cdxAstraV3B_hP1A_v3_of_controlled_supply`
/ `SwRootWire_04.swRootWire_hP1A_v3_of_enriched_v3b_supply` → untouched frozen
`Poincare4DModern.Core.hP1A_v3`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with ZERO `sorry`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SwAlphaBodyBridge

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Definitional conversion: compiled `SwAlphaBody_01.SwAlphaBodyV3BStageClear st wall`
implies compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st wall`! -/
theorem swV3BGlue_stagePaths_of_swAlphaBody
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {wall : Set M}
    (h : SwAlphaBodyV3BStageClear st wall) :
    CdxAstraV3BStagePaths st wall where
  hTor_clear := h.hTor_clear
  hOuter_clear := h.hOuter_clear
  hFiber_iff := h.hFiber_iff
  hPath_clear := h.hPath_clear

/-- Reverse definitional conversion: `CdxAstraV3BStagePaths st wall` implies
`SwAlphaBodyV3BStageClear st wall`! -/
theorem swV3BGlue_swAlphaBody_of_stagePaths
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {wall : Set M}
    (h : CdxAstraV3BStagePaths st wall) :
    SwAlphaBodyV3BStageClear st wall where
  hTor_clear := h.hTor_clear
  hOuter_clear := h.hOuter_clear
  hFiber_iff := h.hFiber_iff
  hPath_clear := h.hPath_clear

end SwAlphaBodyBridge

/-- Direct `SwAlphaBodyV3BStageClear` supply → compiled
`CdxAstraV3B_01B5.cdxAstraV3B_hP1A_v3_of_controlled_supply` → untouched frozen
`Poincare4DModern.Core.hP1A_v3`! -/
theorem swV3BGlue_hP1A_v3_of_swAlphaBody_supply
    (hSupply : CdxAstraV3BSupplyFor fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2 =>
      Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2) ∧
      (∀ l j, SwAlphaBodyV3BStageClear (S2.GA l j).stage (v6StepDKbB Qv)) ∧
      (∀ l j, SwAlphaBodyV3BStageClear (S2.GB l j).stage (v6StepDKbB Qv))) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine cdxAstraV3B_hP1A_v3_of_controlled_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalf hSep
  obtain ⟨S2, hW, hGA, hGB⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalf hSep
  refine ⟨S2, hW, ?_⟩
  rintro ⟨l, j | j⟩
  · exact swV3BGlue_stagePaths_of_swAlphaBody (hGA l j)
  · exact swV3BGlue_stagePaths_of_swAlphaBody (hGB l j)

/-- Enriched `SwAlphaBodyV3BStageClear` supply (with free `SwM1DonorSepExtra sep`) → compiled
`SwRootWire_04.swRootWire_hP1A_v3_of_enriched_v3b_supply` → untouched frozen
`Poincare4DModern.Core.hP1A_v3`! -/
theorem swV3BGlue_hP1A_v3_of_enriched_swAlphaBody_supply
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
            (∀ l j, SwAlphaBodyV3BStageClear (S2_r1.GA l j).stage (v6StepDKbB Qv)) ∧
            (∀ l j, SwAlphaBodyV3BStageClear (S2_r1.GB l j).stage (v6StepDKbB Qv))) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swRootWire_hP1A_v3_of_enriched_v3b_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra
  obtain ⟨S2, hW, hGA, hGB⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra
  refine ⟨S2, hW, ?_⟩
  rintro ⟨l, j | j⟩
  · exact swV3BGlue_stagePaths_of_swAlphaBody (hGA l j)
  · exact swV3BGlue_stagePaths_of_swAlphaBody (hGB l j)

#print axioms swV3BGlue_stagePaths_of_swAlphaBody
#print axioms swV3BGlue_swAlphaBody_of_stagePaths
#print axioms swV3BGlue_hP1A_v3_of_swAlphaBody_supply
#print axioms swV3BGlue_hP1A_v3_of_enriched_swAlphaBody_supply

end Poincare4DModern.Core
