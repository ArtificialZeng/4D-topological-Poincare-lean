import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07B_HalfIdMultiPuncture4D

/-!
# Path Alpha `V3B` Direct Controlled-Supply Endgame Bridge (`SwV3BGlue_02`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_02_CloseControlledSupplyAndSub24_07B_4D`)

Compact (~4 KB) direct bridge plugging Swarm's compiled `Sub24_07B.Sub24V3BStageClearAt` (and any
4-field `R_out ≤ 3/4` `V3B` supply) directly into compiled
`CdxAstraV3B_01B5.cdxAstraV3B_hP1A_v3_of_controlled_supply` → untouched frozen
`Poincare4DModern.Core.hP1A_v3`, with verbatim std3 `#print axioms` audit!
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section StageClearToControlled

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Zero-impedance conversion: compiled `Sub24_07B.Sub24V3BStageClearAt st R_out K_bB`
for ANY `R_out ≤ 3/4` implies compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st K_bB`! -/
theorem swV3BGlue_stagePaths_of_sub24V3BStageClearAt
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {R_out : ℝ} {K_bB : Set M}
    (hRout : R_out ≤ 3 / 4)
    (h : Sub24V3BStageClearAt st R_out K_bB) :
    CdxAstraV3BStagePaths st K_bB where
  hTor_clear := h.hTor_clear
  hOuter_clear := fun u v hlo hhi => h.hOuter_clear u v (hRout.trans hlo) hhi
  hFiber_iff := h.hFiber_iff
  hPath_clear := fun u₀ u₁ hu₀ hu₁ h0 h1 => by
    obtain ⟨α, hα0, hα1, hαok⟩ := h.hPath_clear u₀ u₁ hu₀.1 hu₁.1 hu₀.2 hu₁.2 h0 h1
    exact ⟨α, hα0, hα1, fun s => ⟨⟨(hαok s).1, (hαok s).2.1⟩, (hαok s).2.2⟩⟩

/-- Reverse conversion: `CdxAstraV3BStagePaths st K_bB` implies `Sub24V3BStageClearAt st (3/4) K_bB`. -/
theorem swV3BGlue_sub24V3BStageClearAt_of_stagePaths
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {K_bB : Set M}
    (h : CdxAstraV3BStagePaths st K_bB) :
    Sub24V3BStageClearAt st (3 / 4) K_bB where
  hTor_clear := h.hTor_clear
  hOuter_clear := h.hOuter_clear
  hFiber_iff := h.hFiber_iff
  hPath_clear := fun u₀ u₁ hu0n hu1n hu0p hu1p h0 h1 => by
    obtain ⟨α, hα0, hα1, hαok⟩ := h.hPath_clear u₀ u₁ ⟨hu0n, hu0p⟩ ⟨hu1n, hu1p⟩ h0 h1
    exact ⟨α, hα0, hα1, fun s => ⟨(hαok s).1.1, (hαok s).1.2, (hαok s).2⟩⟩

end StageClearToControlled

/-- **Direct `Sub24_07B` Supply → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Any Path Alpha `Sub2.5` producer delivering bare `W : V0Round1WitnessV2` + `Sub24V3BStageClearAt`
at ANY `R_out ≤ 3/4` on every `GA l j` and `GB l j` immediately closes untouched frozen
`Poincare4DModern.Core.hP1A_v3` via compiled `CdxAstraV3B_01B5.cdxAstraV3B_hP1A_v3_of_controlled_supply`! -/
theorem swV3BGlue_hP1A_v3_of_sub24StageClearAt_supply
    {R_out : ℝ} (hRout : R_out ≤ 3 / 4)
    (hSupply : CdxAstraV3BSupplyFor fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2 =>
      Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2) ∧
      (∀ l j, Sub24V3BStageClearAt (S2.GA l j).stage R_out (v6StepDKbB Qv)) ∧
      (∀ l j, Sub24V3BStageClearAt (S2.GB l j).stage R_out (v6StepDKbB Qv))) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine cdxAstraV3B_hP1A_v3_of_controlled_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalf hSep
  obtain ⟨S2, hW, hGA, hGB⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalf hSep
  refine ⟨S2, hW, ?_⟩
  rintro ⟨l, j | j⟩
  · exact swV3BGlue_stagePaths_of_sub24V3BStageClearAt hRout (hGA l j)
  · exact swV3BGlue_stagePaths_of_sub24V3BStageClearAt hRout (hGB l j)

/-- **Direct 4-Field Tuple Supply → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Accepts any `SwAlphaBodyV3BStageClear` / `Sub24SealV3BStageClear` / `SwRootWireV3BBranchOk`
style 4-field bundle (at ANY `R_out ≤ 3/4`) without importing sibling modules! -/
theorem swV3BGlue_hP1A_v3_of_fourField_supply
    {R_out : ℝ} (hRout : R_out ≤ 3 / 4)
    (hSupply : CdxAstraV3BSupplyFor fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2 =>
      Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2) ∧
      (∀ l j, CdxAstraV3BStagePaths (S2.GA l j).stage (v6StepDKbB Qv)) ∧
      (∀ l j, CdxAstraV3BStagePaths (S2.GB l j).stage (v6StepDKbB Qv))) :
    Poincare4DModern.Core.hP1A_v3 := by
  have _ := hRout
  refine cdxAstraV3B_hP1A_v3_of_controlled_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalf hSep
  obtain ⟨S2, hW, hGA, hGB⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalf hSep
  refine ⟨S2, hW, ?_⟩
  rintro ⟨l, j | j⟩
  · exact hGA l j
  · exact hGB l j

#print axioms cdxAstraV3B_hP1A_v3_of_controlled_supply
#print axioms cdxAstraV3B_hP1A_v3_of_v3b_supply
#print axioms swV3BGlue_stagePaths_of_sub24V3BStageClearAt
#print axioms swV3BGlue_sub24V3BStageClearAt_of_stagePaths
#print axioms swV3BGlue_hP1A_v3_of_sub24StageClearAt_supply
#print axioms swV3BGlue_hP1A_v3_of_fourField_supply

end Poincare4DModern.Core
