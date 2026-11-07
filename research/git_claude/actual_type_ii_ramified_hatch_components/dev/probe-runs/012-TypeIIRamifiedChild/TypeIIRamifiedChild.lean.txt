import TypeIIRamifiedComponents

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS: the unique native child parameter

`ramifiedChild_holds : originalRamifiedChildParameterTarget`.

`point_generic` gives, for each component point, the source point `z`, the meridian equation
`tubeChart (σ_b, ζ_b) = (α, C_m v)` with the VARIABLE angle `α = α_h − φ_k (v)`, and the guard pair equal to that
meridian point. The SAME `inverse_holds` of the hatch meridian then returns the unique preimage
`(−x.1, C_s (e(x.1)⁻² x.2))`, at `x = tubeChart.symm (guard pair) = (σ_b, ζ_b)` by `left_inv`. So
`hatchParam z = stdPattern sign k (−σ_b, c)` is exact, and the child parameter is unique.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedHatch

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPattern)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT wtr lq AI AIII frameInv mem_tubeChart_source wtR)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIDescendantTrace (Desc descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf hatchMap hatchAngle parentSign diskU diskUinv hatchParam
  norm_conjIf)

/-- **The unique native child parameter of each component point** (frozen
`originalRamifiedChildParameterTarget`). -/
theorem ramifiedChild_holds : originalRamifiedChildParameterTarget := by
  intro T D w L h v₀ a k sign m hB0 b ξ v z α σ ζ c
  have hB := budget_lt_one v₀ hB0
  obtain ⟨-, hz2, hζ, harc, hy⟩ := point_generic h (parentSign T D w) (sign k ^^ true) (childA k)
    (childC (n := T.kinkCount (D + 1) a)) Poincare4D.ActualDesignOpenCharts.childC_ne (childPhase sign k)
    (phaseLift sign k) (fun v hv => norm_source k hv) (fun v hv => angleH_phaseLift _ k hv)
    (fun v hv => (phaseLift_le _ k hv).trans_lt hB) b ξ (mem_closedBall_zero_iff.1 ξ.2)
  have hsrc : ((σ : Real.Angle), ζ) ∈ tubeChart.source :=
    mem_tubeChart_source (by unfold wtR; change ‖ζ‖ < 3; linarith)
  have hc : ‖c‖ ≤ 2 := by
    show ‖conjIf (sign k) ((((angleH (σ : Real.Angle) ^ 2)⁻¹ : Circle) : ℂ) * ζ)‖ ≤ 2
    rw [norm_conjIf, norm_mul, Circle.norm_coe, one_mul]
    exact hζ
  let zB : closedBall (0 : ℂ) 2 := ⟨z, mem_closedBall_zero_iff.2 hz2⟩
  -- the guard of the SAME successor criterion, and membership in the SAME piece
  have hguard := (Poincare4D.ActualTypeIIHatchMeridian.successor_holds T D w L h v₀ zB).2
  have hmem : hatchMap h z ∈ descPiece T D w L 0 (h, v₀) := by
    refine hguard.2 ((Poincare4D.ActualTypeIIHatchMeridian.guard_iff _).2 ?_)
    rw [hy]
    exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 hζ⟩, rfl⟩
  -- the SAME guarded inverse
  have hinv := (Poincare4D.ActualTypeIIHatchMeridian.inverse_holds sign k (-hatchAngle h)
    (diskU (parentSign T D w) (hatchAngle h) z)).2
  have hx : tubeChart.symm (tubeChart ((σ : Real.Angle), ζ)) = ((σ : Real.Angle), ζ) := tubeChart.left_inv hsrc
  have hyT : tubeChart ((σ : Real.Angle), ζ) ∈ tubeChart.target := tubeChart.map_source hsrc
  have hy' : ((angleH.symm ((childPhase sign k ((childC (n := T.kinkCount (D + 1) a))⁻¹ •
        (diskU (parentSign T D w) (hatchAngle h) z - childA k)))⁻¹ * angleH (-hatchAngle h)),
      conjIf (sign k ^^ true) ((childC (n := T.kinkCount (D + 1) a))⁻¹ •
        (diskU (parentSign T D w) (hatchAngle h) z - childA k))) : Real.Angle × ℂ) =
      tubeChart ((σ : Real.Angle), ζ) := hy
  rw [hy'] at hinv
  obtain ⟨-, -, p, hp1, hp2, hpe, huniq⟩ := hinv hyT (by rw [hx]; exact hζ)
  rw [hx] at hp1 hp2
  have hread : toPair (hatchParam T D w h zB) = (-hatchAngle h, diskU (parentSign T D w) (hatchAngle h) z) := rfl
  refine ⟨hz2, hc, hmem, harc, zB, p, rfl, hp1, hp2, ?_, ?_⟩
  · apply Poincare4D.ActualTypeIIFirstHeight.toPair_injective
    rw [hread, hpe]
  · intro p' hp'
    apply huniq
    rw [hp', hread]

end Poincare4D.ActualTypeIIRamifiedHatch
