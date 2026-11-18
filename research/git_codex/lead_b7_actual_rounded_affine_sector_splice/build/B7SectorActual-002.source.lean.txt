import B7SectorMarks
import B7SectorRank

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7SectorSplice

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower rootMark)
open GlobalSelfPlumbing (Ambient)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead B7Theorem42Actual
open B7RimGerm (graftPortSeam originalPortSeam rimPoint)
open B7FullRim (placementHostCollar placementSourceCollar placedRadius)

variable (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
  (p : PortIndex Q 0)
  {B' : StageBase (B7GraftSource.theorem42Tree h41 G pin) 3}
  (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 p))

/-- The cutoff band can fit strictly inside the actual source and old host crossing. -/
theorem exists_original_fit :
    ∃ (P : Scale) (η : ℝ), P.lam = half Q p ∧
      Fits P C' (placementHostCollar Q p) (placedRadius p) η := by
  let C := placementHostCollar Q p
  let r := placedRadius p
  let η := min (C'.ε / 2) (min (C.ε / 2) (r/2))
  have hr : 0 < r := B7FullRim.placedRadius_pos p
  have hη : 0 < η := lt_min (by linarith [C'.ε_pos]) (lt_min (by linarith [C.ε_pos]) (by linarith))
  let a := η/4
  let b := η/2
  let lam := half Q p
  let c := lam * a ^ (1/3 : ℝ) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hl : 0 < lam := half_pos Q p
  have hc' := mul_pos hl (Real.rpow_pos_of_pos ha (1/3 : ℝ))
  have hc : 0 < c := by dsimp [c]; linarith
  have hscale : c ≤ lam * a ^ (1/3 : ℝ) := by dsimp [c]; linarith
  let P : Scale := ⟨a,b,c,lam,ha,hab,hc,hl,hscale⟩
  refine ⟨P,η,rfl,⟨by dsimp [P,b]; linarith,?_,?_,?_,?_⟩⟩
  · have hηs : η ≤ C'.ε/2 := min_le_left _ _
    linarith [C'.ε_pos]
  · have hηc : η ≤ C.ε/2 := (min_le_right _ _).trans (min_le_left _ _)
    change lam * η < C.ε
    dsimp [lam,half]
    linarith [C.ε_pos]
  · have hηr : η ≤ r/2 := (min_le_right _ _).trans (min_le_right _ _)
    change lam * η < r
    dsimp [lam,half]
    linarith
  · have hηr : η ≤ r/2 := (min_le_right _ _).trans (min_le_right _ _)
    change r + lam * η < (originalPortSeam Q 2 p).delta
    have hr2 : (originalPortSeam Q 2 p).delta = 2 * r := by dsimp [r,placedRadius]; ring
    rw [hr2]
    dsimp [lam,half]
    linarith

variable {P : Scale} {η : ℝ}
  (F : Fits P C' (placementHostCollar Q p) (placedRadius p) η)

/-- The full phase-angle splice on the exact source tree and at the exact original port. -/
def placedSplice : C(domain C' η, Stage Q 3) :=
  spliceMap C' (placementHostCollar Q p) F

theorem placedSplice_eq_placement_on_rim (τ θ : ℝ) :
    let q := rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 p).delta τ θ
    placedSplice h41 G pin p C' F ⟨C'.Γ q, ⟨q,
      rim_in_tube C' (P.a_pos.trans (P.a_lt_b.trans F.b_lt)) τ θ,rfl⟩⟩ =
      (actualPlacement h41 G pin).I.into (C'.Γ q) := by
  dsimp only
  change formula C' (placementHostCollar Q p) P (placedRadius p) η _ = _
  rw [formula_rim C' (placementHostCollar Q p) F]
  have h := B7FullRim.placedFullMap_eq_placement_on_rim h41 G pin p C' τ θ
  dsimp only at h
  rw [B7FullRim.placedFullMap, B7FullRim.fullMap_center C' (placementHostCollar Q p)
    τ θ (placedRadius p) 1 (B7FullRim.placedRadius_pos p) (B7FullRim.placedRadius_lt p) one_ne_zero] at h
  exact h

include F in
theorem placed_relative_contains_rim (τ θ : ℝ) :
    C'.Γ (rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 p).delta τ θ) ∈
      relativeDomain C' (placementHostCollar Q p) P (placedRadius p) η :=
  relativeDomain_contains_rim C' (placementHostCollar Q p) F rfl rfl τ θ

/-- An actual certified source collar can be chosen along with all the scales. -/
theorem exists_certified_placed_splice :
    ∃ (P : Scale) (η : ℝ), P.lam = half Q p ∧ ∃ F :
      Fits P (placementSourceCollar h41 G pin p) (placementHostCollar Q p) (placedRadius p) η,
      Function.Injective (placedSplice h41 G pin p (placementSourceCollar h41 G pin p) F) := by
  obtain ⟨P,η,h,F⟩ := exists_original_fit h41 G pin p (placementSourceCollar h41 G pin p)
  exact ⟨P,η,h,F,spliceMap_injective _ _ F⟩

end Poincare4D.B7SectorSplice
