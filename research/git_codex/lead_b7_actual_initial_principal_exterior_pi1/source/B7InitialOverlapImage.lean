import B7RestrictedPortPersistence

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof (radii)
open B7RestrictedPort
open DifferentialGeometry.Topology (loopCircle)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (a : PortIndex Q 0)
local notation "F" => (∅ : Set (PortIndex Q 0))
local notation "D" => radii h41 G pin
local notation "b" => stepAnchor h41 G pin F a
local notation "b₀" => B7RoofCover.stepAnchor D F a
local notation "L" => stepLeft h41 G pin F a
local notation "R" => stepRight h41 G pin F a
local notation "L₀" => B7RoofCover.stepLeft D F a
local notation "R₀" => B7RoofCover.stepRight D F a
local notation "newLeg" => (fundamentalGroupInterToLeft L R b (stepAnchor_mem h41 G pin F a)).hom
local notation "oldLeg" => (fundamentalGroupInterToLeft L₀ R₀ b₀ (B7RoofCover.stepAnchor_mem D F a)).hom

/-- The entire based phase circle, with the actual annular representative
and the original endpoint slide, compares to the original left relator. -/
theorem firstLeft_longitude (v : FundamentalGroup loopCircle 0) :
    compareLeft h41 G pin F a
      (newLeg (FundamentalGroup.mapOfEq (overlapLongitudeSection h41 G pin F a)
        (overlapLongitudeSection_zero h41 G pin F a) v)) =
      oldLeg (FundamentalGroup.mapOfEq (B7RoofCover.stepLongitudeSection D F a)
        (B7RoofCover.stepLongitudeSection_zero D F a) v) := by
  let z := FundamentalGroup.mapOfEq (overlapLongitudeSection h41 G pin F a)
    (overlapLongitudeSection_zero h41 G pin F a) v
  have h := DFunLike.congr_fun (compare_inter_left h41 G pin F a) z
  change compareLeft h41 G pin F a (newLeg z) =
    oldLeg (compareOverlap h41 G pin F a z) at h
  exact h.trans (congrArg oldLeg (compareOverlap_longitude h41 G pin F a v))

/-- Exact image of the initial overlap in the old left factor. -/
theorem firstLeft_overlap_image :
    (newLeg).range.map (compareLeft h41 G pin F a) = (oldLeg).range := by
  rw [MonoidHom.map_range,compare_inter_left]
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨compareOverlap h41 G pin F a z,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := compareOverlap_surjective h41 G pin F a (by simp) z
    exact ⟨w,rfl⟩

theorem firstLeft_old_relators_in_range :
    (oldLeg).range ≤ (compareLeft h41 G pin F a).range := by
  rw [← firstLeft_overlap_image h41 G pin a]
  rintro _ ⟨z,_,rfl⟩
  exact ⟨z,rfl⟩

end Poincare4D.B7InitialPrincipal
