import B7RestrictedPortOld
import B7PortPathTransport

/-! The comparison of the four literal van Kampen legs at the old port anchor. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof (radii)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)
local notation "D" => radii h41 G pin
local notation "L" => stepLeft h41 G pin F a
local notation "R" => stepRight h41 G pin F a
local notation "L₀" => B7RoofCover.stepLeft D F a
local notation "R₀" => B7RoofCover.stepRight D F a
local notation "b" => stepAnchor h41 G pin F a
local notation "b₀" => B7RoofCover.stepAnchor D F a
local notation "hb" => stepAnchor_mem h41 G pin F a
local notation "hb₀" => B7RoofCover.stepAnchor_mem D F a
local notation "l" => leftBasepoint L b (hb).1
local notation "r" => rightBasepoint R b (hb).2
local notation "l₀" => leftBasepoint L₀ b₀ (hb₀).1
local notation "r₀" => rightBasepoint R₀ b₀ (hb₀).2
local notation "c" => overlapAnchor h41 G pin F a
local notation "c₀" => oldOverlapAnchor h41 G pin F a

def leftSlide : Path (toOldLeft h41 G pin F a l) l₀ :=
  (overlapSlide h41 G pin F a).map (interToLeft L₀ R₀).continuous

def rightSlide : Path (toOldRight h41 G pin F a r) r₀ :=
  (overlapSlide h41 G pin F a).map (interToRight L₀ R₀).continuous

def stepSlide : Path (toOldStep h41 G pin F a b) b₀ :=
  (leftSlide h41 G pin F a).map (subsetToAmbient L₀).continuous

theorem rightSlide_to_step :
    (rightSlide h41 G pin F a).map (subsetToAmbient R₀).continuous = stepSlide h41 G pin F a := by
  apply Path.ext
  funext u
  rfl

def compareOverlap : FundamentalGroup ↥(L ∩ R) c →* FundamentalGroup ↥(L₀ ∩ R₀) c₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (overlapSlide h41 G pin F a)).toMonoidHom.comp
    (FundamentalGroup.map (toOldOverlap h41 G pin F a) c)

def compareLeft : FundamentalGroup ↥L l →* FundamentalGroup ↥L₀ l₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (leftSlide h41 G pin F a)).toMonoidHom.comp
    (FundamentalGroup.map (toOldLeft h41 G pin F a) l)

def compareRight : FundamentalGroup ↥R r →* FundamentalGroup ↥R₀ r₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (rightSlide h41 G pin F a)).toMonoidHom.comp
    (FundamentalGroup.map (toOldRight h41 G pin F a) r)

def compareStep : FundamentalGroup ↥(stepSpace h41 G pin F a) b →*
    FundamentalGroup ↥(B7RoofCover.stepSpace D F a) b₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (stepSlide h41 G pin F a)).toMonoidHom.comp
    (FundamentalGroup.map (toOldStep h41 G pin F a) b)

/-- The upper left square uses the actual library inclusion leg on both roofs. -/
theorem compare_inter_left :
    (compareLeft h41 G pin F a).comp (fundamentalGroupInterToLeft L R b hb).hom =
      (fundamentalGroupInterToLeft L₀ R₀ b₀ hb₀).hom.comp (compareOverlap h41 G pin F a) := by
  apply MonoidHom.ext
  intro u
  change compareLeft h41 G pin F a (FundamentalGroup.mapOfEq (interToLeft L R) _ u) =
    FundamentalGroup.mapOfEq (interToLeft L₀ R₀) _ (compareOverlap h41 G pin F a u)
  rw [mapOfEq_same, mapOfEq_same]
  exact leg_baseChange (interToLeft L R) (toOldOverlap h41 G pin F a) (toOldLeft h41 G pin F a)
    (interToLeft L₀ R₀) c c₀ (overlapSlide h41 G pin F a) rfl u

theorem compare_inter_right :
    (compareRight h41 G pin F a).comp (fundamentalGroupInterToRight L R b hb).hom =
      (fundamentalGroupInterToRight L₀ R₀ b₀ hb₀).hom.comp (compareOverlap h41 G pin F a) := by
  apply MonoidHom.ext
  intro u
  change compareRight h41 G pin F a (FundamentalGroup.mapOfEq (interToRight L R) _ u) =
    FundamentalGroup.mapOfEq (interToRight L₀ R₀) _ (compareOverlap h41 G pin F a u)
  rw [mapOfEq_same, mapOfEq_same]
  exact leg_baseChange (interToRight L R) (toOldOverlap h41 G pin F a) (toOldRight h41 G pin F a)
    (interToRight L₀ R₀) c c₀ (overlapSlide h41 G pin F a) rfl u

theorem compare_left_ambient :
    (compareStep h41 G pin F a).comp (fundamentalGroupLeftToAmbient L b (hb).1).hom =
      (fundamentalGroupLeftToAmbient L₀ b₀ (hb₀).1).hom.comp (compareLeft h41 G pin F a) := by
  apply MonoidHom.ext
  intro u
  change compareStep h41 G pin F a (FundamentalGroup.mapOfEq (subsetToAmbient L) _ u) =
    FundamentalGroup.mapOfEq (subsetToAmbient L₀) _ (compareLeft h41 G pin F a u)
  rw [mapOfEq_same, mapOfEq_same]
  exact leg_baseChange (subsetToAmbient L) (toOldLeft h41 G pin F a) (toOldStep h41 G pin F a)
    (subsetToAmbient L₀) l l₀ (leftSlide h41 G pin F a) rfl u

theorem compare_right_ambient :
    (compareStep h41 G pin F a).comp (fundamentalGroupRightToAmbient R b (hb).2).hom =
      (fundamentalGroupRightToAmbient R₀ b₀ (hb₀).2).hom.comp (compareRight h41 G pin F a) := by
  apply MonoidHom.ext
  intro u
  change compareStep h41 G pin F a (FundamentalGroup.mapOfEq (subsetToAmbient R) _ u) =
    FundamentalGroup.mapOfEq (subsetToAmbient R₀) _ (compareRight h41 G pin F a u)
  rw [mapOfEq_same, mapOfEq_same]
  have he := leg_baseChange (subsetToAmbient R) (toOldRight h41 G pin F a) (toOldStep h41 G pin F a)
    (subsetToAmbient R₀) r r₀ (rightSlide h41 G pin F a) rfl u
  change FundamentalGroup.fundamentalGroupMulEquivOfPath
      ((rightSlide h41 G pin F a).map (subsetToAmbient R₀).continuous)
      (FundamentalGroup.map (toOldStep h41 G pin F a) b
        (FundamentalGroup.map (subsetToAmbient R) r u)) = _ at he
  rw [rightSlide_to_step] at he
  exact he

end Poincare4D.B7RestrictedPort
