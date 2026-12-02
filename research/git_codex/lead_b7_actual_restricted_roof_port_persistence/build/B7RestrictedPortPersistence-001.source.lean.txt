import B7RestrictedPushoutPersistence
import B7AnnularLongitudeLift
import B7RestrictedCommonPersistence

/-! Persistence of the literal based ambient comparison at one original finite port step. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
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
open B7WholeExterior (positiveExterior)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)
local notation "D" => radii h41 G pin
local notation "b" => stepAnchor h41 G pin F a
local notation "b₀" => B7RoofCover.stepAnchor D F a

theorem compareStep_bijective (ha : a ∉ F)
    (hleft : Function.Bijective (compareLeft h41 G pin F a))
    (hright : Function.Bijective (compareRight h41 G pin F a)) :
    Function.Bijective (compareStep h41 G pin F a) := by
  refine pushout_compare_bijective (portPushout h41 G pin F a ha)
    (old_portPushout h41 G pin F a ha) (GrpCat.ofHom (compareOverlap h41 G pin F a))
    (GrpCat.ofHom (compareLeft h41 G pin F a)) (GrpCat.ofHom (compareRight h41 G pin F a))
    (GrpCat.ofHom (compareStep h41 G pin F a)) ?_ ?_ ?_ ?_
    (compareOverlap_surjective h41 G pin F a ha) hleft hright
  · apply GrpCat.hom_ext
    exact compare_inter_left h41 G pin F a
  · apply GrpCat.hom_ext
    exact compare_inter_right h41 G pin F a
  · apply GrpCat.hom_ext
    exact compare_left_ambient h41 G pin F a
  · apply GrpCat.hom_ext
    exact compare_right_ambient h41 G pin F a

/-- The multiplicative equivalence has the previously established ambient map
as its forward homomorphism, at the same annular and original joints. -/
def portPersistenceEquiv (ha : a ∉ F)
    (hleft : Function.Bijective (compareLeft h41 G pin F a))
    (hright : Function.Bijective (compareRight h41 G pin F a)) :
    FundamentalGroup ↥(stepSpace h41 G pin F a) b ≃*
      FundamentalGroup ↥(B7RoofCover.stepSpace D F a) b₀ :=
  MulEquiv.ofBijective (compareStep h41 G pin F a)
    (compareStep_bijective h41 G pin F a ha hleft hright)

theorem portPersistenceEquiv_toMonoidHom (ha : a ∉ F)
    (hleft : Function.Bijective (compareLeft h41 G pin F a))
    (hright : Function.Bijective (compareRight h41 G pin F a)) :
    (portPersistenceEquiv h41 G pin F a ha hleft hright).toMonoidHom =
      compareStep h41 G pin F a :=
  rfl

theorem toOldStep_pi1_bijective (ha : a ∉ F)
    (hleft : Function.Bijective (compareLeft h41 G pin F a))
    (hright : Function.Bijective (compareRight h41 G pin F a)) :
    Function.Bijective (FundamentalGroup.map (toOldStep h41 G pin F a) b) := by
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (stepSlide h41 G pin F a)
  have h := e.symm.bijective.comp (compareStep_bijective h41 G pin F a ha hleft hright)
  have he : (e.symm ∘ (compareStep h41 G pin F a)) =
      (FundamentalGroup.map (toOldStep h41 G pin F a) b : _ → _) :=
    funext fun u => e.symm_apply_apply (FundamentalGroup.map (toOldStep h41 G pin F a) b u)
  rw [← he]
  exact h

/-- Use the actual surviving root-side path to place the same inclusion
at any original positive exterior basepoint. -/
theorem toOldStep_pi1_bijective_at_root (ha : a ∉ F)
    (hleft : Function.Bijective (compareLeft h41 G pin F a))
    (hright : Function.Bijective (compareRight h41 G pin F a))
    (x : positiveExterior Q) :
    Function.Bijective (FundamentalGroup.map (toOldStep h41 G pin F a)
      (positiveIntoStep h41 G pin F a x)) := by
  let f := toOldStep h41 G pin F a
  let p := commonRootStepPath h41 G pin F a x
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let e₀ := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  let g := FundamentalGroup.map f (positiveIntoStep h41 G pin F a x)
  have he : (FundamentalGroup.map f b ∘ e) = e₀ ∘ g :=
    funext (map_baseChange f p)
  have H : Function.Bijective (FundamentalGroup.map f b ∘ e) :=
    (toOldStep_pi1_bijective h41 G pin F a ha hleft hright).comp e.bijective
  rw [he] at H
  exact (e₀.bijective.of_comp_iff' g).1 H

end Poincare4D.B7RestrictedPort
