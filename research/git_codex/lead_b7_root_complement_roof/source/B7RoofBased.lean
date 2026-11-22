import B7RoofTarget
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.B7Roof

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (GeometricTower)
open ActualLowSpinePi1Proof (map_fromPath homotopic_of_deformation)
open Thm51Rows34.R2 (ComponentAccess basedUpperImage)

namespace Deformation
variable {Q : LevelTree} {G : GeometricTower Q 3} (R : Deformation G)

def homotopy : (ContinuousMap.id (X G)).Homotopy (R.inclusion.comp R.retract) where
  toContinuousMap := R.motion
  map_zero_left := R.zero
  map_one_left := fun _ => rfl

def homotopyEquiv : X G ≃ₕ ↥(roof Q) where
  toFun := R.retract
  invFun := R.inclusion
  left_inv := ⟨R.homotopy.symm⟩
  right_inv := by
    rw [show R.retract.comp R.inclusion = ContinuousMap.id ↥(roof Q) from
      ContinuousMap.ext R.retract_inclusion]

/-- The group isomorphism is induced by the time-one retraction itself. -/
def roofRead (b : X G) :
    FundamentalGroup (X G) b ≃* FundamentalGroup ↥(roof Q) (R.retract b) :=
  MulEquiv.ofBijective (FundamentalGroup.map R.retract b) (by
    let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv R.homotopyEquiv
    constructor
    · intro x y h
      apply CategoryTheory.End.ext
      exact E.fullyFaithfulFunctor.map_injective (congrArg (fun z : FundamentalGroup ↥(roof Q) (R.retract b) => z.asHom) h)
    · intro y
      obtain ⟨x, hx⟩ := E.fullyFaithfulFunctor.map_surjective
        (X := FundamentalGroupoid.mk b) (Y := FundamentalGroupoid.mk b) y.asHom
      exact ⟨CategoryTheory.End.of x, CategoryTheory.End.ext hx⟩)

theorem roofRead_fromPath {b : X G} (p : Path b b) :
    R.roofRead b (FundamentalGroup.fromPath ⟦p⟧) =
      FundamentalGroup.fromPath ⟦p.map R.retract.continuous⟧ := rfl

theorem loop_tracks {b : X G} (p : Path b b) :
    p.Homotopic ((R.track b).trans
      (((p.map R.retract.continuous).map R.inclusion.continuous).trans (R.track b).symm)) := by
  rw [Path.map_map]
  exact homotopic_of_deformation R.motion R.zero p (R.track b) (fun _ => rfl)

def accessOnRoof {A : Type} [TopologicalSpace A] {f : C(A, X G)} {b : X G}
    (W : ComponentAccess f b) : ComponentAccess (R.retract.comp f) (R.retract b) where
  Components := W.Components
  component := W.component
  anchor := W.anchor
  anchor_component := W.anchor_component
  access := W.access
  whisker a := (W.whisker a).map R.retract.continuous
  path_component := W.path_component

theorem roofRead_loopClass {A : Type} [TopologicalSpace A] {f : C(A, X G)} {b : X G}
    (W : ComponentAccess f b) (a : W.Components) (p : Path (W.anchor a) (W.anchor a)) :
    R.roofRead b (W.loopClass a p) = (R.accessOnRoof W).loopClass a p := by
  let w := W.whisker a
  have he :
      (((w.trans (p.map f.continuous)).trans w.symm).map R.retract.continuous) =
        (((w.map R.retract.continuous).trans (p.map (R.retract.comp f).continuous)).trans
          (w.map R.retract.continuous).symm) := by
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.map_map]
  exact congrArg (fun q : Path (R.retract b) (R.retract b) =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) he

end Deformation
end Poincare4D.B7Roof
