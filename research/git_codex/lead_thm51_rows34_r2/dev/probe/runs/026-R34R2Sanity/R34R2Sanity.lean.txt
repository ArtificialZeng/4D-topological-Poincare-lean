import R34Row4R2
import ReviewChecks

/-! Composition and supplier checks only. No new deep revision-2 target is proved. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34.R2.Sanity
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3

/-- The actual imported official wrapper agrees with the frozen provisional witness. -/
theorem official_eq_carried (T : LevelTree) (m : ℕ) :
    SpinesR3Assembly.finiteSpines T m = carriedSpines T m := rfl

/-- The review's block-pin adapter, now with the exact revised consumer input. -/
theorem row3Output_for_pinned_prefix (hr : R2.row3OutputTarget) {T : LevelTree} {m : ℕ}
    (hm : 2 ≤ m) (G : GeometricTower T m) (pin : BlockPin G) :
    Nonempty (Row3Output (restrictSpines hm G.spines)) := by
  have hp : restrictSpines hm G.spines = SpinesR3Assembly.finiteSpines T 2 := by
    rw [official_eq_carried]
    exact Review.spines_eq_carried_of_blocks _ (fun d v => pin ⟨d.val,by omega⟩ v)
  rw [hp]
  exact hr T (fun d hd v => G.nonterminal ⟨d,by omega⟩ v)

/-- Same restriction for the independently frozen revision-1 auxiliary target. -/
example (hr : Thm51Rows34.row3OutputTarget) {T : LevelTree} {m : ℕ}
    (hm : 2 ≤ m) (G : GeometricTower T m) (pin : BlockPin G) :
    Nonempty (Row3Output (restrictSpines hm G.spines)) :=
  Review.row3Output_for_pinned_prefix hr hm G pin

/-- The accepted avoidance theorem still supplies the actual complement-valued torus. -/
def acceptedTorus (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) :
    C(S1 × S1,Complement T) :=
  ⟨fun p => ⟨distinguishedTorus T 2 1 one_le_two v k p,by
      change distinguishedTorus T 2 1 one_le_two v k p ∉ lowerSpine (carriedSpines T 2) 1
      exact torusOffTarget_holds T v k p⟩,
    (distinguishedTorus T 2 1 one_le_two v k).continuous.subtype_mk _⟩

/-- The accepted second-meridian supplier keeps its stronger infinite-tree hypothesis. -/
theorem acceptedSecondMeridian (T : LevelTree) (h : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) : Nonempty (CircleFilling (SpinesR3Assembly.finiteSpines T 2) 1
      (linkingCircle T 2 1 one_le_two v)) :=
  secondMeridianFilling T h v

example : CircleFilling (SpinesR3Assembly.finiteSpines linearTree 2) 1
    (linkingCircle linearTree 2 1 one_le_two (0 : Fin 1)) := linearFilling

example : TransverseSingle firstPlaneImmersion secondPlaneImmersion := coordinatePlaneSingle
example : FiniteIntersections firstPlaneImmersion secondPlaneImmersion := coordinatePlaneIntersections
example : intersectionSign firstPlaneImmersion secondPlaneImmersion 0 0 = 1 := coordinatePlaneSign

/-- Straight source access paths for the nonconstant coordinate-plane example. -/
def firstPlaneAccess : BasedSurface firstPlane (0,0) where
  point := 0
  whisker := Path.refl _
  access a := Path.segment 0 a

def secondPlaneAccess : BasedSurface secondPlane (0,0) where
  point := 0
  whisker := Path.refl _
  access a := Path.segment 0 a

/-- A concrete group-ring pairing with one positive transverse sheet intersection. -/
def coordinatePlanePairingExample : MonoidAlgebra ℤ (FundamentalGroup FourSpace ((0 : ℂ),0)) :=
  groupRingPairing coordinatePlaneIntersections firstPlaneAccess secondPlaneAccess

/-- The old shadow record retains its exact independent type. -/
example {Q T : LevelTree} (I : InternalTower Q 3 T 3) :
    EmbeddedShadowCollar I 3 le_rfl = CleanCollar I 3 le_rfl := rfl

end Poincare4D.Thm51Rows34.R2.Sanity
