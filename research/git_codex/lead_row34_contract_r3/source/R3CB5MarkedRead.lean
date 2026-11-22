import R3CB5LowerGerm
import R3CB5SimultaneousPatches

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.Row34R3.B5
open Thm51Rows34 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private theorem spines_eq_of_blocks {T : LevelTree} {m : ℕ} {D D' : Spines T m}
    (hblock : D.block = D'.block) : D = D' := by
  have hedge : D.edge = D'.edge := by
    funext d a
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (D.edge_eq d a z).trans (D'.edge_eq d a z).symm
  cases D
  cases D'
  simp_all

/-- Once the plumbing is placed with the lower agreements and exact reads
at the old ports, its full core-and-cylinder spine is the moved spine.
The signed crossing tree supplies the source and its canonical atlas. -/
def markedNeighbourhood_of_crossingTree {Q : LevelTree} (G : GeometricTower Q 2)
    {E : Row3Geometry Q} (M : MovedCores E) (hpos : ∀ a, 0 < (M.crossings a).count)
    (I : InternalTower Q 2 (movedCrossingTree M) 2)
    (hLower : ∀ (j : ℕ) (hj : j ≤ 1),
      I.Agreement G.spines (SpinesR3Assembly.finiteSpines (movedCrossingTree M) 2)
        j (by omega) (by omega))
    (hPorts : ∀ a : PortIndex Q 1,
      I.into '' extendedCoreSet (movedCrossingTree M) a = Subtype.val '' range (M.core a))
    (hpin : BlockPin G) : B5MarkedNeighbourhood G M where
  tree := movedCrossingTree M
  positive := (movedCrossingTree_low_iff M (Row4Design.lowNonterminal G)).mpr hpos
  into := I
  agrees := hLower
  spine_eq := by
    have hlow : I.into '' lowerSpine (SpinesR3Assembly.finiteSpines (movedCrossingTree M) 2) 1 =
        lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
      have h := hLower 1 le_rfl
      change I.into '' lowerSpine (SpinesR3Assembly.finiteSpines (movedCrossingTree M) 2) 1 =
        lowerSpine G.spines 1 at h
      have hp : G.spines = SpinesR3Assembly.finiteSpines Q 2 := by
        apply spines_eq_of_blocks
        funext d v
        exact hpin d v
      simpa only [hp] using h
    rw [fullSpine_read_extendedCores,Set.image_union,hlow,Set.image_iUnion]
    exact congrArg (fun Z : Set (Stage Q 2) =>
      lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 ∪ Z) (iUnion_congr hPorts)

end Poincare4D.Row34R3.B5
