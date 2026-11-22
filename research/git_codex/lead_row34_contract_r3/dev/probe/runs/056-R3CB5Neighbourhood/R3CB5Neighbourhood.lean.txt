import R3CInhabit
import R3CB4Reduction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open Thm51Rows34
open Thm51Rows34.R2 (RootChartsCompatible)
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

/-- The marked, embedded plumbed neighbourhood before testing its smooth
compatibility and constructing its exterior deformation. -/
structure B5MarkedNeighbourhood {Q : LevelTree} (G : GeometricTower Q 2)
    {E : Row3Geometry Q} (M : MovedCores E) where
  tree : LevelTree
  positive : LowNonterminal tree 2
  into : InternalTower Q 2 tree 2
  agrees : ∀ (j : ℕ) (hj : j ≤ 1),
    into.Agreement G.spines (SpinesR3Assembly.finiteSpines tree 2) j (by omega) (by omega)
  spine_eq : into.into '' lowerSpine (SpinesR3Assembly.finiteSpines tree 2) 2 = M.spine

namespace B5MarkedNeighbourhood
variable {Q : LevelTree} {G : GeometricTower Q 2} {E : Row3Geometry Q} {M : MovedCores E}
  (N : B5MarkedNeighbourhood G M)

/-- The announced November 18 canonical rounded atlas on the chosen marked tree. -/
abbrev tower : GeometricTower N.tree 2 := pinnedTower N.tree 2 N.positive

theorem spine_subset : M.spine ⊆ range N.into.into :=
  N.spine_eq ▸ image_subset_range _ _

def toReembedding (h : N.into.IsSmooth G.smoothStage N.tower.smoothStage) : Reembedding G 2 :=
  ⟨N.tree,N.tower,pinnedTower_pin _ _ _,N.into,h⟩

end B5MarkedNeighbourhood

/-- A deformation of the spine exterior onto the actual exterior of the
marked tower, retaining the literal inclusion as its forward map. -/
structure B5ExteriorCollar {Q : LevelTree} {G : GeometricTower Q 2}
    {E : Row3Geometry Q} {M : MovedCores E} (N : B5MarkedNeighbourhood G M) where
  retract : C(↥M.spineᶜ, N.into.Outside)
  retract_inclusion : ∀ x, retract (complInclusion N.spine_subset x) = x
  deformation : ((complInclusion N.spine_subset).comp retract).Homotopy (ContinuousMap.id _)

namespace B5ExteriorCollar
variable {Q : LevelTree} {G : GeometricTower Q 2} {E : Row3Geometry Q} {M : MovedCores E}
  {N : B5MarkedNeighbourhood G M} (C : B5ExteriorCollar N)

def equiv : N.into.Outside ≃ₕ ↥M.spineᶜ where
  toFun := complInclusion N.spine_subset
  invFun := C.retract
  left_inv := by
    have h : C.retract.comp (complInclusion N.spine_subset) = ContinuousMap.id _ :=
      ContinuousMap.ext C.retract_inclusion
    rw [h]
  right_inv := ⟨C.deformation⟩

/-- The collar gives an isomorphism at each original exterior basepoint,
using the literal inclusion even when the deformation moves points. -/
theorem inclusion_pi1 (C : B5ExteriorCollar N) (x : N.into.Outside) :
    Function.Bijective (FundamentalGroup.map (complInclusion N.spine_subset) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv C.equiv x (C.equiv x) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq (complInclusion N.spine_subset) rfl) at h
  rwa [ComplementMeridians.FiniteNormalChartSurjectivity.mapOfEq_rfl] at h

theorem connected (C : B5ExteriorCollar N) (h : PathConnectedSpace ↥M.spineᶜ) : PathConnectedSpace N.into.Outside := by
  let _ := h
  apply Function.Surjective.pathConnectedSpace (f := C.retract)
  · exact fun x => ⟨complInclusion N.spine_subset x, C.retract_inclusion x⟩
  · exact C.retract.continuous

end B5ExteriorCollar

def B5NeighbourhoodFamily :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∀ (E : Row3Geometry Q), RootChartsCompatible G.smoothStage E.charts →
      ∀ M : MovedCores E, B5MarkedNeighbourhood G M

/-- OPEN. The selected geometric neighbourhood carries its exact marks and
its full core-and-cylinder spine, with a nonterminal model tree. -/
def B5MarkedNeighbourhoodTarget : Prop := Nonempty B5NeighbourhoodFamily

/-- OPEN. Smooth relative placement on the *chosen* plumbed neighbourhood.
The source atlas is already supplied by the November 18 result. -/
def B5NeighbourhoodSmoothTarget (F : B5NeighbourhoodFamily) : Prop :=
  ∀ Q G pin E compat M, let N := F Q G pin E compat M
    N.into.IsSmooth G.smoothStage N.tower.smoothStage

/-- OPEN. Exterior collar of the same chosen marked neighbourhood. -/
def B5ExteriorCollarTarget (F : B5NeighbourhoodFamily) : Prop :=
  ∀ Q G pin E compat M, Nonempty (B5ExteriorCollar (F Q G pin E compat M))

/-- The exact B5 conclusion follows from the chosen marked placement and
collar. B4 supplies connectedness of the spine exterior on that same input. -/
theorem towerNeighbourhoodTarget_of_collar (hB4 : geometricDualNegligibleTarget)
    (F : B5NeighbourhoodFamily) (hs : B5NeighbourhoodSmoothTarget F)
    (hc : B5ExteriorCollarTarget F) : towerNeighbourhoodTarget := by
  intro Q G pin E compatible M
  let N := F Q G pin E compatible M
  let R := N.toReembedding (hs Q G pin E compatible M)
  obtain ⟨C⟩ := hc Q G pin E compatible M
  have hconn := (hB4 Q (Row4Design.lowNonterminal G) E M).1
  exact ⟨R, N.agrees, N.spine_eq, C.connected hconn, N.spine_subset, C.inclusion_pi1⟩

end Poincare4D.Row34R3
