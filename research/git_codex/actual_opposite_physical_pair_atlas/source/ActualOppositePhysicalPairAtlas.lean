import OppositePairChart
import ActualOppositePhysicalFrontier
import ActualFullPhysicalFrontierAtlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOppositePhysicalPairAtlas
open ProperCobordism OriginalCountableMorseDecomposition
  ActualFinitePhysicalHalfhandleFamily ActualPhysicalStageRefinement
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  ActualOppositePhysicalFrontier ActualCornerModelFixedCoordinates

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Complete relative pair atlas of the literal opposite closed side at the
SAME original F and n. Only the first real normal is reversed. The fixed
transverse sup slots and the independent physical halfline stay unchanged. -/
theorem exists_actual_opposite_physical_pair_atlas (F : CofinalFamily R) (n : ℕ) :
    let C := oppositePhysicalTail F n
    let B : Set (CappedCylinder (U:Set P)) := range (bottom (U:Set P))
    let T : Set (CappedCylinder (U:Set P)) := range (top (U:Set P))
    (∀x∈frontier C,x∉B → x∉T →
      ∃φ : OpenPartialHomeomorph (ℝ×(Fin 4→ℝ)) (CappedCylinder (U:Set P)),
        x∈φ.target ∧ ∀y∈φ.source,(φ y∈C ↔ y.1≤0) ∧ φ y∉B ∧ φ y∉T) ∧
    (∀x∈frontier C,x∈B →
      ∃φ : OpenPartialHomeomorph ((ℝ×(Fin 3→ℝ))×Ici (0:ℝ)) (CappedCylinder (U:Set P)),
        x∈φ.target ∧ ∀y∈φ.source,(φ y∈C ↔ y.1.1≤0) ∧
          (φ y∈B ↔ (y.2:ℝ)=0) ∧ φ y∉T) ∧
    (∀x∈frontier C,x∈T →
      ∃φ : OpenPartialHomeomorph ((ℝ×(Fin 3→ℝ))×Ici (0:ℝ)) (CappedCylinder (U:Set P)),
        x∈φ.target ∧ ∀y∈φ.source,(φ y∈C ↔ y.1.1≤0) ∧
          (φ y∈T ↔ (y.2:ℝ)=0) ∧ φ y∉B) := by
  dsimp only
  let D := F.stage (n+1)
  let Q := physicalRefinement D
  have atlas := ActualFullPhysicalFrontierAtlas.exists_actual_physical_frontier_pair_atlas D Q
  dsimp only at atlas
  have frontier_transfer (x : CappedCylinder (U:Set P))
      (hx : x∈frontier (oppositePhysicalTail F n)) :
      x∈frontier (physicalTail F (n+1)) := by
    rwa [oppositePhysicalTail_frontier F n] at hx
  refine ⟨?_,?_,?_⟩
  · intro x hx hxB hxT
    obtain ⟨φ,hxφ,hφ⟩ := atlas.1 x (frontier_transfer x hx) hxB hxT
    refine ⟨oppositeChart φ,?_,?_⟩
    · simpa only [oppositeChart_target] using hxφ
    · intro y hy
      have hy' := (changeSource_source (negFirst (Fin 4→ℝ)) φ y).mp hy
      have hall := hφ _ hy'
      refine ⟨?_,hall.2.1,hall.2.2⟩
      exact oppositeChart_cut φ (physicalTail F (n+1)) (fun z hz=>(hφ z hz).1) y hy
  · intro x hx hxB
    obtain ⟨φ,hxφ,hφ⟩ := atlas.2.1 x (frontier_transfer x hx) hxB
    refine ⟨oppositeBoundaryChart φ,?_,?_⟩
    · simpa only [oppositeBoundaryChart_target] using hxφ
    · intro y hy
      have hy' := (changeSource_source
        (negBoundaryFirst (Fin 3→ℝ) (Ici (0:ℝ))) φ y).mp hy
      have hall := hφ _ hy'
      refine ⟨?_,hall.2.1,hall.2.2⟩
      exact oppositeBoundaryChart_cut φ (physicalTail F (n+1))
        (fun z hz=>(hφ z hz).1) y hy
  · intro x hx hxT
    obtain ⟨φ,hxφ,hφ⟩ := atlas.2.2 x (frontier_transfer x hx) hxT
    refine ⟨oppositeBoundaryChart φ,?_,?_⟩
    · simpa only [oppositeBoundaryChart_target] using hxφ
    · intro y hy
      have hy' := (changeSource_source
        (negBoundaryFirst (Fin 3→ℝ) (Ici (0:ℝ))) φ y).mp hy
      have hall := hφ _ hy'
      refine ⟨?_,hall.2.1,hall.2.2⟩
      exact oppositeBoundaryChart_cut φ (physicalTail F (n+1))
        (fun z hz=>(hφ z hz).1) y hy

end Poincare4D.ActualOppositePhysicalPairAtlas
