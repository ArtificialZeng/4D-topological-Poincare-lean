import MarkedClosedCollarPatch
import ActualOppositePhysicalPairAtlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOppositeClosedCollarData
open ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  ActualOppositePhysicalFrontier ActualProtectedCollarSupports
  ActualFrontierClosedCollarData ClosedFrontierOneSidedCollar
  ActualCornerModelFixedCoordinates ActualOppositePhysicalPairAtlas

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Every frontier point of the SAME actual opposite closed side has ONE
honest closed collar patch inside the SAME protected band. Both literal
physical ends are preserved on its whole closed product by that SAME patch.
No local collar, chart, support or compactness certificate is assumed. -/
theorem exists_actual_closed_opposite_physical_collar_patch
    (F : CofinalFamily R) (n : ℕ) (x : frontier (oppositePhysicalTail F n)) :
    ∃d : ClosedCollarPatch (oppositePhysicalTail F n) (oppositePhysicalTail_isClosed F n)
        (actualBand F n) x,
      (∀z,d.collar z∈range (frontierInA (oppositePhysicalTail_isClosed F n)) ↔ (z.2:ℝ)=0) ∧
      (∀z,(d.collar z:CappedCylinder (U:Set P))∈range (bottom (U:Set P)) ↔
        (z.1:CappedCylinder (U:Set P))∈range (bottom (U:Set P))) ∧
      (∀z,(d.collar z:CappedCylinder (U:Set P))∈range (top (U:Set P)) ↔
        (z.1:CappedCylinder (U:Set P))∈range (top (U:Set P))) := by
  let : LocallyCompactSpace (Ici (0:ℝ)) := isClosed_Ici.locallyCompactSpace
  have atlas := exists_actual_opposite_physical_pair_atlas F n
  dsimp only at atlas
  have hO : IsOpen (actualBand F n) := actualBand_isOpen F n
  have hxA : (x:CappedCylinder (U:Set P))∈frontier (physicalTail F (n+1)) := by
    rw [←oppositePhysicalTail_frontier F n]
    exact x.property
  have hxO : (x:CappedCylinder (U:Set P))∈actualBand F n :=
    physicalFrontier_next_subset_actualBand F n hxA
  let B : Set (CappedCylinder (U:Set P)) := range (bottom (U:Set P))
  let T : Set (CappedCylinder (U:Set P)) := range (top (U:Set P))
  have finish {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
      (φ : OpenPartialHomeomorph (ℝ×Y) (CappedCylinder (U:Set P)))
      (hxφ : (x:CappedCylinder (U:Set P))∈φ.target)
      (M₀ M₁ : Set Y)
      (hcut : ∀y∈φ.source,φ y∈oppositePhysicalTail F n ↔ y.1≤0)
      (hm₀ : ∀y∈φ.source,φ y∈B ↔ y.2∈M₀)
      (hm₁ : ∀y∈φ.source,φ y∈T ↔ y.2∈M₁) :
      ∃d : ClosedCollarPatch (oppositePhysicalTail F n) (oppositePhysicalTail_isClosed F n)
          (actualBand F n) x,
        (∀z,d.collar z∈range (frontierInA (oppositePhysicalTail_isClosed F n)) ↔ (z.2:ℝ)=0) ∧
        (∀z,(d.collar z:CappedCylinder (U:Set P))∈B ↔ (z.1:CappedCylinder (U:Set P))∈B) ∧
        (∀z,(d.collar z:CappedCylinder (U:Set P))∈T ↔ (z.1:CappedCylinder (U:Set P))∈T) := by
    obtain ⟨d,hd,hb,ht⟩ := exists_two_marked_closed_patch_at_frontier φ
      (oppositePhysicalTail F n) (oppositePhysicalTail_isClosed F n)
      B T M₀ M₁ hcut hm₀ hm₁ x hxφ (actualBand F n) hO hxO
    exact ⟨d,hd,hb,ht⟩
  by_cases hxB : (x:CappedCylinder (U:Set P))∈B
  · obtain ⟨φ,hxφ,hφ⟩ := atlas.2.1 x x.property hxB
    let h := Homeomorph.prodAssoc ℝ (Fin 3→ℝ) (Ici (0:ℝ))
    let ψ := changeSource h φ
    apply finish ψ (by simpa [ψ] using hxφ)
      {y : (Fin 3→ℝ)×Ici (0:ℝ) | (y.2:ℝ)=0} ∅
    · intro y hy
      exact (hφ _ ((changeSource_source h φ y).mp hy)).1
    · intro y hy
      exact (hφ _ ((changeSource_source h φ y).mp hy)).2.1
    · intro y hy
      simp only [mem_empty_iff_false,iff_false]
      exact (hφ _ ((changeSource_source h φ y).mp hy)).2.2
  · by_cases hxT : (x:CappedCylinder (U:Set P))∈T
    · obtain ⟨φ,hxφ,hφ⟩ := atlas.2.2 x x.property hxT
      let h := Homeomorph.prodAssoc ℝ (Fin 3→ℝ) (Ici (0:ℝ))
      let ψ := changeSource h φ
      apply finish ψ (by simpa [ψ] using hxφ)
        ∅ {y : (Fin 3→ℝ)×Ici (0:ℝ) | (y.2:ℝ)=0}
      · intro y hy
        exact (hφ _ ((changeSource_source h φ y).mp hy)).1
      · intro y hy
        simp only [mem_empty_iff_false,iff_false]
        exact (hφ _ ((changeSource_source h φ y).mp hy)).2.2
      · intro y hy
        exact (hφ _ ((changeSource_source h φ y).mp hy)).2.1
    · obtain ⟨φ,hxφ,hφ⟩ := atlas.1 x x.property hxB hxT
      apply finish φ hxφ ∅ ∅
      · intro y hy
        exact (hφ y hy).1
      · intro y hy
        simp only [mem_empty_iff_false,iff_false]
        exact (hφ y hy).2.1
      · intro y hy
        simp only [mem_empty_iff_false,iff_false]
        exact (hφ y hy).2.2

end Poincare4D.ActualOppositeClosedCollarData
