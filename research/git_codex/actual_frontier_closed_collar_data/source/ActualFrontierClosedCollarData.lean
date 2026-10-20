import MarkedClosedCollarPatch
import ActualFullPhysicalFrontierAtlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFrontierClosedCollarData
open ProperCobordism OriginalCountableMorseDecomposition OriginalFinitePi0Augmentation
  OriginalFiniteProperCollapse ActualFinitePhysicalHalfhandleFamily
  ActualWholeHalfhandleTailAdjunction ActualPhysicalStageRefinement
  ClosedFrontierOneSidedCollar ActualCornerModelFixedCoordinates

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {low mid deep : ℕ} {hmd : mid≤deep}

/-- The NEW actual enlarged tail of the SAME already selected coherent Q. -/
def actualTail (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D)) : Set (CappedCylinder (U:Set P)) :=
  Aplus R mid (fun i=>(Q.family.Sb i).calibrated) (fun j=>(Q.family.St j).calibrated)

theorem actualTail_closed (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D)) : IsClosed (actualTail D Q) :=
  Q.family.isClosed

def boundaryInclusion (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D)) :
    C(frontier (actualTail D Q),actualTail D Q) := frontierInclusion (actualTail_closed D Q)

theorem boundaryInclusion_isClosedEmbedding (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D)) :
    IsClosedEmbedding (boundaryInclusion D Q) := frontierInclusion_isClosedEmbedding _

theorem boundaryInclusion_range (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D)) :
    range (boundaryInclusion D Q)=Subtype.val ⁻¹' frontier (actualTail D Q) :=
  frontierInclusion_range _

/-- Actual physical ends, as subsets of the literal new tail X. -/
def bottomMark (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D)) : Set (actualTail D Q) :=
  Subtype.val ⁻¹' range (bottom (U:Set P))

def topMark (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D)) : Set (actualTail D Q) :=
  Subtype.val ⁻¹' range (top (U:Set P))

/-- Every actual frontier point has ONE actual closed collar patch, inside ANY
given ambient open neighborhood, preserving BOTH literal physical-end subsets.
All compactness, closed embeddedness, source safety, zero-section and open-image
data are outputs of the existing chart construction. No collar is assumed. -/
theorem exists_actual_closed_physical_collar_patch
    (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D))
    (x : frontier (actualTail D Q))
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hxO : (x:CappedCylinder (U:Set P))∈O) :
    ∃d : ClosedCollarPatch (actualTail D Q) (actualTail_closed D Q) O x,
      (∀z,d.collar z∈range (boundaryInclusion D Q) ↔ (z.2:ℝ)=0) ∧
      (∀z,d.collar z∈bottomMark D Q ↔ boundaryInclusion D Q z.1.val∈bottomMark D Q) ∧
      (∀z,d.collar z∈topMark D Q ↔ boundaryInclusion D Q z.1.val∈topMark D Q) := by
  let : LocallyCompactSpace (Ici (0:ℝ)) := isClosed_Ici.locallyCompactSpace
  have atlas := ActualFullPhysicalFrontierAtlas.exists_actual_physical_frontier_pair_atlas D Q
  dsimp only at atlas
  let B : Set (CappedCylinder (U:Set P)) := range (bottom (U:Set P))
  let T : Set (CappedCylinder (U:Set P)) := range (top (U:Set P))
  have finish {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
      (φ : OpenPartialHomeomorph (ℝ×Y) (CappedCylinder (U:Set P)))
      (hxφ : (x:CappedCylinder (U:Set P))∈φ.target)
      (M₀ M₁ : Set Y)
      (hcut : ∀y∈φ.source,φ y∈actualTail D Q ↔ y.1≤0)
      (hm₀ : ∀y∈φ.source,φ y∈B ↔ y.2∈M₀)
      (hm₁ : ∀y∈φ.source,φ y∈T ↔ y.2∈M₁) :
      ∃d : ClosedCollarPatch (actualTail D Q) (actualTail_closed D Q) O x,
        (∀z,d.collar z∈range (boundaryInclusion D Q) ↔ (z.2:ℝ)=0) ∧
        (∀z,d.collar z∈bottomMark D Q ↔ boundaryInclusion D Q z.1.val∈bottomMark D Q) ∧
        (∀z,d.collar z∈topMark D Q ↔ boundaryInclusion D Q z.1.val∈topMark D Q) := by
    obtain ⟨d,hd,hb,ht⟩ := exists_two_marked_closed_patch_at_frontier φ
      (actualTail D Q) (actualTail_closed D Q) B T M₀ M₁ hcut hm₀ hm₁ x hxφ O hO hxO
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

end Poincare4D.ActualFrontierClosedCollarData
