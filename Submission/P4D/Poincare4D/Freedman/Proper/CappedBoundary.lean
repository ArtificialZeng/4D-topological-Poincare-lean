import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.CappedMaps
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section

/-! Manifold and exact boundary of the literal Freedman capped cylinder.
Smoothness is conditional on an existing compatible smooth structure on X;
no smoothing theorem, proper equivalence or product recognition is assumed
or proved here. The geometry is the actual open subset of X × I. -/
noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContinuousMap ContDiff
namespace Poincare4D.CappedBoundary
open ProperCobordism
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type u} [TopologicalSpace X] [ChartedSpace E X]

/-- The cap gives an actual open subset of the original cylinder. -/
def cappedOpen (U : Opens X) : Opens (X × unitInterval) :=
  ⟨CappedCylinder (U : Set X), isOpen_capped U.isOpen⟩

/-- The inherited atlas is on the literal capped subspace. -/
@[instance_reducible] def cappedChartedSpace (U : Opens X) :
    ChartedSpace (ModelProd E (EuclideanHalfSpace 1)) (CappedCylinder (U : Set X)) :=
  TopologicalSpace.Opens.instChartedSpace (s := cappedOpen U)

attribute [local instance] cappedChartedSpace

/-- Given a smooth structure on X, the actual W inherits one from X × I.
Existence of that structure on the original puncture remains a separate goal. -/
theorem isManifold_capped [IsManifold (𝓘(ℝ,E)) ∞ X] (U : Opens X) :
    IsManifold ((𝓘(ℝ,E)).prod (𝓡∂ 1)) ∞ (CappedCylinder (U : Set X)) := by
  change IsManifold ((𝓘(ℝ,E)).prod (𝓡∂ 1)) ∞ (cappedOpen U)
  infer_instance

/-- There is no extra boundary at the deleted part of the top face:
the manifold boundary is exactly the two actual end inclusions. -/
theorem boundary_eq_ends (U : Opens X) :
    ((𝓘(ℝ,E)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set X)) =
      range (bottom (U : Set X)) ∪ range (top (U : Set X)) := by
  change ((𝓘(ℝ,E)).prod (𝓡∂ 1)).boundary (cappedOpen U) = _
  rw [ModelWithCorners.boundary_open, ModelWithCorners.boundary_of_boundaryless_left,
    boundary_Icc]
  ext z
  change (True ∧ (z.val.2 = 0 ∨ z.val.2 = 1)) ↔ _
  constructor
  · rintro ⟨_, hz | hz⟩
    · exact Or.inl ⟨z.val.1, Subtype.ext (Prod.ext rfl hz.symm)⟩
    · have hx : z.val.1 ∈ U := z.property.resolve_left (by rw [hz]; exact lt_irrefl _)
      exact Or.inr ⟨⟨z.val.1,hx⟩, Subtype.ext (Prod.ext rfl hz.symm)⟩
  · rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact ⟨trivial,Or.inl rfl⟩
    · exact ⟨trivial,Or.inr rfl⟩

/-- The bottom and top are disjoint as subsets of the actual W. -/
theorem disjoint_ends (U : Opens X) :
    Disjoint (range (bottom (U : Set X))) (range (top (U : Set X))) := by
  apply disjoint_left.mpr
  rintro z ⟨x,rfl⟩ ⟨y,h⟩
  have he : (1 : unitInterval) = 0 := congrArg (fun q => q.val.2) h
  exact one_ne_zero he

/-- Consequently the side boundary in the proper h-cobordism statement is empty. -/
theorem side_boundary_empty (U : Opens X) :
    ((𝓘(ℝ,E)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set X)) \
      (range (bottom (U : Set X)) ∪ range (top (U : Set X))) = ∅ := by
  rw [boundary_eq_ends, Set.sdiff_self]

/-- For a four-dimensional X, the product model has real dimension five. -/
theorem four_dimensional_model_finrank :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)) = 5 := by
  simp

end Poincare4D.CappedBoundary
