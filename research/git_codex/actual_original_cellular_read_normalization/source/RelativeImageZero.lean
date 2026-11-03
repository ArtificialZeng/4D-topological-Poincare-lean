import CellularReadNormalizationTarget
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set
universe u
namespace Poincare4D.ActualOriginalCellularReadNormalization
open DifferentialGeometry.Topology

/-- An ACTUAL map whose entire image lies in the target subspace induces
the zero relative chain map, by the genuine quotient projection. -/
theorem relativeChainMap_zero_of_image_subspace
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) (hall : ∀x,f x∈B) :
    integralRelativeChainMap f hf=0 := by
  let fB : ContinuousMap X B := ⟨fun x=>⟨f x,hall x⟩,f.continuous.subtype_mk _⟩
  have hfactor : (singularSubspaceInclusion B).comp fB=f := by
    apply ContinuousMap.ext
    intro x
    rfl
  apply (cancel_epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)))).mp
  rw [integralRelativeChainMap_π,comp_zero,←hfactor,
    integralSingularChainMap_comp,Category.assoc,cokernel.condition,comp_zero]

/-- Thus the true relative homology map vanishes in EVERY degree. -/
theorem relativeHomologyMap_zero_of_image_subspace
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : ContinuousMap X Y) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) (hall : ∀x,f x∈B) :
    integralRelativeHomologyMap n f hf=0 := by
  unfold integralRelativeHomologyMap
  rw [relativeChainMap_zero_of_image_subspace f hf hall,HomologicalComplex.homologyMap_zero]
  rfl

end Poincare4D.ActualOriginalCellularReadNormalization
