import ActualRetainedComponentMaps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualRetainedPi0Surjectivity
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualClosedCompactComponentDeletion ActualPhysicalForestConnectivity

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (n : ℕ)

/-- BOTH-END geometric contact was already proved by the original compact
component deletion chain. This theorem only exposes its actual bottom
ConnectedComponents-map consequence; it does not reconstruct end control. -/
theorem original_bottom_component_map_surjective :
    Surjective (physicalComponentToW R (bottom (U:Set P)) n) := by
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨p,hp⟩ := (retained_component_meets_both_ends R n x.val x.property).1
  have hpS : bottom (U:Set P) p ∈ retainedSet R n :=
    connectedComponentIn_subset _ _ hp
  let y : physicalTrace R (bottom (U:Set P)) n := ⟨p,hpS⟩
  refine ⟨ConnectedComponents.mk y,?_⟩
  change ConnectedComponents.mk (physicalToW R (bottom (U:Set P)) n y) =
    ConnectedComponents.mk x
  apply ConnectedComponents.coe_eq_coe'.mpr
  rw [connectedComponentIn_eq_image x.property] at hp
  obtain ⟨z,hz,hzp⟩ := hp
  have heq : z = physicalToW R (bottom (U:Set P)) n y := Subtype.ext hzp
  rwa [heq] at hz

/-- U-valued top counterpart, using the SAME prior actual retained-component
contact theorem and actual natural component map, with no ends certificate. -/
theorem original_top_component_map_surjective :
    Surjective (physicalComponentToW R (top (U:Set P)) n) := by
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨p,hp⟩ := (retained_component_meets_both_ends R n x.val x.property).2
  have hpS : top (U:Set P) p ∈ retainedSet R n :=
    connectedComponentIn_subset _ _ hp
  let y : physicalTrace R (top (U:Set P)) n := ⟨p,hpS⟩
  refine ⟨ConnectedComponents.mk y,?_⟩
  change ConnectedComponents.mk (physicalToW R (top (U:Set P)) n y) =
    ConnectedComponents.mk x
  apply ConnectedComponents.coe_eq_coe'.mpr
  rw [connectedComponentIn_eq_image x.property] at hp
  obtain ⟨z,hz,hzp⟩ := hp
  have heq : z = physicalToW R (top (U:Set P)) n y := Subtype.ext hzp
  rwa [heq] at hz

end Poincare4D.ActualRetainedPi0Surjectivity
