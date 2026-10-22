import RelativeReplacementComposition

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The ENTIRE actual coordinate homotopy stays in the genuine interior on
any old interior working locus, with no Boundaryless instance on X. -/
theorem chartPath_interior (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (c g : ℂ→Ambient) {U S : Set ℂ}
    (hrange : ∀ t z, z∈U → coordinateSegment c g (t,z)∈e.target)
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∀ t z, z∈S → JFour.IsInteriorPoint (chartPath e δ c g U (t,z)) := by
  intro t z hz
  by_cases hzU : z∈U
  · rw [chartPath,ite_eq_left hzU]
    exact inverse_chart_interior e (hrange t z hzU)
  · rw [chartPath,ite_eq_right hzU]
    exact hinterior z hz

theorem chartPaste_interior (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (g : ℂ→Ambient) {U S : Set ℂ}
    (hrange : MapsTo g U e.target) (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∀ z∈S, JFour.IsInteriorPoint (chartPaste e δ g U z) := by
  intro z hz
  by_cases hzU : z∈U
  · rw [chartPaste,ite_eq_left hzU]
    exact inverse_chart_interior e (hrange hzU)
  · rw [chartPaste,ite_eq_right hzU]
    exact hinterior z hz

end Poincare4D.ManifoldRelativeImmersion
