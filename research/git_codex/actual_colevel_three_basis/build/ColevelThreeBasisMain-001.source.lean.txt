import ColevelThreeBasisCore

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelThreeBasis
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualAllStrataLocalTwoPair ActualOriginalHandleBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual ALL-strata SAME-a degree-three core basis using the existing
source disk class, including empty and mixed-degree families. -/
theorem actual_colevel_three_basis : colevelThreeBasisTarget := colevelThreeBasisTarget_holds

/-- Complete inline frozen raw interface, no named output property. -/
theorem actual_colevel_three_basis_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (_hg : Continuous g),
    Function.Bijective (colevelThreeBasisMap F A a) := actual_colevel_three_basis

#print axioms actual_colevel_three_basis
#print axioms actual_colevel_three_basis_literal
end Poincare4D.ActualColevelThreeBasis
