import ColevelTwoBasisCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelTwoBasis
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse
open ActualAllStrataLocalTwoPair
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual ALL-strata full relative H2 basis and exact selected coordinates. -/
theorem actual_colevel_two_basis : colevelTwoBasisTarget := colevelTwoBasisTarget_holds

theorem actual_colevel_two_basis_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a),
    Function.Bijective (colevelBasisMap F A a) ∧
    ∀ (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
      (x : AllTwo F c→₀ℤ),
      integralRelativeHomologyMap 2
        (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
        (actualReadMapsTo F A a C p h₂) (colevelBasisMap F A a x)=
          x ⟨.inl p,h₂⟩ • targetGenerator := actual_colevel_two_basis

#print axioms actual_colevel_two_basis
#print axioms actual_colevel_two_basis_literal
end Poincare4D.ActualColevelTwoBasis
