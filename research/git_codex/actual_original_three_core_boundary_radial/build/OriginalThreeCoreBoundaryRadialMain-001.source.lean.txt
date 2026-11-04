import ActualThreeCoreBoundaryRadial

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalThreeCoreBoundaryRadial
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

theorem actual_three_core_boundary_radial : threeCoreBoundaryRadialTarget := by
  intro P _ _ _ U g f₀ f₁ u v c ε N F T _hg p h₃
  exact threeCoreBoundaryRadialProperty_holds F T p h₃

theorem actual_original_three_core_boundary_radial : originalThreeCoreBoundaryRadialTarget := by
  intro P _ _ _ U g f₀ f₁ u v c ε N F hε _hg
  obtain ⟨T⟩ := exists_cutFamily F c ε hε
  exact ⟨T,fun p h₃ => threeCoreBoundaryRadialProperty_holds F T p h₃⟩

theorem actual_three_core_boundary_radial_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ε : ℝ)
    (N : Set (CappedCylinder (U : Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε)
    (_hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3),
    threeCoreBoundaryRadialProperty F T p h₃ := actual_three_core_boundary_radial

theorem actual_original_three_core_boundary_radial_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ε : ℝ)
    (N : Set (CappedCylinder (U : Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (_hε : 0<ε) (_hg : Continuous g),
    ∃ T : CutFamily F c ε,
      ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
        threeCoreBoundaryRadialProperty F T p h₃ := actual_original_three_core_boundary_radial

#print axioms actual_three_core_boundary_radial
#print axioms actual_original_three_core_boundary_radial
#print axioms actual_three_core_boundary_radial_literal
#print axioms actual_original_three_core_boundary_radial_literal
end Poincare4D.ActualOriginalThreeCoreBoundaryRadial
