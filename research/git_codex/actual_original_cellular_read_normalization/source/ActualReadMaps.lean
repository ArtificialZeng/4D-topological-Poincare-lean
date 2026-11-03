import CellularReadNormalizationTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalCellularReadNormalization
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualOriginalUpperSelectedRead ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Real original lower provenance, before constructing a relative read map. -/
theorem actualReadMapsTo [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    MapsTo (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
      (transportedLowerCut F A a) targetPoint := by
  intro y hy
  rcases hy with ⟨z,⟨x,hx⟩,hz⟩
  change actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous y=OnePoint.infty
  have hxy : a (A.cut.lowerCopy x)=y := (congrArg a hx).trans hz
  rw [←hxy]
  exact actualUpperSelectedRead_lower A.cut a p h₂ C.smooth.continuous x

end Poincare4D.ActualOriginalCellularReadNormalization
#print axioms Poincare4D.ActualOriginalCellularReadNormalization.actualReadMapsTo
