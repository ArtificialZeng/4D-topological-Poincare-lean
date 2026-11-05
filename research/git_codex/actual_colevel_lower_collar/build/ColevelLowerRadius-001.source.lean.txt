import ColevelLowerCollarTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelLowerCollar
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ActualAllStrataCellFaceCollar
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

theorem adjunctionRadius_lower (T : CutFamily F c ε) (x : T.lowerSet) :
    adjunctionRadius T (T.lowerCopy x)=1 := rfl

theorem adjunctionRadius_cell (T : CutFamily F c ε) (j : Index F c)
    (q : cellSpace F c j) : adjunctionRadius T (T.cellCopy ⟨j,q⟩)=cellRadius F c j q := rfl

/-- A genuinely continuous quotient scalar, not a separately asserted collar. -/
theorem continuous_adjunctionRadius (T : CutFamily F c ε) :
    Continuous (adjunctionRadius T) := by
  apply continuous_quot_lift
  exact (continuous_sigma (fun j => continuous_cellRadius F c j)).sumElim continuous_const

theorem lowerNeighborhood_isOpen (T : CutFamily F c ε) : IsOpen (lowerNeighborhood T) :=
  isOpen_lt continuous_const (continuous_adjunctionRadius T)

theorem lowerCopy_subset_neighborhood (T : CutFamily F c ε) :
    range T.lowerCopy ⊆ lowerNeighborhood T := by
  rintro z ⟨x,rfl⟩
  change (1:ℝ)/2<adjunctionRadius T (T.lowerCopy x)
  rw [adjunctionRadius_lower]
  norm_num

theorem cellCopy_mem_neighborhood_iff (T : CutFamily F c ε) (j : Index F c)
    (q : cellSpace F c j) : T.cellCopy ⟨j,q⟩∈lowerNeighborhood T ↔
      (1:ℝ)/2<cellRadius F c j q := Iff.rfl

theorem continuous_lowerNeighborhoodPoint (T : CutFamily F c ε) :
    Continuous (lowerNeighborhoodPoint T) :=
  (continuous_adjunctionLower T.inclusion T.attaching).subtype_mk _

theorem continuous_cellNeighborhoodPoint (T : CutFamily F c ε) (j : Index F c) :
    Continuous (cellNeighborhoodPoint T j) :=
  ((continuous_adjunctionCell T.inclusion T.attaching).comp
    (continuous_sigmaMk.comp continuous_subtype_val)).subtype_mk _

#print axioms continuous_adjunctionRadius
#print axioms lowerNeighborhood_isOpen
end Poincare4D.ActualColevelLowerCollar
