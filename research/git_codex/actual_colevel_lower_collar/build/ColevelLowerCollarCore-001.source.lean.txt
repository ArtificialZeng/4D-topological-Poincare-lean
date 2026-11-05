import ColevelLowerContinuity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

/-- The actual continuous quotient homotopy starts at identity. -/
theorem actualLowerCollarHomotopy_zero (T : CutFamily F c ε) (z : lowerNeighborhood T) :
    actualLowerCollarHomotopy T (0,z)=z := by
  apply Subtype.ext
  exact adjunctionStep_zero T z.val

/-- Every original lower point is fixed at every time. -/
theorem actualLowerCollarHomotopy_lower (T : CutFamily F c ε) (t : unitInterval)
    (x : T.lowerSet) :
    actualLowerCollarHomotopy T (t,lowerNeighborhoodPoint T x)=lowerNeighborhoodPoint T x := by
  apply Subtype.ext
  exact adjunctionStep_lower T t x

/-- The endpoint enters the same lower copy of the same original adjunction. -/
theorem actualLowerCollarHomotopy_one (T : CutFamily F c ε) (z : lowerNeighborhood T) :
    (actualLowerCollarHomotopy T (1,z)).val∈range T.lowerCopy :=
  adjunctionStep_one_lower T z.val z.property

/-- On every original cell collar the global trajectory is the already-proved
negative collar trajectory, with its original index and all other parameters. -/
theorem actualLowerCollarHomotopy_cell (T : CutFamily F c ε) (t : unitInterval)
    (j : Index F c) (q : cellCollar F c j) :
    (actualLowerCollarHomotopy T (t,cellNeighborhoodPoint T j q)).val=
      T.cellCopy ⟨j,(actualCellCollarHomotopy F c j (t,q)).val⟩ :=
  adjunctionStep_cell T t j q

/-- Entire frozen universal original target, with no new geometric input. -/
theorem colevelLowerCollarTarget_holds : colevelLowerCollarTarget := by
  intro P _ _ U g f₀ f₁ u v c ε N F T
  exact ⟨continuous_adjunctionRadius T,lowerNeighborhood_isOpen T,
    lowerCopy_subset_neighborhood T,cellCopy_mem_neighborhood_iff T,
    actualLowerCollarHomotopy T,actualLowerCollarHomotopy_zero T,
    actualLowerCollarHomotopy_lower T,actualLowerCollarHomotopy_one T,
    actualLowerCollarHomotopy_cell T⟩

#print axioms actualLowerCollarHomotopy_lower
#print axioms actualLowerCollarHomotopy_one
#print axioms colevelLowerCollarTarget_holds
end Poincare4D.ActualColevelLowerCollar
