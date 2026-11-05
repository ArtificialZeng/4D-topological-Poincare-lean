import LocalModelPairEquivalences

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut HCCommonEndCutContract
open ActualOriginalTwoCoreRelativeRead
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

def handleIndexTwoCore (k l : ℕ) (hk : k=2) : C(ClosedCell 2,StandardHandle k l) :=
  let e := closedCellIndexHomeomorph k hk
  ⟨fun q => (e q,diskZero l),e.continuous.prodMk continuous_const⟩

theorem handleIndexTwoCore_maps (k l : ℕ) (hk : k=2) :
    MapsTo (handleIndexTwoCore k l hk) sourceBoundary (handleFace k l) := by
  intro q hq
  change ‖(closedCellIndexHomeomorph k hk q).val‖=1
  rw [closedCellIndexHomeomorph_norm]
  exact hq

theorem handleIndexTwoCore_relative_bijective (k l : ℕ) (hk : k=2) :
    Bijective (integralRelativeHomologyMap 2 (handleIndexTwoCore k l hk)
      (handleIndexTwoCore_maps k l hk)) := by
  subst k
  exact handleCore_relative_bijective 2 l 2

def halfHandleIndexTwoCore (k l : ℕ) (hk : k=2) :
    C(ClosedCell 2,StandardHandle k l × unitInterval) :=
  let e := closedCellIndexHomeomorph k hk
  ⟨fun q => ((e q,diskZero l),0),(e.continuous.prodMk continuous_const).prodMk continuous_const⟩

theorem halfHandleIndexTwoCore_maps (k l : ℕ) (hk : k=2) :
    MapsTo (halfHandleIndexTwoCore k l hk) sourceBoundary (halfHandleFace k l) := by
  intro q hq
  change ‖(closedCellIndexHomeomorph k hk q).val‖=1
  rw [closedCellIndexHomeomorph_norm]
  exact hq

theorem halfHandleIndexTwoCore_relative_bijective (k l : ℕ) (hk : k=2) :
    Bijective (integralRelativeHomologyMap 2 (halfHandleIndexTwoCore k l hk)
      (halfHandleIndexTwoCore_maps k l hk)) := by
  subst k
  exact halfHandleCore_relative_bijective 2 l 2

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- The EXACT frozen canonical core relative map is bijective for every
index-two original cell, including BOTH physical end strata. -/
theorem allCellCore2_relative_bijective
    (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (j : Index F c) (hj : cellDegree F c j=2) :
    Bijective (integralRelativeHomologyMap 2 (allCellCore2 F c j hj) (allCellCore2_maps F c j hj)) := by
  rcases j with p | (p | p)
  · change F.interior.k p.val=2 at hj
    exact handleIndexTwoCore_relative_bijective (F.interior.k p.val) (5-F.interior.k p.val) hj
  · change F.bottom.k p.val=2 at hj
    exact halfHandleIndexTwoCore_relative_bijective (F.bottom.k p.val) (4-F.bottom.k p.val) hj
  · change F.top.k p.val=2 at hj
    exact halfHandleIndexTwoCore_relative_bijective (F.top.k p.val) (4-F.top.k p.val) hj

#print axioms allCellCore2_relative_bijective
end Poincare4D.ActualAllStrataLocalTwoPair
