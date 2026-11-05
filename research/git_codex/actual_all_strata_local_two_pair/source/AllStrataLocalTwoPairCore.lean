import AllStrataDegreeTwoCore
import ClosedDiskEuclideanPair

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut HCCommonEndCutContract
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

theorem handle_relative_two_subsingleton (k l : ℕ) (hk : k≠2) :
    Subsingleton (integralRelativeHomology 2 (handleFace k l)) := by
  let := closedDisk_relative_two_subsingleton k hk
  refine ⟨fun a b => ?_⟩
  obtain ⟨x,rfl⟩ := (handleCore_relative_bijective k l 2).surjective a
  obtain ⟨y,rfl⟩ := (handleCore_relative_bijective k l 2).surjective b
  exact congrArg (integralRelativeHomologyMap 2 (handleCore k l) (handleCore_maps k l))
    (Subsingleton.elim x y)

theorem halfHandle_relative_two_subsingleton (k l : ℕ) (hk : k≠2) :
    Subsingleton (integralRelativeHomology 2 (halfHandleFace k l)) := by
  let := closedDisk_relative_two_subsingleton k hk
  refine ⟨fun a b => ?_⟩
  obtain ⟨x,rfl⟩ := (halfHandleCore_relative_bijective k l 2).surjective a
  obtain ⟨y,rfl⟩ := (halfHandleCore_relative_bijective k l 2).surjective b
  exact congrArg (integralRelativeHomologyMap 2 (halfHandleCore k l) (halfHandleCore_maps k l))
    (Subsingleton.elim x y)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Every original off-two cell pair has trivial relative H2, including
negative degree0/1 and both end strata, without discarding any cell. -/
theorem allCell_off_two_subsingleton (F : JointFamily U g f₀ f₁ u v N)
    (c : ℝ) (j : Index F c) (hj : cellDegree F c j≠2) :
    Subsingleton (integralRelativeHomology 2 (cellFace F c j)) := by
  rcases j with p | (p | p)
  · change F.interior.k p.val≠2 at hj
    exact handle_relative_two_subsingleton (F.interior.k p.val) (5-F.interior.k p.val) hj
  · change F.bottom.k p.val≠2 at hj
    exact halfHandle_relative_two_subsingleton (F.bottom.k p.val) (4-F.bottom.k p.val) hj
  · change F.top.k p.val≠2 at hj
    exact halfHandle_relative_two_subsingleton (F.top.k p.val) (4-F.top.k p.val) hj

/-- Actual entire frozen ALL-strata local-pair raw. No finite index family
is assumed inhabited, and boundary index-two summands remain present. -/
theorem allStrataLocalTwoPairTarget_holds : allStrataLocalTwoPairTarget := by
  intro P _ _ U g f₀ f₁ u v N F c j
  exact ⟨allCell_off_two_subsingleton F c j,allCellCore2_relative_bijective F c j⟩

#print axioms allCell_off_two_subsingleton
#print axioms allStrataLocalTwoPairTarget_holds
end Poincare4D.ActualAllStrataLocalTwoPair
