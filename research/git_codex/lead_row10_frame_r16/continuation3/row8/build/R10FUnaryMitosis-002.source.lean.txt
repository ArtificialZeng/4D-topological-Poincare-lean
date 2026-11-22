import R10FUnaryTail
import ActualRelativeUpperSixNullity

/-! The actual unary host and the first geometric output required from the
seven applications of the revised Theorem 4.4. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology

namespace Poincare4D.R10F.Unary

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open JointAssociation (unary)
open PlacementContractR3
open Thm51Rows34 (InternalTower)
open ActualMitosis
open AdjunctionGroupGeneration (KillsPi1)

/-- Open producer output for the first relative Mitosis in the actual host.
The original full root and boundary equations are the InternalTower fields. -/
structure FirstMitosisPlacement where
  tree : LevelTree
  infinite : CoreCassonTarget.NoTerminalVertices tree
  into : InternalTower unary 5 tree 12
  four_spines : ∀ j : Fin 4,
    into.Agreement host.spines (SpinesR3Assembly.finiteSpines tree 12) j.val
      (by omega) (by omega)
  smooth : into.IsSmooth host.smoothStage (ActualExplicitSeam.smoothStage tree 12)

/-- After the marked thirteen-layer placement is supplied, the literal upper
component has a compact nonempty carrier and trivial inclusion on pi1 in the
complement of the boundary and protected lower four spines. -/
theorem firstProtectedUpper (M : FirstMitosisPlacement) :
    ∃ v : Vertex M.tree 6,
      IsCompact (placedUpperSix M.into v) ∧
      IsPathConnected (placedUpperSix M.into v) ∧
      Disjoint (placedUpperSix M.into v)
        (physicalBoundary unary 5 ∪ lowerSpine host.spines ⟨3, by decide⟩) ∧
      KillsPi1 (placedUpperSixInclusion M.into host.spines
        (SpinesR3Assembly.finiteSpines M.tree 12) (M.four_spines 3) v) := by
  obtain ⟨v⟩ := ActualAlphaDesign.vertices_nonempty M.tree M.infinite 6
  refine ⟨v, isCompact_placedUpperSix M.into v, isPathConnected_placedUpperSix M.into v,
    disjoint_union_right.mpr ⟨placedUpperSix_avoids_boundary M.into v,
      placedUpperSix_avoids_protected_spines M.into host.spines
        (SpinesR3Assembly.finiteSpines M.tree 12) (M.four_spines 3) v⟩,
    placedUpperSix_killsPi1 M.into host.spines (SpinesR3Assembly.finiteSpines M.tree 12)
      (M.four_spines 3) v⟩

/-- The package at depths 6–11 is exactly the native six-layer carrier.
Its inclusion at depth 12 uses the actual original attaching map. -/
theorem nativeUpperSix_package :
    range (shiftStage 6 5) = upperSix unary (vertex 6) ∧
      IsPathConnected (upperSix unary (vertex 6)) ∧
      KillsPi1 (branchStep unary (vertex 6) 5) := by
  have hc : tailStages 6 5 = branchSet unary (vertex 6) 5 := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      let w : BranchVertex unary (vertex 6) j.val :=
        ⟨vertex (6+j.val), vertex_unique 6 (upperAncestor unary j.val (vertex (6+j.val)))⟩
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨w, hj⟩⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨w, hw⟩ := mem_iUnion.mp hj
      have he := vertex_unique (6+j.val) w.val
      change x ∈ range (blockIn unary 11 (6+j.val) (by omega) w.val) at hw
      rw [he] at hw
      exact mem_iUnion.mpr ⟨j, hw⟩
  exact ⟨(shiftStage_range 6 5).trans (hc.trans (branchSet_five unary (vertex 6))),
    isPathConnected_upperSix unary (vertex 6), branchStep_killsPi1 unary (vertex 6) 5⟩

end Poincare4D.R10F.Unary
