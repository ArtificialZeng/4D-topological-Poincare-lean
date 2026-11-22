import A9XReduction
import B4XNative
import Nov18SmoothStageClosed
import PlacementSuppliersR3
import R34Instances

noncomputable section
set_option autoImplicit false

namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2 Row4Design
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)

/-- A pinned depth-two instance on the actual linear tower, from the
accepted smooth stage, corrected calibration and canonical spines. -/
def linearPinnedTower : GeometricTower linearTree 2 where
  nonterminal := fun d v => linearTree_lowNonterminal 2 d.val (by omega) v
  calibration := correctedCalibration
  spines := SpinesR3Assembly.finiteSpines linearTree 2
  smoothStage := Classical.choice (ParentCollarLead.smoothStageTarget_holds_nov18 linearTree 2)

theorem linearPinnedTower_pin : BlockPin linearPinnedTower := fun _ _ => rfl

theorem row3Geometry_empty_for_pinned (Q : LevelTree) (G : GeometricTower Q 2) :
    IsEmpty (Row3Geometry Q) :=
  Row4Design.B4X.row3Geometry_isEmpty_of_lowNonterminal Q (Row4Design.lowNonterminal G)

theorem not_a9Target : ¬ a9Target := by
  intro h
  obtain ⟨_,E,_⟩ := h linearTree linearPinnedTower linearPinnedTower_pin
  exact (row3Geometry_empty_for_pinned linearTree linearPinnedTower).false E

theorem not_torusTransverseOnceTarget : ¬ torusTransverseOnceTarget := by
  intro h
  obtain ⟨E⟩ := h linearTree
  exact (row3Geometry_empty_for_pinned linearTree linearPinnedTower).false E

theorem not_nativeCoreTorusTarget : ¬ nativeCoreTorusTarget :=
  fun h => not_torusTransverseOnceTarget (torusTransverseOnceTarget_of_native h)

theorem not_compatibleNativeCoreTorusTarget : ¬ compatibleNativeCoreTorusTarget := by
  intro h
  obtain ⟨E,_⟩ := compatibleGeometry_of_native h linearTree linearPinnedTower linearPinnedTower_pin
  exact (row3Geometry_empty_for_pinned linearTree linearPinnedTower).false E

theorem depthOnePort_nonempty (Q : LevelTree) (hQ : LowNonterminal Q 2) :
    Nonempty (PortIndex Q 1) := by
  let v := (Q.children 0).symm ⟨rootVertex Q,⟨0,hQ 0 (by decide) (rootVertex Q)⟩⟩
  exact ⟨⟨v,⟨0,hQ 1 one_le_two v⟩⟩⟩

/-- The pinned case contains actual compression data, including a nonempty
family of ports. This test uses the same tower as the refutation. -/
theorem frozen_compression_inputs_nonempty :
    ∃ G : GeometricTower linearTree 2, BlockPin G ∧
      Nonempty (Row3Output (SpinesR3Assembly.finiteSpines linearTree 2)) ∧
      Nonempty (PortIndex linearTree 1) :=
  ⟨linearPinnedTower,linearPinnedTower_pin,
    r2_row3OutputTarget_holds _ (linearTree_lowNonterminal _),
    depthOnePort_nonempty _ (linearTree_lowNonterminal _)⟩

end Poincare4D.A9X
