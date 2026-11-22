import A9XGeometryReduction
import A9XWhitneyNormalization

noncomputable section
set_option autoImplicit false
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2 Row4Design
open FiniteBranchingPlumbingTower (LevelTree)

def whitneyBridgeTarget : Prop :=
  ∀ (Q : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
    Nonempty (Row3WhitneyDual R E)

theorem whitneyBridge_iff_compressionBridge :
    whitneyBridgeTarget ↔ torusCompressionBridgeTarget := by
  constructor
  · intro h Q R E
    exact (h Q R E).map Row3WhitneyDual.toOutput
  · intro h Q R E
    exact (h Q R E).map whitneyDualOfOutput

/-- The frozen algebraic bridge suffices for the actual pinned A9 consumer
once its compatible core/torus geometry is constructed. -/
theorem a9Target_of_compressionBridge (hG : compatibleNativeCoreTorusTarget)
    (hC : torusCompressionBridgeTarget) : a9Target := by
  intro Q G pin
  obtain ⟨R⟩ := r2_row3OutputTarget_holds Q (Row4Design.lowNonterminal G)
  obtain ⟨E,hcomp,hnormal⟩ := compatibleGeometry_of_native hG Q G pin
  exact ⟨R,E,hcomp,hnormal,(whitneyBridge_iff_compressionBridge.mpr hC) Q R E⟩

end Poincare4D.A9X
