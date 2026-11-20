import A9XRimRank
import A9XRimWindow
import A9XStageCollar
import R4DAssembly

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff Manifold
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {Q : LevelTree}
  (S : SmoothStage Q 2) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
  (a : PortIndex Q 1)

/-- Actual marked one-sided compression. The original parameter sphere,
the complement, and all old marks in the relative sets are unchanged. -/
def markedOneSidedCompression : MarkedOneSidedCompression S R a where
  sphere := foldRepaired R a
  fromOriginal := foldFromOriginal R a
  fromRounded := {
    toHomotopy := (foldHomotopy R a).toHomotopy
    prop' := fun t p hp => hp.elim (foldTrack_exterior R a t p)
      (fun h => foldTrack_fixedCutoff R a t h) }
  rim_read := foldRepaired_wider_rim_read R a
  rim_regular b q _ := ⟨(inwardRoundingRead_smooth _ foldWidth_pos b).contDiffAt,
    inwardRoundingRead_rank _ foldWidth_pos b q⟩
  collar_read b _ hz := collarWindow_native_eval R a b hz
  collar_regular b _ hz := collarWindow_native_regular R a b hz
  collar_stage b _ hz := foldStageCollar_regular R a S b hz

theorem pinnedOneSidedCompressionTarget_holds : pinnedOneSidedCompressionTarget := by
  intro Q G _
  obtain ⟨R⟩ := r2_row3OutputTarget_holds Q (Row4Design.lowNonterminal G)
  exact ⟨R,fun a => ⟨markedOneSidedCompression G.smoothStage R a⟩⟩

end Poincare4D.A9X
