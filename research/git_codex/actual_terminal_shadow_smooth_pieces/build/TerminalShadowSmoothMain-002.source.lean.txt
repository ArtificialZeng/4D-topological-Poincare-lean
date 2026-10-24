import TerminalShadowSmoothLocal
import TerminalShadowSmoothGeometry
import TerminalShadowSmoothRaw
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalShadowSmoothPieces
open Set Metric Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open scoped ContDiff

theorem terminalShadowSmoothTarget_holds : terminalShadowSmoothTarget :=
  ⟨localPieces,fun _ negative k => ⟨outsideExtension negative k,
    outsideExtension_contDiff negative k,outsideExtension_agrees negative k⟩,
    original_halves,original_stage_ray⟩

theorem exact_consumer : terminalShadowSmoothTarget :=
  raw_terminalShadowSmoothTarget terminalShadowSmoothTarget_holds

/-- Original positive-band annulus, all points, both ends, same clock and same Stage. -/
theorem original_shadow_halves (T : LevelTree) (N : ℕ) (i : TerminalPort T N)
    (r s u t : I) :
    shadow T N (originalCircle T N i) r s ((((u:ℝ)/2:ℝ):loopCircle),t) =
      stageBlock T N N le_rfl i.1 (FiniteKinkPlumbing.localInclusion (T.sign N i.1) i.2
        (localRayPoint (T.sign N i.1 i.2) u (Icc.convexComb r s t))) ∧
    shadow T N (originalCircle T N i) r s ((((1+(u:ℝ))/2:ℝ):loopCircle),t) =
      stageBlock T N N le_rfl i.1 (FiniteKinkPlumbing.outsideInclusion (T.sign N i.1)
        (outsideRayPoint (T.sign N i.1 i.2) i.2 u (Icc.convexComb r s t))) := by
  change actualRay T N (originalCircle T N i _,Icc.convexComb r s t) = _ ∧
    actualRay T N (originalCircle T N i _,Icc.convexComb r s t) = _
  rw [original_stage_ray,original_stage_ray]
  exact ⟨congrArg (stageBlock T N N le_rfl i.1)
      ((original_halves _ (T.sign N i.1) i.2 u (Icc.convexComb r s t)).1),
    congrArg (stageBlock T N N le_rfl i.1)
      ((original_halves _ (T.sign N i.1) i.2 u (Icc.convexComb r s t)).2)⟩
end Poincare4D.ActualTerminalShadowSmoothPieces
#print axioms Poincare4D.ActualTerminalShadowSmoothPieces.exact_consumer
#print axioms Poincare4D.ActualTerminalShadowSmoothPieces.original_shadow_halves
