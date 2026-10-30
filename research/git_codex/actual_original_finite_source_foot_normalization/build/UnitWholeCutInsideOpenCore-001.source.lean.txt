import UnitWholeCutInsideOpenTarget
import UnitWholeCutCore
import RealizedCutInsideOpenCore
import StrictCutCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualPlumbingCutPresentation
open ActualRealizedPlumbingCut ActualRealizedCutCallerConfinement
open ActualCutRadiusStrictBridge

/-- Choose the actual source cut FIRST and a strictly smaller caller-controlled
normal radius SECOND, for the SAME map and SAME actual U. -/
theorem unitWholeCutInsideOpen_of_whole (hWhole : unitWholeCutTarget) :
    unitWholeCutInsideOpenTarget := by
  intro X _ _ _ _ cap P G U hU hImage n κ sign hSwap rmax hrmax
  obtain ⟨δ,hδ,hRoom⟩ := fixed_compatible_caller_radius cap disk P G
    (isCompact_closedBall (0:ℂ) 1) U hU hImage
  let a := G.delta/2
  have ha : CutRadius G a := ⟨half_pos G.delta_pos,half_lt_self G.delta_pos⟩
  obtain ⟨r,hr,hrr,hhalf,_hc,_hl,_ho,_hod,_hld,⟨R⟩⟩ :=
    strictCutAtRadiusTarget_holds X cap disk (isCompact_closedBall (0:ℂ) 1)
      P G a ha (min rmax δ) (lt_min hrmax hδ)
  have hrδ : r<δ := (hrr.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hrmax' : r<rmax := (hrr.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  exact ⟨a,r,ha,hr,lt_min hrmax' (hrr.trans_le (min_le_right _ _)),hhalf,R,
    realized_cut_range_in_caller cap disk P G U δ a r ha R hr hrδ hRoom,
    hWhole X cap P G n κ a r ha hr hhalf sign hSwap R⟩

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutInsideOpen_of_whole
