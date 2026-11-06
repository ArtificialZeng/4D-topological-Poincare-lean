import MatchedSheetWhitneyCircleLiteral
import MatchedWhitneyPathsCore
import TwoHalfNullCircleCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualMatchedWhitneyBoundary
open ActualIntervalWhitneyCircle (actual_sheet_whitney_circle)

/-- The native embedded circle built from the given clean arcs is itself
nullhomotopic in the original working space for equal retained labels. -/
theorem actual_matched_sheet_whitney_circle : matchedSheetWhitneyCircleTarget := by
  intro X ι _ _ _ _ S g R hR hg E qUnit y0 hu _f _W L hLabels
    hS hG hRankS hRankG hClean i j hij hEqual
  obtain ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsmooth,hΔsmooth,hΓreg,hΔreg,
    hAvoid,hInjA,hInjB,hCross,hSmoothA,hSmoothB,hVelocityA,hVelocityB,
    e,he,hFirst,hSecond,hRange,hLeft,hRight,hSmoothLeft,hSmoothRight,hVelocityLeft,hVelocityRight⟩ :=
    actual_sheet_whitney_circle X ι S g R E hS hG hRankS hRankG hClean i j hij
  have hΓ : Continuous Γ := IsInducing.subtypeVal.continuous_iff.mpr hΓsmooth.continuous
  obtain ⟨a,b,ha,hb,_hHom,hLoop⟩ := actual_matched_whitney_paths X ι S g R hR hg E
    qUnit y0 hu L hLabels i j hEqual Γ Δ hΓ hΔsmooth.continuous hΓ0 hΓ1 hΔ0 hΔ1
    (fun t ht => Metric.ball_subset_closedBall (hAvoid t ht).2.1)
  have hFirstPath (t : unitInterval) : e (firstHalf t) = a t :=
    (hFirst t).trans (ha t).symm
  have hSecondPath (t : unitInterval) : e (secondHalf t) = b t :=
    (hSecond t).trans (hb t).symm
  have hNull := (actual_two_half_null_circle X _ _ a b e hFirstPath hSecondPath hLoop).2
  exact ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsmooth,hΔsmooth,hΓreg,hΔreg,
    hAvoid,hInjA,hInjB,hCross,hSmoothA,hSmoothB,hVelocityA,hVelocityB,
    e,he,hFirst,hSecond,hRange,hLeft,hRight,hSmoothLeft,hSmoothRight,hVelocityLeft,hVelocityRight,hNull⟩

end Poincare4D.ActualMatchedWhitneyBoundary
#print axioms Poincare4D.ActualMatchedWhitneyBoundary.actual_matched_sheet_whitney_circle
