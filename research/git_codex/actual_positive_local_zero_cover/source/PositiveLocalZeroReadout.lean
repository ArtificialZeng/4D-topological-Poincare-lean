import PositiveLocalZeroCoords

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
namespace Poincare4D.ActualPositiveLocalZeroCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ActualThirdCoreTrack (thirdCoreTrack radialSource crossingAngles)
open ActualC3CornerFormula (cornerFormulaTarget_holds)
open ActualTruncatedThirdCoreIncidence (truncC3Map truncC3Map_inr t₁)
open ActualChildBoundaryPieceCover (crossIndex)

/-- EXACT original native chart readout for all nonnegative original times in its proved source.
`crossChart_parent` uses the original child/seam equality when the depth is zero. -/
theorem original_readout (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false)
    (c : LCentre T w) (t : I) (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) (1/2)) (ht : (t : ℝ) ≤ t₁)
    (hm : Q ((t : ℝ),τ) ∈ fSrc T (T.children 1 w).1 (crossIndex T w c)) :
    fMap T (T.children 1 w).1 (crossIndex T w c) ⟨Q ((t : ℝ),τ), hm⟩ =
      truncC3Map T w (Sum.inr ⟨(t,
        (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩) := by
  let D := lcData c
  have hneg : (Q ((t : ℝ),τ)).1.im ≤ 0 := neg_nonpos.mpr (depth_nonneg _ t.2.1)
  apply Subtype.ext
  apply Subtype.ext
  change crossChart D ⟨Q ((t : ℝ),τ), hm⟩ =
    fVal T (T.children 1 w).1 (truncC3Map T w _)
  rw [truncC3Map_inr, crossChart_parent D _ hneg]
  obtain ⟨hmem, hform⟩ := D.form
    ⟨(((Q ((t : ℝ),τ)).1.re, (Q ((t : ℝ),τ)).2), -(Q ((t : ℝ),τ)).1.im), parent_mem D hm hneg⟩
  rw [hform]
  obtain ⟨p, hp, hreal⟩ := cornerFormulaTarget_holds T w hk t (τ/2) (by linarith [hτ.1]) (by linarith [hτ.2])
  have hsource : radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) (τ/2) =
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle) := by
    rw [hk, radialSource_angle]
  rw [hsource] at hp
  rw [hp]
  apply congrArg (blockIn T 1 (T.children 1 w).1)
  apply congrArg (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2)
  apply (KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
    (by norm_num : normalRadius ≤ portRadius)).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) (Q ((t : ℝ),τ)) =
    KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
      (by norm_num : normalRadius ≤ portRadius) p
  have he : crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) (Q ((t : ℝ),τ)) =
      ((radii ((t : ℝ),τ)).1 • ((crossingAngles false).1 : ℂ),
       (radii ((t : ℝ),τ)).2 • ((crossingAngles false).2 : ℂ)) := by rw [hk, crossParent_Q]
  exact he.trans hreal.symm
end Poincare4D.ActualPositiveLocalZeroCover
