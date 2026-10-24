import LocalBranchCore
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualLocalTrackBranchReadout
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (thirdCoreTrack radialSource)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane ICoord JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- The full original branch coordinate, including the ACTUAL signed port map. -/
theorem branchCoord_contDiff (T:LevelTree) (w:Vertex T 2) (b:Bool) :
    ContDiff ℝ ∞ (branchCoord T w b) :=
  ((portMap (T.sign 1 (T.children 1 w).1) ((T.children 1 w).2,b)).contDiff.comp
    (branchPhysical_smooth _ _)).add contDiff_const

/-- Complex parameters for the forthcoming finite compact chart-image cover. -/
def branchPlaneCoord (T:LevelTree) (w:Vertex T 2) (b:Bool) (z:ℂ) : ℂ × ℂ :=
  branchCoord T w b (z.re,z.im)

theorem branchPlaneCoord_contDiff (T:LevelTree) (w:Vertex T 2) (b:Bool) :
    ContDiff ℝ ∞ (branchPlaneCoord T w b) :=
  (branchCoord_contDiff T w b).comp (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff)

/-- The literal ORIGINAL truncated C3 value, in its actual parent chart.
No full original disk smoothness or chart-source membership premise. -/
theorem branch_trunc_readout (T:LevelTree) (w:Vertex T 2) (b:Bool)
    (t:I) (r:ℝ) (ht0:0<(t:ℝ)) (ht1:(t:ℝ)≤t₁)
    (hr0:0<r) (hr1:r<1/4) (hr:branchSide b r) :
    letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
    (lChartDiffeo (ieFamily T (T.children 1 w).1) (branchIndex T w b)).toPartialEquiv
      (branchCoord T w b ((t:ℝ),r)) =
      truncC3Map T w (Sum.inr ⟨(t,radialSource (T.kinkCount 2 w)
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r),ht1⟩) := by
  letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
  have ht2 : (t:ℝ)<1 := by norm_num [t₁] at ht1; linarith
  have hmem:=branch_mem_wSrc T w b t r ht0 ht2 hr0 hr1 hr
  rw [lChartDiffeo_apply (ieFamily T (T.children 1 w).1) (branchIndex T w b) _ hmem]
  apply Subtype.ext
  apply Subtype.ext
  exact (branch_block_readout T w b t r ht0 ht2 hr0 hr1 hr).choose_spec

/-- Literal frozen target, consumed by the actual producer. -/
theorem localBranchReadout_raw :
  (∀ s b:Bool, ContDiff ℝ ∞ (branchPhysical s b)) ∧
  ∀ (T:LevelTree) (w:Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ i:Bool→FIndex T (T.children 1 w).1,
      ∀ (b:Bool) (t:I) (r:ℝ), 0<(t:ℝ) → (t:ℝ)<1 →
        0<r → r<1/4 → branchSide b r →
        ∃ h:branchCoord T w b ((t:ℝ),r)∈fSrc T (T.children 1 w).1 (i b),
          fVal T (T.children 1 w).1
            (fMap T (T.children 1 w).1 (i b) ⟨branchCoord T w b ((t:ℝ),r),h⟩)=
              thirdCoreTrack T w t (radialSource (T.kinkCount 2 w)
                (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) :=
  localBranchReadoutTarget_holds
end Poincare4D.ActualLocalTrackBranchReadout
#print axioms Poincare4D.ActualLocalTrackBranchReadout.localBranchReadout_raw
#print axioms Poincare4D.ActualLocalTrackBranchReadout.branch_trunc_readout
