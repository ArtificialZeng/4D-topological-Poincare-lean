import ClaspSourceBands

/-! Restriction of the constructed map to the actual original S3, with whole
band, foot, and finite-generator formulas. This is source normalization,
not the unresolved source-to-independent-target relative placement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspSourcePlacement
open Set Metric Topology
open IndependentSignedClasp ClaspRelativeCut

abbrev Sphere4 := sphere (0:ClosedCrossBall.E4) 1

theorem ambientCross_gauge (r R : ℝ) (p : ℂ × ℂ) :
    ClosedCrossBall.crossGauge r R (ambientCross p)=ClosedCrossBall.crossGauge r R p := by
  unfold ClosedCrossBall.crossGauge
  rw [(ambientCross_norms p).1,(ambientCross_norms p).2]

theorem ballMap_norm (x : StandardFoldComparison.Ball4) :
    ‖(ballMap x:ClosedCrossBall.E4)‖=‖(x:ClosedCrossBall.E4)‖ := by
  let C:=ClosedCrossBall.homeomorph (by norm_num : (0:ℝ)<GlobalSelfPlumbing.normalRadius)
    (by norm_num : GlobalSelfPlumbing.normalRadius≤1)
  change ‖(C (extendedCross (C.symm x)):ClosedCrossBall.E4)‖=_
  rw [ClosedCrossBall.homeomorph_norm]
  change ClosedCrossBall.crossGauge GlobalSelfPlumbing.normalRadius 1 (ambientCross (C.symm x))=_
  rw [ambientCross_gauge]
  exact (ClosedCrossBall.homeomorph_norm (by norm_num) (by norm_num) (C.symm x)).symm.trans
    (congrArg (fun p : StandardFoldComparison.Ball4 => ‖(p:ClosedCrossBall.E4)‖) (C.apply_symm_apply x))

theorem ballMap_symm_norm (x : StandardFoldComparison.Ball4) :
    ‖(ballMap.symm x:ClosedCrossBall.E4)‖=‖(x:ClosedCrossBall.E4)‖ := by
  have h:=ballMap_norm (ballMap.symm x)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

/-- A SINGLE genuine homeomorphism of the original boundary sphere.
Its inverse is the restriction of the constructed ball inverse. -/
def boundaryMap : Sphere4 ≃ₜ Sphere4 where
  toFun x:=⟨ballMap ⟨x,sphere_subset_closedBall x.property⟩,
    mem_sphere_zero_iff_norm.mpr ((ballMap_norm _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  invFun x:=⟨ballMap.symm ⟨x,sphere_subset_closedBall x.property⟩,
    mem_sphere_zero_iff_norm.mpr ((ballMap_symm_norm _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  left_inv x:=Subtype.ext (congrArg (fun p : StandardFoldComparison.Ball4 => (p:ClosedCrossBall.E4))
    (ballMap.symm_apply_apply ⟨x,sphere_subset_closedBall x.property⟩))
  right_inv x:=Subtype.ext (congrArg (fun p : StandardFoldComparison.Ball4 => (p:ClosedCrossBall.E4))
    (ballMap.apply_symm_apply ⟨x,sphere_subset_closedBall x.property⟩))
  continuous_toFun := (continuous_subtype_val.comp (ballMap.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (ballMap.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem ballMap_cut (b : Bool) (x : ActualParentKirbyBridge.CutSpace b) :
    ballMap (CutParentBall.homeomorph b x)=CutParentBall.homeomorph b (cutMap b x) := by
  let C:=ClosedCrossBall.homeomorph (by norm_num : (0:ℝ)<GlobalSelfPlumbing.normalRadius)
    (by norm_num : GlobalSelfPlumbing.normalRadius≤1)
  change C (extendedCross (C.symm (C (CutParentCross.cutCrossHomeomorph b x))))=
    C ((CutParentCross.cutCrossHomeomorph b)
      ((CutParentCross.cutCrossHomeomorph b).symm (extendedCross (CutParentCross.cutCrossHomeomorph b x))))
  rw [C.symm_apply_apply,Homeomorph.apply_symm_apply]

def normalizedBand (b side : Bool) (p : Band side) : ℂ × ℂ :=
  if side then KinkyPlumbing.signedSwap b ((p.1.val:ℂ),(25/2:ℂ)*(p.2:ℂ))
    else ((p.1.val:ℂ),(25/2:ℂ)*(p.2:ℂ))

theorem ballMap_originalBand (b side : Bool) (p : Band side) :
    (ballMap (originalBallBand b side p):ClosedCrossBall.E4)=
      ‖ClosedCrossBall.coordinates (normalizedBand b side p)‖⁻¹ •
        ClosedCrossBall.coordinates (normalizedBand b side p) := by
  change (ballMap (CutParentBall.homeomorph b (originalBand b side p)):ClosedCrossBall.E4)=_
  rw [ballMap_cut,CutParentBall.homeomorph_apply,cutMap_band]
  apply ClosedCrossBall.radialMap_boundary_formula
  change ClosedCrossBall.crossGauge GlobalSelfPlumbing.normalRadius 1 (normalizedBand b side p)=1
  have h:=sourceCrossBand_gauge b side p
  rw [←ambientCross_gauge GlobalSelfPlumbing.normalRadius 1 (sourceCrossBand b side p),ambientCross_band] at h
  exact h

theorem boundaryMap_originalBand (b side : Bool) (p : Band side) :
    (boundaryMap ⟨originalBallBand b side p,originalBallBand_sphere b side p⟩:ClosedCrossBall.E4)=
      ‖ClosedCrossBall.coordinates (normalizedBand b side p)‖⁻¹ •
        ClosedCrossBall.coordinates (normalizedBand b side p) :=
  ballMap_originalBand b side p

theorem ballMap_originalFoot (b side : Bool) (p : ActualParentKirbyBridge.Cocore) :
    (ballMap (CutParentBall.ballCocore b side p):ClosedCrossBall.E4)=
      ‖ClosedCrossBall.coordinates (normalizedFoot b side p)‖⁻¹ •
        ClosedCrossBall.coordinates (normalizedFoot b side p) := by
  change (ballMap (CutParentBall.homeomorph b (ActualParentKirbyBridge.cutCocore b side p)):ClosedCrossBall.E4)=_
  rw [ballMap_cut,CutParentBall.homeomorph_apply,cutMap_feet]
  apply ClosedCrossBall.radialMap_boundary_formula
  have h: ClosedCrossBall.crossGauge GlobalSelfPlumbing.normalRadius 1
      (CutParentCocore.crossCocore b side p)=1 :=
    (ClosedCrossBall.mem_frontier_closedCrossSet_iff (by norm_num) (by norm_num) _).mp
      (CutParentCocore.crossCocore_frontier b side p)
  have he:=cutMap_feet b side p
  rw [cutMap_cross,CutParentCocore.cutCrossHomeomorph_cocore] at he
  rw [←he,ambientCross_gauge]
  exact h

/-- No unexpanded chosen dumbbell map is used here: each coordinate is the
explicit radial plane map on the actual original full generator cylinder. -/
theorem ballMap_originalTube (b : Bool) (p : unitInterval × CutGeneratorLift.NormalDisk b) :
    (ballMap (CutParentBall.ballTube b p):ClosedCrossBall.E4)=
      ‖ClosedCrossBall.coordinates (ambientCross
        (CutParentCross.cutCrossHomeomorph b (CutGeneratorLift.cutTube b p)))‖⁻¹ •
      ClosedCrossBall.coordinates (ambientCross
        (CutParentCross.cutCrossHomeomorph b (CutGeneratorLift.cutTube b p))) := by
  change (ballMap (CutParentBall.homeomorph b (CutGeneratorLift.cutTube b p)):ClosedCrossBall.E4)=_
  rw [ballMap_cut,CutParentBall.homeomorph_apply,cutMap_cross]
  apply ClosedCrossBall.radialMap_boundary_formula
  rw [ambientCross_gauge]
  exact (ClosedCrossBall.mem_frontier_closedCrossSet_iff (by norm_num) (by norm_num) _).mp
    (CutTubeBoundary.cutTube_cross_frontier b p)

def finiteNormalInclusion (b : Bool)
    (w : ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (oneSign b))) :
    CutGeneratorLift.NormalDisk b :=
  ⟨w,closedBall_subset_closedBall (FiniteSingleCancellation.tubeRadius_le (oneSign b)) w.property⟩

/-- Literal actual finite radius, not a replacement chosen tube. -/
theorem ballMap_actual_finite_generator (b : Bool)
    (p : unitInterval × ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (oneSign b))) :
    (ballMap (CutParentBall.ballTube b (p.1,finiteNormalInclusion b p.2)):ClosedCrossBall.E4)=
      ‖ClosedCrossBall.coordinates (ambientCross
        (CutParentCross.cutCrossHomeomorph b (CutGeneratorLift.cutTube b (p.1,finiteNormalInclusion b p.2))))‖⁻¹ •
      ClosedCrossBall.coordinates (ambientCross
        (CutParentCross.cutCrossHomeomorph b (CutGeneratorLift.cutTube b (p.1,finiteNormalInclusion b p.2)))) :=
  ballMap_originalTube b (p.1,finiteNormalInclusion b p.2)

end Poincare4D.ClaspSourcePlacement
