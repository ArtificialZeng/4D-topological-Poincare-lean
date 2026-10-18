import ClaspRelativeEndDisks
import Poincare4D.HalfRoofBoundary

/-! Recover the original retained bands in the actual extended-cross sphere,
then evaluate their full end disks using the proved chosen-map restrictions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspRelativeCut
open Set Metric Topology ContinuousMap
open IndependentSignedClasp DifferentialGeometry.Topology

/-- Original half-outside points, before any ambient straightening. -/
def sourceHalf (side : Bool) (p : Band side) : ActualParentKirbyBridge.halfOutside side :=
  ⟨GlobalSelfPlumbing.outerMarkOutside
    (FiniteSingleCancellation.outerCoordinates (parameterCoordinates.symm (bandParameters side p))),by
    change ActualParentKirbyBridge.sideCondition side
      ((FiniteSingleCancellation.outerCoordinates (parameterCoordinates.symm (bandParameters side p))).1:ℂ)
    rw [original_base]
    have hp := p.1.property
    cases side
    · change 0≤(p.1.val:ℂ).re at hp
      change 0≤(3*(p.1.val:ℂ)).re
      simpa using mul_nonneg (by norm_num : (0:ℝ)≤3) hp
    · change (p.1.val:ℂ).re≤0 at hp
      change (3*(p.1.val:ℂ)).re≤0
      simpa using mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ)≤3) hp⟩

theorem sourceHalf_base (side : Bool) (p : Band side) :
    (((sourceHalf side p).val.1):ℂ)=3*(p.1.val:ℂ) := original_base (bandParameters side p)

def sourceArm (side : Bool) (p : Band side) : CutParentCross.Arm :=
  (ParentHalfOutsideCollar.halfCollarHomeomorph side).symm (sourceHalf side p)

theorem sourceArm_time (side : Bool) (p : Band side) : (sourceArm side p).2=1 := by
  have hb := ParentHalfOutsideCollar.halfCollarHomeomorph_base side
    (sourceArm side p).1.1 (sourceArm side p).1.2 (sourceArm side p).2
  change (((ParentHalfOutsideCollar.halfCollarHomeomorph side)
    ((ParentHalfOutsideCollar.halfCollarHomeomorph side).symm (sourceHalf side p))).val.1:ℂ)=_ at hb
  rw [Homeomorph.apply_symm_apply,sourceHalf_base] at hb
  have hn : ‖(3:ℂ)*(p.1.val:ℂ)‖=3 := by rw [norm_mul,Circle.norm_coe,mul_one]; norm_num
  apply Subtype.ext
  apply le_antisymm (sourceArm side p).2.property.2
  apply le_of_not_gt
  intro ht
  have h := (CutFoldBoundaryHomeomorph.time_lt_one_iff_radial_interior side
    ((sourceArm side p).1.1,(sourceArm side p).2)).mp ht
  have hh := ((CutFoldBoundaryHomeomorph.mem_interior_shiftedHalf_iff side _).mp h).1
  change ‖GlobalSelfPlumbing.center side+
    (1+((sourceArm side p).2:ℝ)*(ParentHalfOutsideCollar.roof side (sourceArm side p).1.1-1)) •
      ((sourceArm side p).1.1:ℂ)‖<3 at hh
  rw [←hb,hn] at hh
  exact (lt_irrefl 3) hh

theorem sourceArm_direction (side : Bool) (p : Band side) :
    (4:ℝ) • ((sourceArm side p).1.1:ℂ)=
      (‖3*(p.1.val:ℂ)-GlobalSelfPlumbing.center side‖⁻¹:ℝ) •
        (3*(p.1.val:ℂ)-GlobalSelfPlumbing.center side) := by
  change (4:ℝ) • ((((ParentHalfOutsideCollar.halfCollarHomeomorph side).symm (sourceHalf side p)).1.1):ℂ)=_
  rw [ParentHalfOutsideCollar.halfCollarHomeomorph_symm_base,sourceHalf_base,smul_smul]
  congr 1
  norm_num [GlobalSelfPlumbing.portRadius,div_eq_mul_inv]
  ring

theorem sourceArm_normal (side : Bool) (p : Band side) :
    ((sourceArm side p).1.2:ℂ)=(25/2:ℂ)*(p.2:ℂ) := by
  rw [sourceArm,ParentHalfOutsideCollar.halfCollarHomeomorph_symm_normal]
  exact original_normal (bandParameters side p)

/-- Explicit entire original band in the physical extended cross. -/
def sourceCrossBand (b side : Bool) (p : Band side) : ℂ × ℂ :=
  let z := (‖3*(p.1.val:ℂ)-GlobalSelfPlumbing.center side‖⁻¹:ℝ) •
    (3*(p.1.val:ℂ)-GlobalSelfPlumbing.center side)
  let w := (25/2:ℂ)*(p.2:ℂ)
  if side then KinkyPlumbing.signedSwap b (z,w) else (z,w)

theorem originalBand_cross_coordinates (b side : Bool) (p : Band side) :
    (CutParentCross.cutCrossHomeomorph b (originalBand b side p):KinkyPlumbing.Ambient)=
      sourceCrossBand b side p := by
  have he : originalBand b side p=ActualParentKirbyBridge.cutLower b
      ⟨side,ParentHalfOutsideCollar.halfCollarHomeomorph side (sourceArm side p)⟩ := by
    rw [sourceArm,Homeomorph.apply_symm_apply]
    rfl
  rw [he,CutParentCross.cutCrossHomeomorph_collar_coordinates,sourceArm_time]
  rw [show (1:ℝ)+3*((1:unitInterval):ℝ)=4 by norm_num]
  rw [sourceArm_direction,sourceArm_normal]
  rfl

theorem sourceCrossBand_gauge (b side : Bool) (p : Band side) :
    ClosedCrossBall.crossGauge GlobalSelfPlumbing.normalRadius 1 (sourceCrossBand b side p)=1 := by
  have hz : ‖(4:ℝ) • ((sourceArm side p).1.1:ℂ)‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp (sourceArm side p).1.1.property]
    norm_num [GlobalSelfPlumbing.portRadius]
  have hw := mem_closedBall_zero_iff.mp (sourceArm side p).1.2.property
  have he : sourceCrossBand b side p=
      if side then KinkyPlumbing.signedSwap b
        ((4:ℝ) • ((sourceArm side p).1.1:ℂ),((sourceArm side p).1.2:ℂ))
      else ((4:ℝ) • ((sourceArm side p).1.1:ℂ),((sourceArm side p).1.2:ℂ)) := by
    rw [sourceArm_direction,sourceArm_normal]
    rfl
  rw [he]
  cases side
  · exact ClosedCrossBall.crossGauge_outer_left (by norm_num) (by norm_num) _ hz hw
  · simp only [ite_true]
    rw [ClosedCrossBall.crossGauge_signedSwap]
    exact ClosedCrossBall.crossGauge_outer_left (by norm_num) (by norm_num) _ hz hw

/-- The original bands lie on the actual original cut-ball S3 boundary, with
an explicit formula on every normal disk point, including the rim. -/
theorem originalBallBand_coordinates (b side : Bool) (p : Band side) :
    (originalBallBand b side p:ClosedCrossBall.E4)=
      ‖ClosedCrossBall.coordinates (sourceCrossBand b side p)‖⁻¹ •
        ClosedCrossBall.coordinates (sourceCrossBand b side p) := by
  change ClosedCrossBall.radialMap GlobalSelfPlumbing.normalRadius 1
    (CutParentCross.cutCrossHomeomorph b (originalBand b side p))=_
  rw [originalBand_cross_coordinates]
  exact ClosedCrossBall.radialMap_boundary_formula _ _ _ (sourceCrossBand_gauge b side p)

theorem originalBallBand_sphere (b side : Bool) (p : Band side) :
    (originalBallBand b side p:ClosedCrossBall.E4)∈sphere (0:ClosedCrossBall.E4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change ‖ClosedCrossBall.radialMap GlobalSelfPlumbing.normalRadius 1
    (CutParentCross.cutCrossHomeomorph b (originalBand b side p))‖=1
  rw [ClosedCrossBall.norm_radialMap (by norm_num) (by norm_num),
    originalBand_cross_coordinates,sourceCrossBand_gauge]

/-- The exact already-constructed cut-ball comparison underlying F_b. This
is not a definition of the independent target or a new recognition claim. -/
def actualCutComparison (b : Bool) : StandardFoldComparison.Ball4 ≃ₜ StandardFoldComparison.Ball4 :=
  (StandardFoldComparison.actualBallExtension b).trans
    (CoreExplicitCancellation.cutBallHomeomorph b (by norm_num) (by norm_num)
      (SingleKinkCancellation.reference_margin b)).symm

def originalFootCoordinates (b : Bool) : ActualParentKirbyBridge.Cocore ≃ₜ
    StandardDottedComplement.radialBody (1/2) :=
  (CocoreStandardAttachment.normalized b).trans
    (CoreExplicitCancellation.footCoordinates b (by norm_num) (by norm_num)
      (SingleKinkCancellation.reference_margin b)).symm

/-- Noncanonical chosen ambient maps are used ONLY through their proved
whole-foot restrictions, never through invented coordinate formulas. -/
theorem actualCutComparison_feet (b side : Bool) (p : ActualParentKirbyBridge.Cocore) :
    actualCutComparison b (CutParentBall.ballCocore b side p)=
      StandardSliceCut.ballFeet (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
        side (originalFootCoordinates b p) := by
  let C := CoreExplicitCancellation.cutBallHomeomorph b (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)<1) (SingleKinkCancellation.reference_margin b)
  let T := CoreExplicitCancellation.footCoordinates b (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)<1) (SingleKinkCancellation.reference_margin b)
  have hc := CoreExplicitCancellation.cutBallHomeomorph_feet b
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (SingleKinkCancellation.reference_margin b) side (originalFootCoordinates b p)
  have hn : T (originalFootCoordinates b p)=CocoreStandardAttachment.normalized b p :=
    T.apply_symm_apply (CocoreStandardAttachment.normalized b p)
  change C (StandardSliceCut.ballFeet (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)<1) side (originalFootCoordinates b p))=
      StandardFoldComparison.standardFoot (ExplicitPeriodicTube.radius_pos b) side
        (T (originalFootCoordinates b p)) at hc
  rw [hn] at hc
  have hi := congrArg C.symm hc
  rw [C.symm_apply_apply] at hi
  change C.symm (StandardFoldComparison.actualBallExtension b
    (CutParentBall.ballCocore b side p))=StandardSliceCut.ballFeet
      (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1) side (originalFootCoordinates b p)
  rw [StandardFoldComparison.actualBallExtension_feet]
  exact hi.symm

/-- Actual original endpoint images under the SAME parentComparison. Both
complete normal disks are accounted for by the same full-foot homeomorphism. -/
theorem original_endpoint_parentComparison (b side upper : Bool) (v : Disk) :
    SingleKinkCancellation.parentComparison b (rawOriginal b (pole upper,v))=
      StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2)
        (StandardSliceCut.feet (1/2) side (originalFootCoordinates b (sourceEndCocore upper v))) := by
  have he : originalBallBand b side (bandEnd side upper v)=
      CutParentBall.ballCocore b side (sourceEndCocore upper v) :=
    congrArg (CutParentBall.homeomorph b) (originalBand_endpoint b side upper v)
  have hh := originalBallBand_parentComparison b side (bandEnd side upper v)
  rw [he] at hh
  change SingleKinkCancellation.parentComparison b (rawOriginal b (pole upper,v))=
    StandardSliceCut.ballFold (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1) (actualCutComparison b (CutParentBall.ballCocore b side (sourceEndCocore upper v))) at hh
  rw [actualCutComparison_feet,StandardSliceCut.ballFold_feet] at hh
  exact hh

end Poincare4D.ClaspRelativeCut
