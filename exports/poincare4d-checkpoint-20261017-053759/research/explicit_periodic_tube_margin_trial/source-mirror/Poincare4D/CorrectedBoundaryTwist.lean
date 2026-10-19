import Poincare4D.PuncturedNormalWinding
import Poincare4D.SolidTorusCoordinates
import Poincare4D.VariablePlumbingPushOff
import Poincare4D.NormalSectionConstruction

/-! The entire actual outer-circle normal section is the actual integer
product twist. Its section push-off has exactly that whole outer marking.
The winding below is relative to the fixed product coordinates; no preferred
longitude or relative-intersection invariant is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CorrectedBoundaryTwist
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingPushOff
open NormalSectionConstruction VariablePlumbingPushOff FiniteOuterTorusTwist

abbrev OuterCircle := sphere (0:Plane) 3

def outerSource (z : OuterCircle) : SourceDisk :=
  ⟨(z:Plane),mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp z.2).le⟩

theorem continuous_outerSource : Continuous outerSource :=
  continuous_subtype_val.subtype_mk _

def outerPhase (z : OuterCircle) : Circle :=
  ⟨(z:Plane)/3,by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖(z:Plane)/3‖=1
    rw [norm_div,mem_sphere_zero_iff_norm.mp z.2]
    norm_num⟩

theorem outerPhase_coe (z : OuterCircle) : (outerPhase z:Plane)=(z:Plane)/3 := rfl

theorem continuous_outerPhase : Continuous outerPhase :=
  (continuous_subtype_val.div_const (3:Plane)).subtype_mk _

def outerAngle (z : OuterCircle) : loopCircle := phaseCoordinate.symm (outerPhase z)

theorem continuous_outerAngle : Continuous outerAngle :=
  phaseCoordinate.symm.continuous.comp continuous_outerPhase

theorem outerPhase_eq_canonical (z : OuterCircle) :
    outerPhase z=phaseCoordinate (BoundaryTubeMarking.circleCoordinate z) := by
  apply Subtype.ext
  have h := BoundaryTubeMarking.circleCoordinate_symm_coe (BoundaryTubeMarking.circleCoordinate z)
  rw [Homeomorph.symm_apply_apply] at h
  change (z:Plane)=(3:ℝ) • (phaseCoordinate (BoundaryTubeMarking.circleCoordinate z):Plane) at h
  change (z:Plane)/3=(phaseCoordinate (BoundaryTubeMarking.circleCoordinate z):Plane)
  rw [h,Complex.real_smul]
  norm_num

theorem outerAngle_eq_canonical (z : OuterCircle) :
    outerAngle z=BoundaryTubeMarking.circleCoordinate z := by
  rw [outerAngle,outerPhase_eq_canonical,Homeomorph.symm_apply_apply]

def exponent (negative : Bool) : ℤ := if negative then 2 else -2

theorem twisted_square (negative : Bool) (c : Circle) :
    KinkyPlumbing.planeTwist (!negative) ((c:Plane)^2)=((c^(exponent negative):Circle):Plane) := by
  cases negative
  · change star ((c:Plane)^2)=((c^(-2:ℤ):Circle):Plane)
    rw [zpow_neg,Circle.coe_inv_eq_conj]
    simp
  · change (c:Plane)^2=((c^(2:ℤ):Circle):Plane)
    simp

/-- Every point of the entire actual source outer circle, for every normal
parameter, has the full normal value of the existing actual product twist. -/
theorem normalSection_outer_productTwist (negative : Bool) (w : NormalDisk) (z : OuterCircle) :
    normalSection negative w (outerSource z)=
      (productTwist normalRadius (by norm_num) (exponent negative) (outerAngle z,w)).2 := by
  apply Subtype.ext
  have hn : 2≤‖(outerSource z:Plane)‖ := by
    change 2≤‖(z:Plane)‖
    rw [mem_sphere_zero_iff_norm.mp z.2]
    norm_num
  rw [normalSection_outer_band negative w (outerSource z) hn,productTwist_normal]
  have hs : (z:Plane)^2/9=(outerPhase z:Plane)^2 := by
    rw [outerPhase_coe]
    ring
  change (w:Plane)*KinkyPlumbing.planeTwist (!negative) ((z:Plane)^2/9)=_
  rw [hs,twisted_square,outerAngle,Homeomorph.apply_symm_apply]
  exact mul_comm _ _

def markingCoordinates : OuterTorus≃ₜ(loopCircle×NormalDisk) :=
  BoundaryTubeMarking.circleCoordinate.prodCongr (Homeomorph.refl _)

def markingTwist (negative : Bool) : OuterTorus≃ₜOuterTorus :=
  markingCoordinates.trans
    ((productTwist normalRadius (by norm_num) (exponent negative)).trans markingCoordinates.symm)

theorem markingTwist_base (negative : Bool) (p : OuterTorus) :
    (markingTwist negative p).1=p.1 := by
  change BoundaryTubeMarking.circleCoordinate.symm
    ((productTwist normalRadius (by norm_num) (exponent negative)
      (BoundaryTubeMarking.circleCoordinate p.1,p.2)).1)=p.1
  rw [productTwist_phase]
  exact Homeomorph.symm_apply_apply _ _

theorem markingTwist_apply (negative : Bool) (z : OuterCircle) (w : NormalDisk) :
    markingTwist negative (z,w)=(z,normalSection negative w (outerSource z)) := by
  apply Prod.ext
  · exact markingTwist_base negative (z,w)
  · change (productTwist normalRadius (by norm_num) (exponent negative)
      (BoundaryTubeMarking.circleCoordinate z,w)).2=_
    rw [normalSection_outer_productTwist,outerAngle_eq_canonical]

theorem sectionPush_outerCircle_twist (negative : Bool) (w : NormalDisk) (z : OuterCircle) :
    sectionPush negative (normalSection negative w) (outerSource z)=
      outerMark negative (markingTwist negative (z,w)) := by
  rw [markingTwist_apply]
  exact sectionPush_outerCircle negative (normalSection negative w) z

/-- Equality of the entire outer solid-torus parameter maps, not just a
central longitude or the value of a winding number. -/
theorem whole_outer_marking (negative : Bool) :
    (fun p : OuterTorus => sectionPush negative (normalSection negative p.2) (outerSource p.1))=
      outerMark negative ∘ markingTwist negative :=
  funext (fun p => sectionPush_outerCircle_twist negative p.2 p.1)

def boundaryNormal (negative : Bool) (w : NormalDisk) : C(loopCircle,NormalDisk) :=
  (normalSection negative w).comp
    ⟨fun z => outerSource (BoundaryTubeMarking.circleCoordinate.symm z),
      continuous_outerSource.comp BoundaryTubeMarking.circleCoordinate.symm.continuous⟩

theorem boundaryNormal_productTwist (negative : Bool) (w : NormalDisk) (z : loopCircle) :
    boundaryNormal negative w z=
      (productTwist normalRadius (by norm_num) (exponent negative) (z,w)).2 := by
  change normalSection negative w
    (outerSource (BoundaryTubeMarking.circleCoordinate.symm z))=_
  rw [normalSection_outer_productTwist,outerAngle_eq_canonical,Homeomorph.apply_symm_apply]

theorem boundaryNormal_coe (negative : Bool) (w : NormalDisk) (z : loopCircle) :
    (boundaryNormal negative w z:Plane)=
      ((phaseCoordinate z)^(exponent negative):Circle)*(w:Plane) := by
  rw [boundaryNormal_productTwist,productTwist_normal]

def boundaryNormalPunctured (negative : Bool) (w : FramingInvariant.PuncturedDisk normalRadius) :
    C(loopCircle,FramingInvariant.PuncturedDisk normalRadius) where
  toFun z := ⟨boundaryNormal negative w.val z,by
    rw [boundaryNormal_coe]
    exact mul_ne_zero (Circle.coe_ne_zero _) w.property⟩
  continuous_toFun := (boundaryNormal negative w.val).continuous.subtype_mk _

theorem boundaryNormalPunctured_eq_rotatedNormal (negative : Bool)
    (w : FramingInvariant.PuncturedDisk normalRadius) :
    boundaryNormalPunctured negative w=
      FramingInvariant.rotatedNormal normalRadius (exponent negative) w := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  apply Subtype.ext
  exact boundaryNormal_coe negative w.val z

theorem boundaryNormalPunctured_zero (negative : Bool)
    (w : FramingInvariant.PuncturedDisk normalRadius) : boundaryNormalPunctured negative w 0=w := by
  rw [boundaryNormalPunctured_eq_rotatedNormal]
  exact FramingInvariant.rotatedNormal_zero _ _ _

def boundaryNormalLoop (negative : Bool) (w : FramingInvariant.PuncturedDisk normalRadius) : Path w w :=
  (FramingInvariant.baseCircleLoop.map (boundaryNormalPunctured negative w).continuous).cast
    (boundaryNormalPunctured_zero negative w).symm (boundaryNormalPunctured_zero negative w).symm

theorem boundaryNormalLoop_eq_rotation (negative : Bool)
    (w : FramingInvariant.PuncturedDisk normalRadius) :
    boundaryNormalLoop negative w=FramingInvariant.normalRotationLoop normalRadius (exponent negative) w := by
  apply Path.ext
  funext t
  change boundaryNormalPunctured negative w (FramingInvariant.baseCircleLoop t)=
    FramingInvariant.rotatedNormal normalRadius (exponent negative) w (FramingInvariant.baseCircleLoop t)
  rw [boundaryNormalPunctured_eq_rotatedNormal]

theorem boundaryNormalLoop_section (negative : Bool)
    (w : FramingInvariant.PuncturedDisk normalRadius) (t : unitInterval) :
    ((boundaryNormalLoop negative w t).val:Plane)=
      (normalSection negative w.val
        (outerSource (BoundaryTubeMarking.circleCoordinate.symm (FramingInvariant.baseCircleLoop t))):Plane) := rfl

/-- Winding of the actual boundary-section loop in the already fixed product
normal coordinate, for a positive initial normal parameter. -/
theorem normalWinding_boundaryNormalLoop (negative : Bool) (a : ℝ) (ha : 0<a)
    (har : a≤normalRadius) :
    FramingInvariant.normalWinding
      (boundaryNormalLoop negative (FramingInvariant.positivePoint normalRadius a ha har))=
      exponent negative := by
  rw [boundaryNormalLoop_eq_rotation]
  exact FramingInvariant.normalWinding_rotation normalRadius a ha har (exponent negative)

end Poincare4D.CorrectedBoundaryTwist
