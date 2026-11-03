import TwoCoreRelativeReadTarget
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RadialHomotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace ContinuousMap
open scoped Topology Classical

namespace Poincare4D.ActualOriginalTwoCoreRelativeRead
open DifferentialGeometry.Topology

/-- The SAME closed source disk with only its actual centre removed. -/
def sourcePuncturedDisk : Set (ClosedCell 2) := {u | u.val ≠ 0}

theorem sourcePuncturedDisk_norm_pos (x : sourcePuncturedDisk) :
    0 < ‖x.val.val‖ := norm_pos_iff.mpr x.property

/-- Literal boundary inclusion, preserving the actual source vector. -/
def boundaryIntoPunctured : C(sourceBoundary,sourcePuncturedDisk) where
  toFun x := ⟨x.val,by
    intro hx
    have hn : ‖x.val.val‖=1 := x.property
    rw [hx,norm_zero] at hn
    norm_num at hn⟩
  continuous_toFun := by fun_prop

theorem boundaryIntoPunctured_val (x : sourceBoundary) :
    (boundaryIntoPunctured x).val.val=x.val.val := rfl

private theorem normalized_norm (x : sourcePuncturedDisk) :
    ‖‖x.val.val‖⁻¹ • x.val.val‖=1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sourcePuncturedDisk_norm_pos x)),
    inv_mul_cancel₀ (ne_of_gt (sourcePuncturedDisk_norm_pos x))]

/-- Actual radial normalization into the SAME norm-one source boundary. -/
def puncturedClosedDiskNormalize : C(sourcePuncturedDisk,sourceBoundary) where
  toFun x := ⟨⟨‖x.val.val‖⁻¹ • x.val.val,(normalized_norm x).le⟩,normalized_norm x⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hv : Continuous (fun x : sourcePuncturedDisk=>x.val.val) := by fun_prop
    exact (hv.norm.inv₀ (fun x=>ne_of_gt (sourcePuncturedDisk_norm_pos x))).smul hv

theorem puncturedClosedDiskNormalize_val (x : sourcePuncturedDisk) :
    (puncturedClosedDiskNormalize x).val.val=‖x.val.val‖⁻¹ • x.val.val := rfl

theorem puncturedClosedDiskNormalize_boundary (x : sourceBoundary) :
    puncturedClosedDiskNormalize (boundaryIntoPunctured x)=x := by
  apply Subtype.ext
  apply Subtype.ext
  change ‖x.val.val‖⁻¹ • x.val.val=x.val.val
  rw [show ‖x.val.val‖=1 from x.property,inv_one,one_smul]

private def radialScale (t : unitInterval) (x : sourcePuncturedDisk) : ℝ :=
  (1-t.val)*‖x.val.val‖⁻¹+t.val

private theorem radialScale_pos (t : unitInterval) (x : sourcePuncturedDisk) :
    0<radialScale t x := by
  have hr := inv_pos.mpr (sourcePuncturedDisk_norm_pos x)
  have ht0 := t.property.1
  have ht1 := t.property.2
  unfold radialScale
  by_cases ht : t.val=1
  · simp only [ht,sub_self,zero_mul,zero_add]
    norm_num
  · have hlt : t.val<1 := lt_of_le_of_ne ht1 ht
    have hprod := mul_pos (sub_pos.mpr hlt) hr
    linarith

private theorem radialScale_mul_norm (t : unitInterval) (x : sourcePuncturedDisk) :
    radialScale t x*‖x.val.val‖=(1-t.val)+t.val*‖x.val.val‖ := by
  unfold radialScale
  rw [add_mul,mul_assoc,inv_mul_cancel₀ (ne_of_gt (sourcePuncturedDisk_norm_pos x)),mul_one]

private theorem interpolation_norm (t : unitInterval) (x : sourcePuncturedDisk) :
    ‖radialScale t x • x.val.val‖=(1-t.val)+t.val*‖x.val.val‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (radialScale_pos t x),radialScale_mul_norm]

/-- Positive radii remain at most one throughout the actual CLOSED-disk homotopy. -/
theorem radialInterpolation_radius (t : unitInterval) (x : sourcePuncturedDisk) :
    0<(1-t.val)+t.val*‖x.val.val‖ ∧ (1-t.val)+t.val*‖x.val.val‖≤1 := by
  constructor
  · rw [←radialScale_mul_norm]
    exact mul_pos (radialScale_pos t x) (sourcePuncturedDisk_norm_pos x)
  · have hx : ‖x.val.val‖≤1 := x.val.property
    nlinarith [mul_le_mul_of_nonneg_left hx t.property.1]

/-- Full continuous radial homotopy in the SAME punctured closed disk. -/
def puncturedClosedDiskRadialHomotopy :
    (boundaryIntoPunctured.comp puncturedClosedDiskNormalize).Homotopy
      (ContinuousMap.id sourcePuncturedDisk) where
  toFun p := ⟨⟨radialScale p.1 p.2 • p.2.val.val,by
    rw [interpolation_norm]
    exact (radialInterpolation_radius p.1 p.2).2⟩,by
    change radialScale p.1 p.2 • p.2.val.val≠0
    exact smul_ne_zero (ne_of_gt (radialScale_pos p.1 p.2)) p.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hv : Continuous (fun p : unitInterval × sourcePuncturedDisk=>p.2.val.val) := by fun_prop
    have ht : Continuous (fun p : unitInterval × sourcePuncturedDisk=>p.1.val) := by fun_prop
    exact (((continuous_const.sub ht).mul
      (hv.norm.inv₀ (fun p=>ne_of_gt (sourcePuncturedDisk_norm_pos p.2)))).add ht).smul hv
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    change radialScale 0 x • x.val.val=‖x.val.val‖⁻¹ • x.val.val
    simp [radialScale]
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    change radialScale 1 x • x.val.val=x.val.val
    simp [radialScale]

theorem puncturedClosedDiskRadialHomotopy_val (t : unitInterval) (x : sourcePuncturedDisk) :
    (puncturedClosedDiskRadialHomotopy (t,x)).val.val=
      ((1-t.val)*‖x.val.val‖⁻¹+t.val) • x.val.val := rfl

theorem puncturedClosedDiskRadialHomotopy_boundary_fixed
    (t : unitInterval) (x : sourceBoundary) :
    puncturedClosedDiskRadialHomotopy (t,boundaryIntoPunctured x)=boundaryIntoPunctured x := by
  apply Subtype.ext
  apply Subtype.ext
  change radialScale t (boundaryIntoPunctured x) • x.val.val=x.val.val
  simp only [radialScale,boundaryIntoPunctured_val,show ‖x.val.val‖=1 from x.property,inv_one,mul_one]
  rw [sub_add_cancel,one_smul]

/-- Actual boundary inclusion and radial normalization are inverse up to
homotopies that never leave the punctured CLOSED source disk. -/
def puncturedClosedDiskBoundaryHomotopyEquiv : sourceBoundary ≃ₕ sourcePuncturedDisk where
  toFun := boundaryIntoPunctured
  invFun := puncturedClosedDiskNormalize
  left_inv := by
    have heq : puncturedClosedDiskNormalize.comp boundaryIntoPunctured=
        ContinuousMap.id sourceBoundary := by
      apply ContinuousMap.ext
      intro x
      exact puncturedClosedDiskNormalize_boundary x
    rw [heq]
  right_inv := ⟨puncturedClosedDiskRadialHomotopy⟩

theorem puncturedClosedDiskBoundaryHomotopyEquiv_toFun :
    puncturedClosedDiskBoundaryHomotopyEquiv.toFun=boundaryIntoPunctured := rfl

end Poincare4D.ActualOriginalTwoCoreRelativeRead

#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourcePuncturedDisk
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourcePuncturedDisk_norm_pos
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.boundaryIntoPunctured
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.boundaryIntoPunctured_val
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskNormalize
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskNormalize_val
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskNormalize_boundary
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.radialInterpolation_radius
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskRadialHomotopy
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskRadialHomotopy_val
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskRadialHomotopy_boundary_fixed
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskBoundaryHomotopyEquiv
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskBoundaryHomotopyEquiv_toFun
