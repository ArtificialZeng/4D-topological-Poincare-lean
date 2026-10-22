import FrequencyColumns
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualIntegerFrequencyQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch
theorem shear_zero (m : ℤ) (q : Plane) (w : Four) : shear m q w 0=w 0 := by
  change w 0-w 0*(uColumn m q 0-ActualWholePatchQuotient.e0 0)=w 0
  rw [u_zero]; norm_num [ActualWholePatchQuotient.e0]
theorem shear_inverse (m : ℤ) (q : Plane) (w : Four) : unshear m q (shear m q w)=w := by
  change shear m q w+(shear m q w) 0 • (uColumn m q-ActualWholePatchQuotient.e0)=w
  rw [shear_zero]
  change w-w 0 • (uColumn m q-ActualWholePatchQuotient.e0)+w 0 • (uColumn m q-ActualWholePatchQuotient.e0)=w
  module

theorem unshear_inverse (m : ℤ) (q : Plane) (w : Four) : shear m q (unshear m q w)=w := by
  have hz : unshear m q w 0=w 0 := by
    change w 0+w 0*(uColumn m q 0-ActualWholePatchQuotient.e0 0)=w 0
    rw [u_zero]; norm_num [ActualWholePatchQuotient.e0]
  change unshear m q w-(unshear m q w) 0 • (uColumn m q-ActualWholePatchQuotient.e0)=w
  rw [hz]
  change w+w 0 • (uColumn m q-ActualWholePatchQuotient.e0)-w 0 • (uColumn m q-ActualWholePatchQuotient.e0)=w
  module

theorem shear_injective (m : ℤ) (q : Plane) : Injective (shear m q) := by
  intro w z h
  simpa only [shear_inverse] using congrArg (unshear m q) h

theorem shear_surjective (m : ℤ) (q : Plane) : Surjective (shear m q) := fun w=>⟨unshear m q w,unshear_inverse m q w⟩
theorem shear_u (m : ℤ) (q : Plane) : shear m q (uColumn m q)=ActualWholePatchQuotient.e0 := by
  change uColumn m q-uColumn m q 0 • (uColumn m q-ActualWholePatchQuotient.e0)=ActualWholePatchQuotient.e0
  rw [u_zero,one_smul]
  module
theorem shear_v (m : ℤ) (q : Plane) : shear m q (vColumn m q)=vColumn m q := by
  change vColumn m q-vColumn m q 0 • (uColumn m q-ActualWholePatchQuotient.e0)=vColumn m q
  rw [v_zero,zero_smul,sub_zero]

def multiFullMap (m : ℤ) (q : Plane) : Four→L[ℝ]Four := (normalReflect m q).comp (shear m q)

theorem normalReflect_involutive (m : ℤ) (q : Plane) (hv : 0≤q.2) : Involutive (normalReflect m q) :=
  ActualWholePatchQuotient.reflect_involutive _ _ _ _ (lengthV_pos m q)
    (pole_clearance m q hv) (lengthV_sq m q)

theorem multiFullMap_injective (m : ℤ) (q : Plane) (hv : 0≤q.2) : Injective (multiFullMap m q) :=
  (normalReflect_involutive m q hv).injective.comp (shear_injective m q)

theorem multiFullMap_zero (m : ℤ) (q : Plane) (w : Four) : multiFullMap m q w 0=w 0 := by
  change ActualWholePatchQuotient.reflect _ _ _ _ (shear m q w) 0=w 0
  rw [ActualWholePatchQuotient.reflect_zero,shear_zero]

theorem multiFullMap_u (m : ℤ) (q : Plane) : multiFullMap m q (uColumn m q)=ActualWholePatchQuotient.e0 := by
  change ActualWholePatchQuotient.reflect _ _ _ _ (shear m q (uColumn m q))=_
  rw [shear_u,ActualWholePatchQuotient.reflect_e0]

theorem multiFullMap_v (m : ℤ) (q : Plane) (hv : 0≤q.2) :
    multiFullMap m q (vColumn m q)= -lengthV m q • ClosedBoundaryTwistPatch.e3 := by
  change ActualWholePatchQuotient.reflect _ _ _ _ (shear m q (vColumn m q))=_
  rw [shear_v,v_vector]
  exact ActualWholePatchQuotient.reflect_vertical _ _ _ _ (lengthV_pos m q)
    (pole_clearance m q hv) (lengthV_sq m q)

theorem out_outLift (z : ℂ) : ActualWholePatchQuotient.out (outLift z)=z := by
  change Complex.equivRealProdCLM.symm (z.re,- -z.im)=z
  rw [neg_neg]
  exact Complex.equivRealProdCLM.symm_apply_apply z

theorem multi_right_inverse (m : ℤ) (q : Plane) (hv : 0≤q.2) :
    (multiReading m q).comp (multiRightInverse m q)=ContinuousLinearMap.id ℝ ℂ := by
  ext z
  change ActualWholePatchQuotient.out (normalReflect m q (shear m q
    (unshear m q (normalReflect m q (outLift z)))))=z
  rw [unshear_inverse,normalReflect_involutive m q hv]
  exact out_outLift z

theorem multiReading_kernel (m : ℤ) (q : Plane) (hv : 0≤q.2) :
    (multiReading m q).ker=(fderiv ℝ (multiPatch m) q).range := by
  ext w
  constructor
  · intro hw
    have hz : multiFullMap m q w 1=0 ∧ multiFullMap m q w 2=0 :=
      (ActualWholePatchQuotient.out_zero_iff _).mp hw
    refine ⟨(w 0,-(multiFullMap m q w) 3/lengthV m q),?_⟩
    apply multiFullMap_injective m q hv
    change multiFullMap m q (fderiv ℝ (multiPatch m) q (w 0,-(multiFullMap m q w) 3/lengthV m q))=multiFullMap m q w
    rw [column_decomposition,map_add,map_smul,map_smul,multiFullMap_u,multiFullMap_v m q hv]
    ext i;fin_cases i
    · simp [ActualWholePatchQuotient.e0,ClosedBoundaryTwistPatch.e3,multiFullMap_zero]
    · simp [ActualWholePatchQuotient.e0,ClosedBoundaryTwistPatch.e3,hz.1]
    · simp [ActualWholePatchQuotient.e0,ClosedBoundaryTwistPatch.e3,hz.2]
    · simp [ActualWholePatchQuotient.e0,ClosedBoundaryTwistPatch.e3,smul_eq_mul]
      field_simp [(lengthV_pos m q).ne']
  · rintro ⟨z,rfl⟩
    change ActualWholePatchQuotient.out (multiFullMap m q (fderiv ℝ (multiPatch m) q z))=0
    rw [column_decomposition,map_add,map_smul,map_smul,multiFullMap_u,multiFullMap_v m q hv]
    apply (ActualWholePatchQuotient.out_zero_iff _).mpr
    simp [ActualWholePatchQuotient.e0,ClosedBoundaryTwistPatch.e3]
end Poincare4D.ActualIntegerFrequencyQuotient
