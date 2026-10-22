import FrequencyHouseholder
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualIntegerFrequencyQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch

theorem multiReading_surjective (m : ℤ) (q : Plane) (hv : 0≤q.2) : Surjective (multiReading m q) := by
  intro z
  refine ⟨multiRightInverse m q z,?_⟩
  exact DFunLike.congr_fun (multi_right_inverse m q hv) z

def multiQuotientReading (m : ℤ) (q : Plane) (hv : 0≤q.2) : MultiQ m q→L[ℝ]ℂ :=
  (fderiv ℝ (multiPatch m) q).range.liftQL (multiReading m q) (le_of_eq (multiReading_kernel m q hv).symm)

theorem multiQuotientReading_bijective (m : ℤ) (q : Plane) (hv : 0≤q.2) :
    Bijective (multiQuotientReading m q hv) := by
  constructor
  · apply (multiQuotientReading m q hv).toLinearMap.ker_eq_bot.mp
    ext x
    refine Submodule.Quotient.induction_on _ x ?_
    intro w
    change multiReading m q w=0 ↔ (Submodule.Quotient.mk w : MultiQ m q)=0
    rw [Submodule.Quotient.mk_eq_zero,←multiReading_kernel m q hv]
    rfl
  · intro z
    obtain ⟨w,hw⟩ := multiReading_surjective m q hv z
    exact ⟨Submodule.Quotient.mk w,hw⟩

def multiQuotientEquiv (m : ℤ) (q : Plane) (hv : 0≤q.2) : MultiQ m q≃L[ℝ]ℂ := by
  letI : IsClosed ((fderiv ℝ (multiPatch m) q).range : Set Four) :=
    (fderiv ℝ (multiPatch m) q).range.closed_of_finiteDimensional
  exact (LinearEquiv.ofBijective (multiQuotientReading m q hv).toLinearMap
    (multiQuotientReading_bijective m q hv)).toContinuousLinearEquiv

@[simp] theorem multiQuotientEquiv_mk (m : ℤ) (q : Plane) (hv : 0≤q.2) (w : Four) :
    multiQuotientEquiv m q hv (Submodule.Quotient.mk w)=multiReading m q w := rfl

theorem multiReading_continuous (m : ℤ) : ContinuousOn (multiReading m) rectangle := by
  intro q hq
  have hn := lengthV_pos m q
  have hh := pole_clearance m q hq.2.1
  have ha : ContinuousAt (aCoeff m) q := (a_smooth m).continuous.continuousAt
  have hb : ContinuousAt (bCoeff m) q := (b_smooth m).continuous.continuousAt
  have hd : ContinuousAt (dCoeff m) q := (d_smooth m).continuous.continuousAt
  have hl : ContinuousAt (lengthV m) q := (lengthV_continuous m).continuousAt
  have hu : ContinuousAt (uColumn m) q := (uColumn_smooth m).continuous.continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold multiReading normalReflect shear ActualWholePatchQuotient.reflect
    ActualWholePatchQuotient.poleFunctional ActualWholePatchQuotient.poleVector
  fun_prop (disch := positivity)

theorem multiRightInverse_continuous (m : ℤ) : ContinuousOn (multiRightInverse m) rectangle := by
  intro q hq
  have hn := lengthV_pos m q
  have hh := pole_clearance m q hq.2.1
  have ha : ContinuousAt (aCoeff m) q := (a_smooth m).continuous.continuousAt
  have hb : ContinuousAt (bCoeff m) q := (b_smooth m).continuous.continuousAt
  have hd : ContinuousAt (dCoeff m) q := (d_smooth m).continuous.continuousAt
  have hl : ContinuousAt (lengthV m) q := (lengthV_continuous m).continuousAt
  have hu : ContinuousAt (uColumn m) q := (uColumn_smooth m).continuous.continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold multiRightInverse normalReflect unshear ActualWholePatchQuotient.reflect
    ActualWholePatchQuotient.poleFunctional ActualWholePatchQuotient.poleVector
  fun_prop (disch := positivity)

theorem integerFrequencyQuotientTarget_holds : integerFrequencyQuotientTarget := by
  intro m
  refine ⟨?_,multiReading_continuous m,multiRightInverse_continuous m⟩
  intro q hq
  exact ⟨lengthV_pos m q,pole_clearance m q hq.2.1,multiReading_kernel m q hq.2.1,
    multi_right_inverse m q hq.2.1,multiQuotientEquiv m q hq.2.1,multiQuotientEquiv_mk m q hq.2.1⟩
end Poincare4D.ActualIntegerFrequencyQuotient
