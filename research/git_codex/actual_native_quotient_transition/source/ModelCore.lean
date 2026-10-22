import TransitionTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualNativeQuotientTransition
open ActualBoundaryTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist ActualNativeTwistFitting
open ActualWholePatchQuotient ActualPrescribedFramingConsumerSpec

def outLift : ℂ→L[ℝ]Four := Complex.reCLM.smulRight ClosedBoundaryTwistPatch.e2-
  Complex.imCLM.smulRight ClosedBoundaryTwistPatch.e1
def minusLift (q : Plane) : ℂ→L[ℝ]Four := (unshear q).comp
  ((reflect (aCoeff q) (bCoeff q) (dCoeff q) (lengthV q)).comp outLift)
def flipComplex : ℂ→L[ℝ]ℂ := -Complex.conjCLE.toContinuousLinearMap
def modelLift (sg : Bool) (q : Plane) : ℂ→L[ℝ]Four :=
  if sg then T.comp ((minusLift q).comp flipComplex) else minusLift q
@[simp] theorem flip_involution (z : ℂ) : flipComplex (flipComplex z)=z := by simp [flipComplex]
theorem flip_injective : Injective flipComplex := fun x y h=>by simpa using congrArg flipComplex h

theorem out_outLift (z : ℂ) : out (outLift z)=z := by
  change Complex.equivRealProdCLM.symm ((outLift z) 2,-(outLift z) 1)=z
  simp [outLift,ClosedBoundaryTwistPatch.e1,ClosedBoundaryTwistPatch.e2]
  exact Complex.equivRealProdCLM.symm_apply_apply z

theorem minus_right_inverse (q : Plane) (hv : 0≤q.2) (z : ℂ) : globalReading q (minusLift q z)=z := by
  change out (reflect _ _ _ _ (shear q (unshear q (reflect _ _ _ _ (outLift z)))))=z
  rw [unshear_inverse,reflect_involutive _ _ _ _ (lengthV_pos q) (pole_clearance q hv) (lengthV_sq q),out_outLift]

theorem model_right_inverse (sg : Bool) (q : Plane) (hv : 0≤q.2) (z : ℂ) :
    modelReading sg q (modelLift sg q z)=z := by
  cases sg
  · exact minus_right_inverse q hv z
  · change flipComplex (globalReading q (T (T (minusLift q (flipComplex z)))))=z
    rw [T_involution,minus_right_inverse q hv,flip_involution]

theorem model_kernel (sg : Bool) (q : Plane) (hv : 0≤q.2) :
    (modelReading sg q).ker=(fderiv ℝ (patch sg) q).range := by
  cases sg
  · exact globalReading_kernel q hv
  · ext w
    change flipComplex (globalReading q (T w))=0 ↔ w∈(fderiv ℝ Fplus q).range
    have hf : ∀ z : ℂ, flipComplex z=0 ↔ z=0 := fun z=>by
      constructor; intro hz; exact flip_injective (by simpa using hz); intro hz; simp [hz,flipComplex]
    rw [hf]
    change T w∈(globalReading q).ker ↔ _
    rw [globalReading_kernel q hv]
    simpa using (range_transport q (T w)).symm

theorem model_surjective (sg : Bool) (q : Plane) (hv : 0≤q.2) : Surjective (modelReading sg q) :=
  fun z=>⟨modelLift sg q z,model_right_inverse sg q hv z⟩

theorem modelLift_continuous (sg : Bool) : Continuous (fun q : rectangle=>modelLift sg q.val) := by
  cases sg
  all_goals apply continuous_iff_continuousAt.mpr
  all_goals intro q
  all_goals have hn := lengthV_pos q.val
  all_goals have hh := pole_clearance q.val q.property.2.1
  all_goals have ha := a_smooth.continuous.comp (continuous_subtype_val : Continuous (fun q : rectangle=>q.val))
  all_goals have hb := b_smooth.continuous.comp (continuous_subtype_val : Continuous (fun q : rectangle=>q.val))
  all_goals have hd := d_smooth.continuous.comp (continuous_subtype_val : Continuous (fun q : rectangle=>q.val))
  all_goals have hl := lengthV_continuous.comp (continuous_subtype_val : Continuous (fun q : rectangle=>q.val))
  all_goals have hu : ContinuousAt (fun p : rectangle=>ClosedBoundaryTwistPatch.uColumn p.val) q := ClosedBoundaryTwistPatch.uColumn_smooth.continuous.continuousAt.comp continuous_subtype_val.continuousAt
  all_goals unfold modelLift minusLift reflect unshear poleFunctional poleVector
  all_goals simp only [Bool.false_eq_true,↓reduceIte]
  all_goals fun_prop (disch := positivity)

/-- Explicit model frame covers the WHOLE closed rectangle, not a rational local chart. -/
theorem whole_model_frame : ∀ sg,
    Continuous (fun p : rectangle × ℂ=>modelLift sg p.1.val p.2) ∧
    (∀ q : rectangle, ∀ z, modelReading sg q.val (modelLift sg q.val z)=z) ∧
    (∀ q : rectangle, (modelReading sg q.val).ker=(fderiv ℝ (patch sg) q.val).range) := by
  intro sg
  exact ⟨((modelLift_continuous sg).comp continuous_fst).clm_apply continuous_snd,
    fun q z=>model_right_inverse sg q.val q.property.2.1 z,
    fun q=>model_kernel sg q.val q.property.2.1⟩
end Poincare4D.ActualNativeQuotientTransition
