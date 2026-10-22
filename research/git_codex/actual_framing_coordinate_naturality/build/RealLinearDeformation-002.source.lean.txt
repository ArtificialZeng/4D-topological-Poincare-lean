import RealLinearNormalForm
import ConjugateWinding

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace unitInterval
open scoped Classical
namespace Poincare4D.ActualFramingCoordinateNaturality
open ActualIntegerFramingObstruction ActualWindingTwistAdditivity

def normalizedSecond (A : ℂ ≃L[ℝ] ℂ) : ℂ := A Complex.I/A 1

def canonicalSecond (A : ℂ ≃L[ℝ] ℂ) : ℂ :=
  if 0<(normalizedSecond A).im then Complex.I else -Complex.I

def deformingColumn (A : ℂ ≃L[ℝ] ℂ) (t : I) : ℂ :=
  (1-(t : ℝ)) • normalizedSecond A+(t : ℝ) • canonicalSecond A

theorem deformingColumn_continuous (A : ℂ ≃L[ℝ] ℂ) : Continuous (deformingColumn A) :=
  ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)

theorem deformingColumn_im_ne_zero (A : ℂ ≃L[ℝ] ℂ) (t : I) :
    (deformingColumn A t).im≠0 := by
  have hn : (normalizedSecond A).im≠0 := normalized_imag_ne_zero A
  by_cases hv : 0<(normalizedSecond A).im
  · have hpos : 0<(1-(t : ℝ))*(normalizedSecond A).im+(t : ℝ) := by
      by_cases ht : (t : ℝ)=1
      · simp [ht]
      · have hlt : (t : ℝ)<1 := lt_of_le_of_ne t.property.2 ht
        exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hv) t.property.1
    have he : (deformingColumn A t).im=(1-(t : ℝ))*(normalizedSecond A).im+(t : ℝ) := by
      simp [deformingColumn,canonicalSecond,hv]
    rw [he]
    exact ne_of_gt hpos
  · have hvn : (normalizedSecond A).im<0 := (lt_or_gt_of_ne hn).resolve_right hv
    have hneg : (1-(t : ℝ))*(normalizedSecond A).im-(t : ℝ)<0 := by
      by_cases ht : (t : ℝ)=1
      · simp [ht]
      · have hlt : (t : ℝ)<1 := lt_of_le_of_ne t.property.2 ht
        have hm := mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hvn
        linarith [t.property.1]
    have he : (deformingColumn A t).im=(1-(t : ℝ))*(normalizedSecond A).im-(t : ℝ) := by
      simp [deformingColumn,canonicalSecond,hv,sub_eq_add_neg]
    rw [he]
    exact ne_of_lt hneg

/-- Every intermediate real plane is genuinely nonsingular. -/
theorem skew_plane_ne_zero (v z : ℂ) (hv : v.im≠0) (hz : z≠0) :
    (z.re : ℂ)+v*(z.im : ℂ)≠0 := by
  intro he
  have him : v.im*z.im=0 := by
    simpa using congrArg Complex.im he
  have hzim : z.im=0 := (mul_eq_zero.mp him).resolve_left hv
  have hzre : z.re=0 := by
    have hre := congrArg Complex.re he
    simpa [hzim] using hre
  apply hz
  exact Complex.ext hzre hzim

def deformedValue (A : ℂ ≃L[ℝ] ℂ) (t : I) (z : ℂ) : ℂ :=
  A 1*((z.re : ℂ)+deformingColumn A t*(z.im : ℂ))

theorem deformedValue_ne_zero (A : ℂ ≃L[ℝ] ℂ) (t : I) (z : ℂ) (hz : z≠0) :
    deformedValue A t z≠0 :=
  mul_ne_zero (first_column_ne_zero A) (skew_plane_ne_zero _ _ (deformingColumn_im_ne_zero A t) hz)

def orientationLoop (A : ℂ ≃L[ℝ] ℂ) (c : C(Circle,Punctured)) : C(Circle,Punctured) :=
  if 0<(normalizedSecond A).im then c else conjugateLoop c

def firstColumnLoop (A : ℂ ≃L[ℝ] ℂ) : C(Circle,Punctured) :=
  ContinuousMap.const Circle ⟨A 1,first_column_ne_zero A⟩

/-- Explicit real-linear deformation internally constructs the actual free
homotopy. Its nonzero condition follows from the signed imaginary component
throughout [0,1], never from a supplied successful GL deformation. -/
def realLinearLoopHomotopy (A : ℂ ≃L[ℝ] ℂ) (c : C(Circle,Punctured)) :
    (linearLoop A c).Homotopy (loopProduct (firstColumnLoop A) (orientationLoop A c)) where
  toFun p:=⟨deformedValue A p.1 (c p.2).val,deformedValue_ne_zero A p.1 _ (c p.2).property⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    have hz : Continuous (fun p : I × Circle=>(c p.2).val) :=
      continuous_subtype_val.comp (c.continuous.comp continuous_snd)
    have hv : Continuous (fun p : I × Circle=>deformingColumn A p.1) :=
      (deformingColumn_continuous A).comp continuous_fst
    exact continuous_const.mul ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp hz)).add
      (hv.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hz))))
  map_zero_left:=by
    intro u
    apply Subtype.ext
    simpa [deformedValue,deformingColumn,normalizedSecond,linearLoop] using (real_linear_normal_form A (c u).val).symm
  map_one_left:=by
    intro u
    apply Subtype.ext
    by_cases hv : 0<(normalizedSecond A).im
    · have hz : (((c u).val.re : ℂ)+Complex.I*((c u).val.im : ℂ))=(c u).val := by
        apply Complex.ext <;> simp
      simpa [deformedValue,deformingColumn,canonicalSecond,orientationLoop,firstColumnLoop,
        loopProduct,hv] using congrArg (fun z : ℂ=>A 1*z) hz
    · have hz : (((c u).val.re : ℂ)+(-Complex.I)*((c u).val.im : ℂ))=
          (starRingEnd ℂ) (c u).val := by
        apply Complex.ext <;> simp
      simpa [deformedValue,deformingColumn,canonicalSecond,orientationLoop,firstColumnLoop,
        loopProduct,conjugateLoop,hv] using congrArg (fun z : ℂ=>A 1*z) hz

end Poincare4D.ActualFramingCoordinateNaturality
#print axioms Poincare4D.ActualFramingCoordinateNaturality.realLinearLoopHomotopy
