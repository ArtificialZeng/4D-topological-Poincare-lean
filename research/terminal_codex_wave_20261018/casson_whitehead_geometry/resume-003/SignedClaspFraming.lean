import SignedClaspConsumer
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual local tangent/normal formulas of the complete geometric tube.
The determinant is computed for derivatives, not for arbitrary vectors named
a frame. The integer correction in SignedClaspConsumer is still a candidate:
this file does not equate a normal-index or crossing calculation with a
geometric linking number.
-/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.IndependentSignedClasp
open Set Metric Topology

def signedUnit (negative : Bool) : ℝ := if negative then -1 else 1

theorem crossingHeight_eq (negative : Bool) (x y : ℝ) :
    crossingHeight negative x y=signedUnit negative*x*y := by
  cases negative <;> simp [crossingHeight,signedUnit]

/-- Lift of the longitude to a real angle, followed by the two ACTUAL
components of the complex normal coordinate in the sphere face. -/
def cylindricalLift (negative : Bool) (t u v : ℝ) : ℝ × ℝ × ℝ :=
  (3*Real.pi/2*(1+u)*Real.cos t,
    1/2+(1+u)*Real.sin t/8,
    (signedUnit negative*(1+u)^2*Real.cos t*Real.sin t+v)/8)

theorem cylindricalLift_smooth (negative : Bool) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => cylindricalLift negative p.1 p.2.1 p.2.2) := by
  unfold cylindricalLift
  fun_prop

theorem cylindricalLift_longitude (negative : Bool) (t : ℝ) (w : Disk) :
    tubeLongitude (Circle.exp t,w)=
      Circle.exp (cylindricalLift negative t (w:ℂ).re (w:ℂ).im).1 := by
  unfold tubeLongitude
  apply congrArg Circle.exp
  simp [base,radial,cylindricalLift,Circle.coe_exp,
    Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring

theorem cylindricalLift_normal (negative : Bool) (t : ℝ) (w : Disk) :
    tubeNormal negative (Circle.exp t,w)=
      ⟨(cylindricalLift negative t (w:ℂ).re (w:ℂ).im).2.1,
       (cylindricalLift negative t (w:ℂ).re (w:ℂ).im).2.2⟩ := by
  apply Complex.ext <;>
    simp [tubeNormal,base,radial,cylindricalLift,crossingHeight_eq,Circle.coe_exp,
      Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring

def tangent (negative : Bool) (q : Circle) : ℝ × ℝ × ℝ :=
  (-(3*Real.pi/2)*(q:ℂ).im,(q:ℂ).re/8,
    signedUnit negative*((q:ℂ).re^2-(q:ℂ).im^2)/8)

def radialNormal (negative : Bool) (q : Circle) : ℝ × ℝ × ℝ :=
  (3*Real.pi/2*(q:ℂ).re,(q:ℂ).im/8,
    signedUnit negative*(q:ℂ).re*(q:ℂ).im/4)

def verticalNormal : ℝ × ℝ × ℝ := (0,0,1/8)

theorem tangent_is_derivative (negative : Bool) (t : ℝ) :
    HasDerivAt (fun s => cylindricalLift negative s 0 0)
      (tangent negative (Circle.exp t)) t := by
  have hα := (Real.hasDerivAt_cos t).const_mul (3*Real.pi/2)
  have ha := ((Real.hasDerivAt_sin t).div_const 8).const_add (1/2)
  have hh := (((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).const_mul
    (signedUnit negative)).div_const 8
  convert hα.prodMk (ha.prodMk hh) using 1
  · funext s
    simp [cylindricalLift,mul_assoc]
  · dsimp [tangent]
    have hre : (Circle.exp t:ℂ).re=Real.cos t := by
      simp [Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    have him : (Circle.exp t:ℂ).im=Real.sin t := by
      simp [Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only [Circle.coe_exp] at hre him
    rw [hre,him]
    ext <;> ring

theorem radialNormal_is_derivative (negative : Bool) (t : ℝ) :
    HasDerivAt (fun u => cylindricalLift negative t u 0)
      (radialNormal negative (Circle.exp t)) 0 := by
  have hr := (hasDerivAt_id (0:ℝ)).const_add 1
  have hα := (hr.const_mul (3*Real.pi/2)).mul_const (Real.cos t)
  have ha := ((hr.mul_const (Real.sin t)).div_const 8).const_add (1/2)
  have hh := ((((hr.pow 2).const_mul (signedUnit negative)).mul_const (Real.cos t)).mul_const
    (Real.sin t)).div_const 8
  convert hα.prodMk (ha.prodMk hh) using 1
  · funext u
    simp [cylindricalLift]
  · simp [radialNormal,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    ring

theorem verticalNormal_is_derivative (negative : Bool) (t : ℝ) :
    HasDerivAt (fun v => cylindricalLift negative t 0 v) verticalNormal 0 := by
  have hα := hasDerivAt_const (0:ℝ) (3*Real.pi/2*Real.cos t)
  have ha := hasDerivAt_const (0:ℝ) (1/2+Real.sin t/8)
  have hh := ((hasDerivAt_id (0:ℝ)).const_add
    (signedUnit negative*Real.cos t*Real.sin t)).div_const 8
  convert hα.prodMk (ha.prodMk hh) using 1 <;> simp [cylindricalLift,verticalNormal]

def framingMatrix (negative : Bool) (q : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![(tangent negative q).1,(radialNormal negative q).1,verticalNormal.1],
    ![(tangent negative q).2.1,(radialNormal negative q).2.1,verticalNormal.2.1],
    ![(tangent negative q).2.2,(radialNormal negative q).2.2,verticalNormal.2.2]]

/-- Both actual normal-disk directions are transverse to the tangent;
the determinant is nonzero uniformly around the entire original circle. -/
theorem framingMatrix_det (negative : Bool) (q : Circle) :
    (framingMatrix negative q).det= -(3*Real.pi/128) := by
  calc
    _ = -(3*Real.pi/128)*((q:ℂ).re^2+(q:ℂ).im^2) := by
      have h02 : framingMatrix negative q 0 2=0 := rfl
      have h12 : framingMatrix negative q 1 2=0 := rfl
      have h22 : framingMatrix negative q 2 2=1/8 := rfl
      simp only [Matrix.det_fin_three,h02,h12,h22,mul_zero,zero_mul,sub_zero,add_zero]
      change (-(3*Real.pi/2)*(q:ℂ).im)*((q:ℂ).im/8)*(1/8)-
        (3*Real.pi/2*(q:ℂ).re)*((q:ℂ).re/8)*(1/8)=_
      ring
    _ = _ := by rw [circle_equation,mul_one]

theorem framingMatrix_det_ne_zero (negative : Bool) (q : Circle) :
    (framingMatrix negative q).det ≠ 0 := by
  rw [framingMatrix_det]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (by norm_num))

/-- The reflected vertical parameter used in orientedTube is an ACTUAL
derivative, opposite to the raw tube's second normal vector. -/
theorem orientedVerticalNormal_is_derivative (negative : Bool) (t : ℝ) :
    HasDerivAt (fun v => cylindricalLift negative t 0 (-v)) (-verticalNormal) 0 := by
  have hα := hasDerivAt_const (0:ℝ) (3*Real.pi/2*Real.cos t)
  have ha := hasDerivAt_const (0:ℝ) (1/2+Real.sin t/8)
  have hh := (((hasDerivAt_const (0:ℝ)
    (signedUnit negative*Real.cos t*Real.sin t)).sub (hasDerivAt_id (0:ℝ))).div_const 8)
  convert hα.prodMk (ha.prodMk hh) using 1 <;> simp [cylindricalLift,verticalNormal,sub_eq_add_neg]
  norm_num

def orientedFramingMatrix (negative : Bool) (q : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  framingMatrix negative q * Matrix.diagonal ![1,1,-1]

theorem orientedFramingMatrix_det (negative : Bool) (q : Circle) :
    (orientedFramingMatrix negative q).det=3*Real.pi/128 := by
  simp [orientedFramingMatrix,Matrix.det_mul,framingMatrix_det,Matrix.det_diagonal,Fin.prod_univ_three]

theorem orientedFramingMatrix_det_pos (negative : Bool) (q : Circle) :
    0<(orientedFramingMatrix negative q).det := by
  rw [orientedFramingMatrix_det]
  positivity

theorem normal_sign_mirror (q : Circle) : normal true q=star (normal false q) := by
  apply Complex.ext <;> simp [normal,crossingHeight]
  ring

/-- The two signs are related by conjugating the ACTUAL second complex
coordinate; the first complex coordinate is unchanged. -/
theorem value_sign_mirror (q : Circle) :
    value true q=((value false q).1,star (value false q).2) := by
  dsimp [value]
  rw [normal_sign_mirror]
  simp [StandardKirbyReference.height]

theorem tubeNormal_sign_mirror (q : Circle) (w : Disk) :
    tubeNormal true (q,mirrorDisk w)=star (tubeNormal false (q,w)) := by
  apply Complex.ext <;> simp [tubeNormal,base,radial,mirrorDisk,crossingHeight]
  ring

theorem tubeValue_sign_mirror (q : Circle) (w : Disk) :
    tubeValue true (q,mirrorDisk w)=((tubeValue false (q,w)).1,star (tubeValue false (q,w)).2) := by
  dsimp [tubeValue]
  rw [tubeNormal_sign_mirror]
  simp [StandardKirbyReference.height,tubeLongitude,base,radial,mirrorDisk]

/-- A fixed, nonzero parallel at the candidate correction, defined directly
from the independent geometric tube. It is not named a zero-linking parallel. -/
def parallelParameter (negative : Bool) (q : Circle) : Torus :=
  (q,⟨((q^(if negative then (2:ℤ) else -2):Circle):ℂ)*(1/200:ℂ),by
    rw [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,one_mul]
    norm_num⟩)

theorem parallelParameter_norm (negative : Bool) (q : Circle) :
    ‖((parallelParameter negative q).2:ℂ)‖=1/200 := by
  change ‖((q^(if negative then (2:ℤ) else -2):Circle):ℂ)*(1/200:ℂ)‖=1/200
  rw [norm_mul,Circle.norm_coe,one_mul]
  norm_num

def parallel (negative : Bool) : C(Circle,StandardDottedComplement.Space (1/2)) :=
  (orientedTube negative).comp ⟨parallelParameter negative,by
    apply Continuous.prodMk continuous_id
    apply Continuous.subtype_mk
    have hp : Continuous (fun q : Circle => (q^(if negative then (2:ℤ) else -2):Circle)) :=
      continuous_id.zpow _
    exact (continuous_subtype_val.comp hp).mul continuous_const⟩

theorem isClosedEmbedding_parallel (negative : Bool) : IsClosedEmbedding (parallel negative) := by
  apply (parallel negative).continuous.isClosedEmbedding
  intro q q' he
  have h := (isClosedEmbedding_orientedTube negative).injective he
  exact congrArg Prod.fst h

theorem parallel_nonempty (negative : Bool) : (range (parallel negative)).Nonempty :=
  ⟨parallel negative 1,mem_range_self 1⟩

def halfNormal : Disk := ⟨1/200,by rw [mem_closedBall_zero_iff]; norm_num⟩

/-- The geometric parallel is the exact original normal parameter under the
candidate, with the actual correction exponent and the disk reflection.
This is a full parameter equation, not an assertion about linking. -/
theorem parallel_original_parameter (negative : Bool) (q : Circle) :
    correctedCandidate negative (parameterCoordinates.symm (q,halfNormal))=parallel negative q := by
  apply congrArg (orientedTube negative)
  let a := parameterCoordinates.symm (q,halfNormal)
  have ha := parameterCoordinates.apply_symm_apply (q,halfNormal)
  have hq := congrArg Prod.fst ha
  have hw := congrArg (fun p : Torus => (p.2:ℂ)) ha
  change (parameterCoordinates a).1=q at hq
  change ((parameterCoordinates a).2:ℂ)=(1/200:ℂ) at hw
  rw [parameterCoordinates_circle] at hq
  rw [parameterCoordinates_normal] at hw
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change (correctedParameter negative a).1=q
    rw [correctedParameter_circle,hq]
  · change ((correctedParameter negative a).2:ℂ)=
      ((q^(if negative then (2:ℤ) else -2):Circle):ℂ)*(1/200:ℂ)
    rw [correctedParameter_normal,hq]
    rw [Complex.real_smul] at hw ⊢
    calc
      _ = ((q^(if negative then (2:ℤ) else -2):Circle):ℂ)*
          (((2/25:ℝ):ℂ)*(a.2:ℂ)) := by ring
      _ = _ := by rw [hw]

theorem parallel_disjoint_curve (negative : Bool) :
    Disjoint (range (parallel negative)) (range (curve negative)) := by
  rw [disjoint_left]
  rintro _ ⟨q,rfl⟩ ⟨q',he⟩
  have he' : orientedTube negative (q',normalZero)=orientedTube negative (parallelParameter negative q) := by
    rw [orientedTube_center]
    exact he
  have hp := congrArg (fun p : Torus => ‖(p.2:ℂ)‖)
    ((isClosedEmbedding_orientedTube negative).injective he')
  rw [parallelParameter_norm] at hp
  norm_num [normalZero] at hp

theorem parallel_disjoint_actual_generator (negative : Bool) :
    Disjoint (range (parallel negative)) (range (actualReferenceGenerator negative)) := by
  apply (tube_disjoint_referenceTube negative
    (FiniteSingleCancellation.tubeRadius_pos (oneSign negative))
    ((FiniteSingleCancellation.tubeRadius_le (oneSign negative)).trans_lt
      (SingleKinkCancellation.radius_lt_one negative))
    (SingleKinkCancellation.restricted_reference_margin negative
      (FiniteSingleCancellation.tubeRadius_pos (oneSign negative))
      (FiniteSingleCancellation.tubeRadius_le (oneSign negative))).le
    ((FiniteSingleCancellation.tubeRadius_le (oneSign negative)).trans
      (SingleKinkCancellation.radius_lt_eighth negative).le)).mono_left
  rintro _ ⟨q,rfl⟩
  exact mem_range_self (orientedParameters (parallelParameter negative q))

end Poincare4D.IndependentSignedClasp
