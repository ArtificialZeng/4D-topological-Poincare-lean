import ConnectedWhitneyDisk
import Poincare4D.StandardKirbyReference

/-! An explicit extension of the SHEET-PRESCRIBED Whitney boundary frame
for the connected finger birth. The vectors are representatives in the
normal quotient. Their normal projections are constant, but their tangent
corrections are chosen to agree exactly with the actual sheet derivatives
on the two boundary arcs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreWhitneyFraming
open Set Metric Topology KinkyPlumbing
open CoreReembedding
open scoped ContDiff InnerProductSpace

def vector (a b c d : ℝ) : Ambient := (⟨a,b⟩,⟨c,d⟩)

/-- Euclidean dot product in the actual ordered real ambient coordinates.
The product space itself carries the max norm, so no false product
InnerProductSpace instance is imposed. -/
def dot (v w : Ambient) : ℝ :=
  v.1.re*w.1.re + v.1.im*w.1.im + v.2.re*w.2.re + v.2.im*w.2.im

theorem dot_eq_euclidean_inner (v w : Ambient) :
    dot v w = inner ℝ (StandardKirbyReference.realCoordinates v)
      (StandardKirbyReference.realCoordinates w) := by
  rw [PiLp.inner_apply]
  change dot v w = ∑ i : Fin 4,
    (![w.1.re,w.1.im,w.2.re,w.2.im] i) * (![v.1.re,v.1.im,v.2.re,v.2.im] i)
  norm_num [dot, Fin.sum_univ_succ]
  ring

def diskDerivative (z : Plane) : Plane →L[ℝ] Ambient :=
  ((NormalSectionLocalIndices.complexMul Complex.I).comp
    (Complex.ofRealCLM.comp Complex.reCLM)).prod
  ((NormalSectionLocalIndices.complexMul Complex.I).comp
    (Complex.ofRealCLM.comp ((2 : ℝ) • Complex.imCLM - (2*z.re) • Complex.reCLM)))

theorem diskDerivative_value (z u : Plane) :
    diskDerivative z u = vector 0 u.re 0 (2*u.im-2*z.re*u.re) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [diskDerivative, vector, NormalSectionLocalIndices.complexMul]

theorem hasFDerivAt_diskPoint (s : ℝ) (z : Plane) :
    HasFDerivAt (ConnectedWhitneyDisk.diskPoint s) (diskDerivative z) z := by
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have hfirst := ((Complex.ofRealCLM.hasFDerivAt.comp z hr).mul_const Complex.I).const_add 1
  have hsecond := (Complex.ofRealCLM.hasFDerivAt.comp z
    (((hi.const_mul 2).sub (hr.pow 2)).add_const (s^2))).mul_const Complex.I
  convert hfirst.prodMk hsecond using 1
  · funext p
    apply Prod.ext <;> apply Complex.ext <;>
      norm_num [ConnectedWhitneyDisk.diskPoint, -Complex.ofReal_pow]
  · ext u <;> simp [diskDerivative, NormalSectionLocalIndices.complexMul]; ring

@[simp] theorem fderiv_diskPoint (s : ℝ) (z : Plane) :
    fderiv ℝ (ConnectedWhitneyDisk.diskPoint s) z = diskDerivative z :=
  (hasFDerivAt_diskPoint s z).fderiv

/-- Coordinates of the Euclidean normal projection, since the actual disk
tangent plane is the entire Y,V plane at every point. -/
def normalCoordinates (p : Ambient) : Plane := ⟨p.1.re,p.2.re⟩

theorem normalCoordinates_diskDerivative (z u : Plane) :
    normalCoordinates (diskDerivative z u) = 0 := by
  rw [diskDerivative_value]
  rfl

theorem normalCoordinates_kernel (z : Plane) (p : Ambient) :
    normalCoordinates p = 0 ↔ p ∈ range (diskDerivative z) := by
  constructor
  · intro h
    have hx : p.1.re = 0 := congrArg Complex.re h
    have hz : p.2.re = 0 := congrArg Complex.im h
    refine ⟨⟨p.1.im, (p.2.im + 2*z.re*p.1.im)/2⟩, ?_⟩
    rw [diskDerivative_value]
    apply Prod.ext <;> apply Complex.ext <;> simp only [vector, hx, hz]; ring
  · rintro ⟨u,rfl⟩
    exact normalCoordinates_diskDerivative z u

/-- On the upper arc this vector is EXACTLY tangent to the negative
sheet; on the lower arc it is orthogonal to the positive sheet. -/
def leftVector (s : ℝ) (z : Plane) : Ambient :=
  vector (-2) 0 2 (z.re^2-s^2-z.im)

/-- The complementary vector switches the roles: normal to the negative
sheet on the upper arc, exactly tangent to the positive sheet below. -/
def rightVector (_s : ℝ) (z : Plane) : Ambient := vector 2 0 2 z.im

theorem continuous_leftVector (s : ℝ) : Continuous (leftVector s) := by
  apply Continuous.prodMk continuous_const
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk (((Complex.continuous_re.pow 2).sub continuous_const).sub
      Complex.continuous_im))

theorem continuous_rightVector (s : ℝ) : Continuous (rightVector s) := by
  apply Continuous.prodMk continuous_const
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk Complex.continuous_im)

@[simp] theorem normalCoordinates_left (s : ℝ) (z : Plane) :
    normalCoordinates (leftVector s z) = (⟨-2,2⟩ : Plane) := rfl

@[simp] theorem normalCoordinates_right (s : ℝ) (z : Plane) :
    normalCoordinates (rightVector s z) = (⟨2,2⟩ : Plane) := rfl

def normalFrame (s : ℝ) (z : Plane) : Plane →L[ℝ] Ambient :=
  Complex.reCLM.smulRight (leftVector s z) + Complex.imCLM.smulRight (rightVector s z)

theorem normalFrame_value (s : ℝ) (z u : Plane) :
    normalFrame s z u = u.re • leftVector s z + u.im • rightVector s z := rfl

theorem normalCoordinates_frame (s : ℝ) (z u : Plane) :
    normalCoordinates (normalFrame s z u) =
      (⟨-2*u.re+2*u.im,2*u.re+2*u.im⟩ : Plane) := by
  apply Complex.ext <;> simp [normalFrame, normalCoordinates, leftVector, rightVector, vector] <;>
    ring

def ambientFrame (s : ℝ) (z : Plane) : Ambient →L[ℝ] Ambient :=
  (diskDerivative z).coprod (normalFrame s z)

set_option maxHeartbeats 2000000 in
theorem det_ambientFrame (s : ℝ) (z : Plane) :
    (ambientFrame s z).toLinearMap.det = 16 := by
  let b := (Complex.basisOneI.prod Complex.basisOneI).reindex
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  have hm : LinearMap.toMatrix b b (ambientFrame s z).toLinearMap =
      (!![0,0,-2,2; 1,0,0,0; 0,0,2,2;
        -2*z.re,2,z.re^2-s^2-z.im,z.im] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LinearMap.toMatrix_apply,b,Module.Basis.repr_reindex_apply,
        Module.Basis.reindex_apply,finSumFinEquiv,Fin.addCases,ambientFrame,
        diskDerivative, normalFrame, leftVector, rightVector, vector,
        NormalSectionLocalIndices.complexMul, -Complex.ofReal_pow]
  rw [← LinearMap.det_toMatrix b, hm]
  norm_num [Matrix.det_succ_row_zero,Matrix.det_fin_three,Matrix.det_fin_two,
    Matrix.det_fin_one,Fin.sum_univ_succ,Fin.succAbove]

theorem bijective_ambientFrame (s : ℝ) (z : Plane) :
    Function.Bijective (ambientFrame s z) := by
  have hu : IsUnit (ambientFrame s z).toLinearMap.det :=
    isUnit_iff_ne_zero.mpr (by rw [det_ambientFrame]; norm_num)
  have hb := (LinearMap.equivOfIsUnitDet hu).bijective
  convert hb using 1
  funext p
  exact (LinearMap.equivOfIsUnitDet_apply hu p).symm

theorem left_upper_tangent (s r : ℝ) :
    leftVector s (r : Plane) =
      fderiv ℝ (ConnectedFinger.map (s^2)) (ConnectedFinger.negativeSource r) 1 := by
  rw [ConnectedFinger.fderiv_map]
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [leftVector, vector, ConnectedFinger.derivative, ConnectedFinger.negativeSource,
      NormalSectionLocalIndices.complexMul, -Complex.ofReal_pow]

theorem right_lower_tangent (s r : ℝ) :
    rightVector s (⟨r,r^2-s^2⟩ : Plane) =
      fderiv ℝ (ConnectedFinger.map (s^2)) (ConnectedFinger.positiveSource r) 1 := by
  rw [ConnectedFinger.fderiv_map]
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [rightVector, vector, ConnectedFinger.derivative, ConnectedFinger.positiveSource,
      NormalSectionLocalIndices.complexMul, -Complex.ofReal_pow]

theorem right_upper_normal (s r : ℝ) (u : Plane) :
    dot (rightVector s (r : Plane))
      (fderiv ℝ (ConnectedFinger.map (s^2)) (ConnectedFinger.negativeSource r) u) = 0 := by
  rw [ConnectedFinger.fderiv_map]
  simp [dot, rightVector, vector, ConnectedFinger.derivative, ConnectedFinger.negativeSource,
    NormalSectionLocalIndices.complexMul, -Complex.ofReal_pow]
  ring

theorem left_lower_normal (s r : ℝ) (u : Plane) :
    dot (leftVector s (⟨r,r^2-s^2⟩ : Plane))
      (fderiv ℝ (ConnectedFinger.map (s^2)) (ConnectedFinger.positiveSource r) u) = 0 := by
  rw [ConnectedFinger.fderiv_map]
  simp [dot, leftVector, vector, ConnectedFinger.derivative, ConnectedFinger.positiveSource,
    NormalSectionLocalIndices.complexMul, -Complex.ofReal_pow]
  ring

/-- At each genuine double-point corner both arc prescriptions are the
same representatives. Thus no unrecorded corner rotation is inserted. -/
theorem frame_at_corners (s : ℝ) (r : ℝ) (hr : r^2=s^2) :
    leftVector s (r : Plane) = vector (-2) 0 2 0 ∧
      rightVector s (r : Plane) = vector 2 0 2 0 ∧
      leftVector s (⟨r,r^2-s^2⟩ : Plane) = vector (-2) 0 2 0 ∧
      rightVector s (⟨r,r^2-s^2⟩ : Plane) = vector 2 0 2 0 := by
  simp [leftVector, rightVector, hr]

end Poincare4D.CoreWhitneyFraming
