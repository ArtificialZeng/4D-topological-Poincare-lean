import Poincare4D.FiniteOuterCoordinates
import DifferentialGeometry.Topology.Manifold.ClosedSolidTorusTwist

/-! Integer fiber rotations on the actual outer solid torus. The geometric
integer twist itself is the existing reference `closedSolidTorusTwist`,
transported through explicit actual disk and circle coordinates. No preferred
longitude, framing integer or zero-framing comparison is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteOuterTorusTwist
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open DifferentialGeometry.Topology.Manifold
attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

/-- Actual real orthonormal coordinates, scaled to a positive complex disk. -/
def diskModel (r : ℝ) (hr : 0<r) : ClosedCell 2 ≃ₜ closedBall (0:Plane) r where
  toFun x:=⟨r • Complex.orthonormalBasisOneI.repr.symm x.val,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_left x.property hr.le).trans_eq (mul_one r)⟩
  invFun z:=⟨Complex.orthonormalBasisOneI.repr (r⁻¹ • (z:Plane)),by
    rw [LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.property)
      (inv_pos.mpr hr).le).trans_eq (inv_mul_cancel₀ hr.ne')⟩
  left_inv x:=by
    apply Subtype.ext
    change Complex.orthonormalBasisOneI.repr (r⁻¹ • (r • Complex.orthonormalBasisOneI.repr.symm x.val))=x.val
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul,LinearIsometryEquiv.apply_symm_apply]
  right_inv z:=by
    apply Subtype.ext
    change r • Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr (r⁻¹ • (z:Plane)))=z
    rw [LinearIsometryEquiv.symm_apply_apply,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  continuous_toFun:=((Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).const_smul r).subtype_mk _
  continuous_invFun:=(Complex.orthonormalBasisOneI.repr.continuous.comp (continuous_subtype_val.const_smul r⁻¹)).subtype_mk _

@[simp] theorem diskModel_coe (r : ℝ) (hr : 0<r) (x : ClosedCell 2) :
    (diskModel r hr x:Plane)=r • Complex.orthonormalBasisOneI.repr.symm x.val := rfl

theorem diskModel_rotation (r : ℝ) (hr : 0<r) (c : Circle) (x : ClosedCell 2) :
    (diskModel r hr (closedDiskRotation c x):Plane)=(c:Plane)*(diskModel r hr x:Plane) := by
  simp only [diskModel_coe,closedDiskRotation_complex]
  exact smul_comm r (c:Plane) (Complex.orthonormalBasisOneI.repr.symm x.val)

def phaseCoordinate : loopCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def productCoordinates (r : ℝ) (hr : 0<r) :
    (loopCircle×closedBall (0:Plane) r) ≃ₜ (ClosedCell 2×Circle) :=
  (Homeomorph.prodComm _ _).trans ((diskModel r hr).symm.prodCongr phaseCoordinate)

/-- Conjugation of the existing reference integer smooth twist. -/
def productTwist (r : ℝ) (hr : 0<r) (m : ℤ) :
    (loopCircle×closedBall (0:Plane) r) ≃ₜ (loopCircle×closedBall (0:Plane) r) :=
  (productCoordinates r hr).trans
    ((closedSolidTorusTwist m).toHomeomorph.trans (productCoordinates r hr).symm)

@[simp] theorem productTwist_phase (r : ℝ) (hr : 0<r) (m : ℤ)
    (p : loopCircle×closedBall (0:Plane) r) : (productTwist r hr m p).1=p.1 := by
  change phaseCoordinate.symm (phaseCoordinate p.1)=p.1
  exact phaseCoordinate.symm_apply_apply p.1

theorem productTwist_normal (r : ℝ) (hr : 0<r) (m : ℤ)
    (p : loopCircle×closedBall (0:Plane) r) :
    ((productTwist r hr m p).2:Plane)=((phaseCoordinate p.1)^m:Circle)*(p.2:Plane) := by
  change (diskModel r hr (closedDiskRotation ((phaseCoordinate p.1)^m) ((diskModel r hr).symm p.2)):Plane)=_
  rw [diskModel_rotation,Homeomorph.apply_symm_apply]

@[simp] theorem productTwist_norm (r : ℝ) (hr : 0<r) (m : ℤ)
    (p : loopCircle×closedBall (0:Plane) r) :
    ‖((productTwist r hr m p).2:Plane)‖=‖(p.2:Plane)‖ := by
  rw [productTwist_normal,norm_mul,Circle.norm_coe,one_mul]

@[simp] theorem productTwist_center (r : ℝ) (hr : 0<r) (m : ℤ) (z : loopCircle) :
    productTwist r hr m (z,⟨0,by simp [hr.le]⟩)=(z,⟨0,by simp [hr.le]⟩) := by
  apply Prod.ext (productTwist_phase _ _ _ _)
  apply Subtype.ext
  rw [productTwist_normal,mul_zero]

@[simp] theorem productTwist_symm_apply (r : ℝ) (hr : 0<r) (m : ℤ)
    (p : loopCircle×closedBall (0:Plane) r) :
    (productTwist r hr m).symm p=productTwist r hr (-m) p := by
  change (productCoordinates r hr).symm ((closedSolidTorusTwist m).symm (productCoordinates r hr p))=_
  rw [closedSolidTorusTwist_symm_apply]
  rfl

@[simp] theorem productTwist_zero (r : ℝ) (hr : 0<r)
    (p : loopCircle×closedBall (0:Plane) r) : productTwist r hr 0 p=p := by
  apply Prod.ext (productTwist_phase _ _ _ _)
  apply Subtype.ext
  simp [productTwist_normal]

theorem productTwist_add (r : ℝ) (hr : 0<r) (m l : ℤ)
    (p : loopCircle×closedBall (0:Plane) r) :
    productTwist r hr (m+l) p=productTwist r hr m (productTwist r hr l p) := by
  apply Prod.ext (by simp)
  apply Subtype.ext
  simp only [productTwist_normal,productTwist_phase,zpow_add,Circle.coe_mul,mul_assoc]

@[simp] theorem productTwist_boundary_iff (r : ℝ) (hr : 0<r) (m : ℤ)
    (p : loopCircle×closedBall (0:Plane) r) :
    ‖((productTwist r hr m p).2:Plane)‖=r ↔ ‖(p.2:Plane)‖=r := by
  rw [productTwist_norm]

/-- Uses the actual finite outer sphere coordinate and preserves the entire
normal disk coordinate, without a change of radius. -/
def outerCoordinates (n : ℕ) : FiniteKinkPorts.OuterTorus n ≃ₜ
    (loopCircle×closedBall (0:Plane) normalRadius) :=
  (FiniteOuterCoordinates.circleCoordinate n).prodCongr (Homeomorph.refl _)

def outerTwist (n : ℕ) (m : ℤ) : FiniteKinkPorts.OuterTorus n ≃ₜ FiniteKinkPorts.OuterTorus n :=
  (outerCoordinates n).trans
    ((productTwist normalRadius (by norm_num) m).trans (outerCoordinates n).symm)

@[simp] theorem outerTwist_base (n : ℕ) (m : ℤ) (p : FiniteKinkPorts.OuterTorus n) :
    (outerTwist n m p).1=p.1 := by
  change (FiniteOuterCoordinates.circleCoordinate n).symm
    ((productTwist normalRadius (by norm_num) m (outerCoordinates n p)).1)=p.1
  rw [productTwist_phase]
  exact (FiniteOuterCoordinates.circleCoordinate n).symm_apply_apply p.1

theorem outerTwist_normal (n : ℕ) (m : ℤ) (p : FiniteKinkPorts.OuterTorus n) :
    ((outerTwist n m p).2:Plane)=
      ((phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n p.1))^m:Circle)*(p.2:Plane) :=
  productTwist_normal normalRadius (by norm_num) m (outerCoordinates n p)

@[simp] theorem outerTwist_phase (n : ℕ) (m : ℤ) (p : FiniteKinkPorts.OuterTorus n) :
    FiniteOuterCoordinates.circleCoordinate n (outerTwist n m p).1=
      FiniteOuterCoordinates.circleCoordinate n p.1 := by rw [outerTwist_base]

@[simp] theorem outerTwist_norm (n : ℕ) (m : ℤ) (p : FiniteKinkPorts.OuterTorus n) :
    ‖((outerTwist n m p).2:Plane)‖=‖(p.2:Plane)‖ := by
  rw [outerTwist_normal,norm_mul,Circle.norm_coe,one_mul]

@[simp] theorem outerTwist_center (n : ℕ) (m : ℤ)
    (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius n)) :
    outerTwist n m (z,GlobalPlumbingCore.normalZero)=(z,GlobalPlumbingCore.normalZero) := by
  apply Prod.ext (outerTwist_base _ _ _)
  apply Subtype.ext
  change ((outerTwist n m (z,GlobalPlumbingCore.normalZero)).2:Plane)=0
  rw [outerTwist_normal]
  exact mul_zero _

@[simp] theorem outerTwist_symm_apply (n : ℕ) (m : ℤ) (p : FiniteKinkPorts.OuterTorus n) :
    (outerTwist n m).symm p=outerTwist n (-m) p := by
  change (outerCoordinates n).symm ((productTwist normalRadius (by norm_num) m).symm (outerCoordinates n p))=_
  rw [productTwist_symm_apply]
  rfl

@[simp] theorem outerTwist_zero (n : ℕ) (p : FiniteKinkPorts.OuterTorus n) : outerTwist n 0 p=p := by
  apply Prod.ext (outerTwist_base _ _ _)
  apply Subtype.ext
  simp [outerTwist_normal]

theorem outerTwist_add (n : ℕ) (m l : ℤ) (p : FiniteKinkPorts.OuterTorus n) :
    outerTwist n (m+l) p=outerTwist n m (outerTwist n l p) := by
  apply Prod.ext (by simp)
  apply Subtype.ext
  simp only [outerTwist_normal,outerTwist_base,zpow_add,Circle.coe_mul,mul_assoc]

@[simp] theorem outerTwist_inverse (n : ℕ) (m : ℤ) (p : FiniteKinkPorts.OuterTorus n) :
    outerTwist n (-m) (outerTwist n m p)=p := by
  rw [←outerTwist_add,neg_add_cancel,outerTwist_zero]

@[simp] theorem outerTwist_boundary_iff (n : ℕ) (m : ℤ) (p : FiniteKinkPorts.OuterTorus n) :
    ‖((outerTwist n m p).2:Plane)‖=normalRadius ↔ ‖(p.2:Plane)‖=normalRadius := by
  rw [outerTwist_norm]

/-- The positive angular convention is the existing period-one circle map. -/
theorem phaseCoordinate_real (t : ℝ) : phaseCoordinate (t:loopCircle)=Circle.exp (2*Real.pi*t) := by
  rw [phaseCoordinate,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  simp only [div_one]

theorem productTwist_normal_real (r : ℝ) (hr : 0<r) (m : ℤ) (t : ℝ)
    (w : closedBall (0:Plane) r) :
    ((productTwist r hr m ((t:loopCircle),w)).2:Plane)=
      (Circle.exp ((m:ℝ)*(2*Real.pi*t)):Plane)*(w:Plane) := by
  rw [productTwist_normal,phaseCoordinate_real,←Circle.exp_intCast_mul]

theorem outerTwist_normal_parameter (n : ℕ) (m : ℤ) (z : loopCircle)
    (w : closedBall (0:Plane) normalRadius) :
    ((outerTwist n m ((FiniteOuterCoordinates.circleCoordinate n).symm z,w)).2:Plane)=
      ((phaseCoordinate z)^m:Circle)*(w:Plane) := by
  rw [outerTwist_normal,Homeomorph.apply_symm_apply]

end Poincare4D.FiniteOuterTorusTwist
