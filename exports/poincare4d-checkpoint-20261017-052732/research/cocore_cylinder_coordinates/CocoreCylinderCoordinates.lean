import Poincare4D.CocoreBall
import Mathlib.Topology.UnitInterval

/-! Explicit product coordinates for the same co-core, retaining the
whole upper face parameters for the standard interval-cylinder gluing. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreCylinderCoordinates
open Set Metric Topology unitInterval
open GlobalSelfPlumbing ActualParentKirbyBridge

def heightCoordinates : Icc (-3:ℝ) 3 ≃ₜ I := iccHomeoI (-3) 3 (by norm_num)

@[simp] theorem heightCoordinates_apply (y:Icc (-3:ℝ) 3) :
    (heightCoordinates y:ℝ) = ((y:ℝ)+3)/6 := by
  norm_num [heightCoordinates,iccHomeoI_apply_coe]

@[simp] theorem heightCoordinates_symm_apply (t:I) :
    (heightCoordinates.symm t:ℝ) = 6*(t:ℝ)-3 := by
  norm_num [heightCoordinates,iccHomeoI_symm_apply_coe,sub_eq_add_neg]

def normalCoordinates {δ:ℝ} (hδ:0<δ) :
    closedBall (0:Plane) normalRadius ≃ₜ closedBall (0:Plane) δ where
  toFun w := ⟨(δ/normalRadius) • (w:Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity)]
    have hw := mem_closedBall_zero_iff.mp w.property
    have hr : 0<normalRadius := by norm_num [normalRadius]
    calc
      (δ/normalRadius)*‖(w:Plane)‖ ≤ (δ/normalRadius)*normalRadius :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = δ := div_mul_cancel₀ δ hr.ne'⟩
  invFun w := ⟨(normalRadius/δ) • (w:Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity)]
    have hw := mem_closedBall_zero_iff.mp w.property
    calc
      (normalRadius/δ)*‖(w:Plane)‖ ≤ (normalRadius/δ)*δ :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = normalRadius := div_mul_cancel₀ normalRadius hδ.ne'⟩
  left_inv w := by
    apply Subtype.ext
    change (normalRadius/δ) • ((δ/normalRadius) • (w:Plane)) = (w:Plane)
    rw [smul_smul]
    have h : (normalRadius/δ)*(δ/normalRadius) = 1 := by
      field_simp [normalRadius,hδ.ne']
    rw [h,one_smul]
  right_inv w := by
    apply Subtype.ext
    change (δ/normalRadius) • ((normalRadius/δ) • (w:Plane)) = (w:Plane)
    rw [smul_smul]
    have h : (δ/normalRadius)*(normalRadius/δ) = 1 := by
      field_simp [normalRadius,hδ.ne']
    rw [h,one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem normalCoordinates_apply {δ:ℝ} (hδ:0<δ)
    (w:closedBall (0:Plane) normalRadius) :
    (normalCoordinates hδ w:Plane) = (δ/normalRadius) • (w:Plane) := rfl

@[simp] theorem normalCoordinates_symm_apply {δ:ℝ} (hδ:0<δ)
    (w:closedBall (0:Plane) δ) :
    ((normalCoordinates hδ).symm w:Plane) = (normalRadius/δ) • (w:Plane) := rfl

def homeomorph {δ:ℝ} (hδ:0<δ) : Cocore ≃ₜ I × closedBall (0:Plane) δ :=
  heightCoordinates.prodCongr (normalCoordinates hδ)

@[simp] theorem homeomorph_height {δ:ℝ} (hδ:0<δ) (p:Cocore) :
    ((homeomorph hδ p).1:ℝ) = ((p.1:ℝ)+3)/6 := heightCoordinates_apply p.1

@[simp] theorem homeomorph_normal {δ:ℝ} (hδ:0<δ) (p:Cocore) :
    ((homeomorph hδ p).2:Plane) = (δ/normalRadius) • (p.2:Plane) := rfl

@[simp] theorem homeomorph_symm_height {δ:ℝ} (hδ:0<δ)
    (p:I × closedBall (0:Plane) δ) :
    (((homeomorph hδ).symm p).1:ℝ) = 6*(p.1:ℝ)-3 :=
  heightCoordinates_symm_apply p.1

@[simp] theorem homeomorph_symm_normal {δ:ℝ} (hδ:0<δ)
    (p:I × closedBall (0:Plane) δ) :
    (((homeomorph hδ).symm p).2:Plane) = (normalRadius/δ) • (p.2:Plane) := rfl

/-- Every upper-face parameter is retained, including the normal disk edge. -/
theorem homeomorph_symm_upper_height {δ:ℝ} (hδ:0<δ)
    (w:closedBall (0:Plane) δ) :
    (((homeomorph hδ).symm (1,w)).1:ℝ) = 3 := by
  rw [homeomorph_symm_height]
  norm_num

/-- The complete unit cylinder is consequently a genuine Euclidean D3. -/
def cylinderBall {δ:ℝ} (hδ:0<δ) :
    (I × closedBall (0:Plane) δ) ≃ₜ closedBall (0:CocoreBall.E3) 1 :=
  (homeomorph hδ).symm.trans CocoreBall.homeomorph

/-- The complete long cylinder used by the standard gluing is also a D3. -/
def longCylinderBall {δ:ℝ} (hδ:0<δ) :
    (Icc (0:ℝ) 3 × closedBall (0:Plane) δ) ≃ₜ closedBall (0:CocoreBall.E3) 1 :=
  ((iccHomeoI 0 3 (by norm_num)).prodCongr (Homeomorph.refl _)).trans (cylinderBall hδ)

end Poincare4D.CocoreCylinderCoordinates
