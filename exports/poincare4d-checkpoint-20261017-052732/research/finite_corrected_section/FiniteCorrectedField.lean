import Poincare4D.FiniteGeneratorCorridor
import Poincare4D.FiniteKinkCore
import Poincare4D.NormalPolynomialDerivative
import Poincare4D.SectionZeros

/-! An explicit bounded continuous finite-kink normal field. A single common
hole cutoff makes every factor one on every actual hole neighborhood.
Normalization is performed only after taking the entire finite product. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteCorrectedSection
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius)
open FiniteKinkGeneratorTubes (blockCenter)
open scoped BigOperators
variable {n : ℕ}

def beta (a : Label n) (z : Plane) : ℝ := min 1 (max 0 (4 - 8 * dist z (FiniteKinkPorts.center a)))
def weight (n : ℕ) (z : Plane) : ℝ := ∑ a : Label n, beta a z

@[fun_prop] theorem continuous_beta (a : Label n) : Continuous (beta a) := by unfold beta; fun_prop
@[fun_prop] theorem continuous_weight (n : ℕ) : Continuous (weight n) := by unfold weight; fun_prop

theorem beta_nonneg (a : Label n) (z : Plane) : 0 ≤ beta a z :=
  le_min (by norm_num) (le_max_left _ _)

theorem beta_le_one (a : Label n) (z : Plane) : beta a z ≤ 1 := min_le_left _ _

theorem beta_pos_iff (a : Label n) (z : Plane) :
    0 < beta a z ↔ dist z (FiniteKinkPorts.center a) < 1 / 2 := by
  unfold beta
  rw [lt_min_iff]
  constructor
  · rintro ⟨_,h⟩
    have ht : 0 < 4 - 8 * dist z (FiniteKinkPorts.center a) :=
      (lt_max_iff.mp h).resolve_left (lt_irrefl _)
    linarith
  · intro h
    exact ⟨by norm_num, (by linarith : (0 : ℝ) < 4 - 8 * dist z (FiniteKinkPorts.center a)).trans_le
      (le_max_right _ _)⟩

theorem beta_eq_one (a : Label n) {z : Plane}
    (hz : dist z (FiniteKinkPorts.center a) ≤ 3 / 8) : beta a z = 1 := by
  unfold beta
  apply min_eq_left
  exact (by linarith : (1 : ℝ) ≤ 4 - 8 * dist z (FiniteKinkPorts.center a)).trans
    (le_max_right _ _)

theorem beta_other_eq_zero (a b : Label n) (z : Plane) (ha : beta a z ≠ 0) (hba : b ≠ a) :
    beta b z = 0 := by
  by_contra hb
  have hda := (beta_pos_iff a z).mp (lt_of_le_of_ne (beta_nonneg a z) (Ne.symm ha))
  have hdb := (beta_pos_iff b z).mp (lt_of_le_of_ne (beta_nonneg b z) (Ne.symm hb))
  have hs := FiniteKinkPorts.center_separation a b hba.symm
  have ht := dist_triangle (FiniteKinkPorts.center a) z (FiniteKinkPorts.center b)
  rw [dist_comm (FiniteKinkPorts.center a) z] at ht
  linarith

theorem weight_eq_beta (a : Label n) (z : Plane) (ha : beta a z ≠ 0) : weight n z = beta a z := by
  unfold weight
  apply Finset.sum_eq_single a
  · intro b _ hba
    exact beta_other_eq_zero a b z ha hba
  · simp

theorem weight_nonneg (n : ℕ) (z : Plane) : 0 ≤ weight n z :=
  Finset.sum_nonneg (fun a _ => beta_nonneg a z)

theorem weight_le_one (n : ℕ) (z : Plane) : weight n z ≤ 1 := by
  by_cases h : ∃ a : Label n, beta a z ≠ 0
  · obtain ⟨a,ha⟩ := h
    rw [weight_eq_beta a z ha]
    exact beta_le_one a z
  · have hb : ∀ a : Label n, beta a z = 0 := fun a => not_ne_iff.mp (fun ha => h ⟨a,ha⟩)
    simp [weight,hb]

theorem weight_eq_one (a : Label n) {z : Plane}
    (hz : dist z (FiniteKinkPorts.center a) ≤ 3 / 8) : weight n z = 1 := by
  have hb := beta_eq_one a hz
  rw [weight_eq_beta a z (by rw [hb]; norm_num), hb]

theorem weight_ne_zero_im_lt {z : Plane} (hz : weight n z ≠ 0) : |z.im| < 1 / 2 := by
  have he : ∃ a : Label n, beta a z ≠ 0 := by
    by_contra h
    apply hz
    simp only [not_exists, not_not] at h
    simp [weight,h]
  obtain ⟨a,ha⟩ := he
  have hd := (beta_pos_iff a z).mp (lt_of_le_of_ne (beta_nonneg a z) (Ne.symm ha))
  have hi := Complex.abs_im_le_norm (z - FiniteKinkPorts.center a)
  have hc : (FiniteKinkPorts.center a).im = 0 := by simp [FiniteKinkPorts.center]
  simp only [Complex.sub_im,hc,sub_zero] at hi
  rw [← dist_eq_norm] at hi
  exact hi.trans_lt hd

theorem weight_eq_zero_of_im_ge {z : Plane} (hz : 1 / 2 ≤ |z.im|) : weight n z = 0 := by
  by_contra h
  exact not_lt_of_ge hz (weight_ne_zero_im_lt h)

def quadratic (k : Fin n) (z : Plane) : Plane :=
  NormalSectionLocalIndices.polynomial (z - blockCenter k)

def blend (n : ℕ) (k : Fin n) (z : Plane) : Plane :=
  (1 - (weight n z : Plane)) * quadratic k z + (weight n z : Plane)

def factor (sign : Fin n → Bool) (k : Fin n) (z : Plane) : Plane :=
  KinkyPlumbing.planeTwist (!(sign k)) (blend n k z)

def productField (sign : Fin n → Bool) (z : Plane) : Plane := ∏ k : Fin n, factor sign k z

def denominator (sign : Fin n → Bool) (z : Plane) : ℝ := max 1 ‖productField sign z‖

def boundedField (sign : Fin n → Bool) (z : Plane) : Plane :=
  productField sign z / (denominator sign z : Plane)

def normalField (sign : Fin n → Bool) (w z : Plane) : Plane := w * boundedField sign z

@[fun_prop] theorem continuous_quadratic (k : Fin n) : Continuous (quadratic k) := by
  unfold quadratic NormalSectionLocalIndices.polynomial
  fun_prop

@[fun_prop] theorem continuous_blend (k : Fin n) : Continuous (blend n k) := by unfold blend; fun_prop
@[fun_prop] theorem continuous_factor (sign : Fin n → Bool) (k : Fin n) : Continuous (factor sign k) :=
  (KinkyPlumbing.planeTwist (!(sign k))).continuous.comp (continuous_blend k)
@[fun_prop] theorem continuous_productField (sign : Fin n → Bool) : Continuous (productField sign) := by
  unfold productField
  fun_prop
@[fun_prop] theorem continuous_denominator (sign : Fin n → Bool) : Continuous (denominator sign) := by
  unfold denominator
  fun_prop

theorem denominator_pos (sign : Fin n → Bool) (z : Plane) : 0 < denominator sign z :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem denominator_ne_zero (sign : Fin n → Bool) (z : Plane) :
    (denominator sign z : Plane) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (denominator_pos sign z).ne'

@[fun_prop] theorem continuous_boundedField (sign : Fin n → Bool) : Continuous (boundedField sign) :=
  (continuous_productField sign).div
    (Complex.continuous_ofReal.comp (continuous_denominator sign)) (denominator_ne_zero sign)

@[fun_prop] theorem continuous_normalField (sign : Fin n → Bool) (w : Plane) :
    Continuous (normalField sign w) := continuous_const.mul (continuous_boundedField sign)

theorem norm_boundedField_le_one (sign : Fin n → Bool) (z : Plane) : ‖boundedField sign z‖ ≤ 1 := by
  rw [boundedField,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (denominator_pos sign z)]
  exact (div_le_one (denominator_pos sign z)).mpr (le_max_right _ _)

theorem norm_normalField_le (sign : Fin n → Bool) (w z : Plane) : ‖normalField sign w z‖ ≤ ‖w‖ := by
  rw [normalField,norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_boundedField_le_one sign z) (norm_nonneg w)).trans_eq (mul_one _)

theorem blend_hole (a : Label n) (k : Fin n) {z : Plane}
    (hz : dist z (FiniteKinkPorts.center a) ≤ 3 / 8) : blend n k z = 1 := by
  simp [blend, weight_eq_one a hz]

theorem factor_hole (sign : Fin n → Bool) (a : Label n) (k : Fin n) {z : Plane}
    (hz : dist z (FiniteKinkPorts.center a) ≤ 3 / 8) : factor sign k z = 1 := by
  rw [factor,blend_hole a k hz]
  cases sign k <;> simp [KinkyPlumbing.planeTwist]

theorem normalField_hole (sign : Fin n → Bool) (w : Plane) (a : Label n) {z : Plane}
    (hz : dist z (FiniteKinkPorts.center a) ≤ 3 / 8) : normalField sign w z = w := by
  have hp : productField sign z = 1 := by
    apply Finset.prod_eq_one
    intro k _
    exact factor_hole sign a k hz
  simp [normalField,boundedField,denominator,hp]

def normalSection (sign : Fin n → Bool) (w : NormalDisk) :
    C(FiniteKinkCore.SourceDisk n, NormalDisk) where
  toFun x := ⟨normalField sign w x, mem_closedBall_zero_iff.mpr
    ((norm_normalField_le sign w x).trans (mem_closedBall_zero_iff.mp w.property))⟩
  continuous_toFun := ((continuous_normalField sign w).comp continuous_subtype_val).subtype_mk _

theorem normalSection_apply (sign : Fin n → Bool) (w : NormalDisk) (x : FiniteKinkCore.SourceDisk n) :
    (normalSection sign w x : Plane) = normalField sign w x := rfl

theorem normalSection_hole (sign : Fin n → Bool) (w : NormalDisk) (a : Label n)
    (x : FiniteKinkCore.SourceDisk n) (hx : dist (x : Plane) (FiniteKinkPorts.center a) ≤ 3 / 8) :
    normalSection sign w x = w := Subtype.ext (normalField_hole sign w a hx)

theorem normalField_zero_kinks (sign : Fin 0 → Bool) (w z : Plane) : normalField sign w z = w := by
  simp [normalField,boundedField,denominator,productField]

end Poincare4D.FiniteCorrectedSection
