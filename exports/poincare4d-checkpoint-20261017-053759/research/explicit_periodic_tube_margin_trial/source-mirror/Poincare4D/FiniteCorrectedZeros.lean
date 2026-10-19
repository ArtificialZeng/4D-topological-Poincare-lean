import Poincare4D.FiniteCorrectedField
import Poincare4D.ComplexNormalCoordinates

/-! Exact finite zero set of the actual common-cutoff product field. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteCorrectedSection
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane)
open FiniteKinkPorts (Label outerRadius)
open FiniteKinkGeneratorTubes (blockCenter)
open scoped BigOperators
variable {n : ℕ}

def zeroPoint (a : Label n) : Plane := blockCenter a.1 + NormalSectionZeros.zeroPoint a.2

@[simp] theorem zeroPoint_re (a : Label n) : (zeroPoint a).re = 4 * (a.1 : ℝ) := by
  simp [zeroPoint,blockCenter]

@[simp] theorem abs_zeroPoint_im (a : Label n) : |(zeroPoint a).im| = 3 / 2 := by
  cases h : a.2 <;> simp [zeroPoint,blockCenter,NormalSectionZeros.zeroPoint_im,h] <;> norm_num

theorem zeroPoint_injective : Injective (zeroPoint (n := n)) := by
  rintro ⟨k,b⟩ ⟨j,c⟩ h
  have hre := congrArg Complex.re h
  rw [zeroPoint_re,zeroPoint_re] at hre
  have hk : k = j := Fin.ext (by exact_mod_cast (by linarith : (k : ℝ) = (j : ℝ)))
  subst j
  have hb := NormalSectionZeros.zeroPoint_injective (add_left_cancel h)
  exact Prod.ext rfl hb

theorem zeroPoint_mem_interior (a : Label n) : zeroPoint a ∈ ball (0 : Plane) (outerRadius n) := by
  rw [mem_ball_zero_iff]
  have hn := norm_add_le (blockCenter a.1) (NormalSectionZeros.zeroPoint a.2)
  have hc : ‖blockCenter a.1‖ = 4 * (a.1 : ℝ) := by
    rw [blockCenter,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg a.1.val)
  rw [hc,NormalSectionZeros.norm_zeroPoint] at hn
  have hk : (a.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast a.1.isLt.le
  change ‖blockCenter a.1 + NormalSectionZeros.zeroPoint a.2‖ < _
  dsimp [outerRadius]
  linarith

theorem weight_zeroPoint (a : Label n) : weight n (zeroPoint a) = 0 :=
  weight_eq_zero_of_im_ge (by rw [abs_zeroPoint_im]; norm_num)

theorem quadratic_re (k : Fin n) (z : Plane) :
    (quadratic k z).re = ((z.re - 4 * (k : ℝ))^2 - z.im^2 + 9 / 4) / 9 := by
  norm_num [quadratic,NormalSectionLocalIndices.polynomial,blockCenter,pow_two,
    Complex.mul_re,Complex.div_re]

theorem quadratic_re_pos_of_im_lt (k : Fin n) {z : Plane} (hz : |z.im| < 1 / 2) :
    0 < (quadratic k z).re := by
  rw [quadratic_re]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  nlinarith [sq_nonneg (z.re - 4 * (k : ℝ)),
    mul_pos (by linarith : 0 < 1 / 2 - z.im) (by linarith : 0 < 1 / 2 + z.im)]

theorem blend_re (k : Fin n) (z : Plane) :
    (blend n k z).re = (1 - weight n z) * (quadratic k z).re + weight n z := by
  simp [blend,Complex.mul_re]

theorem blend_re_pos_of_weight_ne_zero (k : Fin n) {z : Plane} (hz : weight n z ≠ 0) :
    0 < (blend n k z).re := by
  have hp := quadratic_re_pos_of_im_lt k (weight_ne_zero_im_lt hz)
  rw [blend_re]
  have hw := weight_le_one n z
  have hpos := lt_of_le_of_ne (weight_nonneg n z) (Ne.symm hz)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hp.le) hpos

theorem quadratic_eq_zero_iff (k : Fin n) (z : Plane) :
    quadratic k z = 0 ↔ z = zeroPoint (k,false) ∨ z = zeroPoint (k,true) := by
  change ((z - blockCenter k)^2 + (9 / 4 : Plane)) / 9 = 0 ↔ _
  rw [div_eq_zero_iff,or_iff_left (by norm_num : (9 : Plane) ≠ 0),
    NormalSectionZeros.quadratic_eq_zero_iff]
  constructor
  · rintro (h|h)
    · exact Or.inl (by dsimp [zeroPoint]; linear_combination h)
    · exact Or.inr (by dsimp [zeroPoint]; linear_combination h)
  · rintro (rfl|rfl) <;> simp [zeroPoint]

theorem blend_eq_zero_iff (k : Fin n) (z : Plane) :
    blend n k z = 0 ↔ z = zeroPoint (k,false) ∨ z = zeroPoint (k,true) := by
  constructor
  · intro h
    have hw : weight n z = 0 := by
      by_contra hw
      have hp := blend_re_pos_of_weight_ne_zero k hw
      rw [h] at hp
      norm_num at hp
    have hq : quadratic k z = 0 := by simpa [blend,hw] using h
    exact (quadratic_eq_zero_iff k z).mp hq
  · intro h
    have hw : weight n z = 0 := by rcases h with rfl|rfl <;> exact weight_zeroPoint _
    simp only [blend,hw,Complex.ofReal_zero,sub_zero,one_mul,add_zero]
    exact (quadratic_eq_zero_iff k z).mpr h

theorem factor_eq_zero_iff (sign : Fin n → Bool) (k : Fin n) (z : Plane) :
    factor sign k z = 0 ↔ z = zeroPoint (k,false) ∨ z = zeroPoint (k,true) := by
  have ht : factor sign k z = 0 ↔ blend n k z = 0 := by
    cases h : sign k <;> simp [factor,h,KinkyPlumbing.planeTwist]
  exact ht.trans (blend_eq_zero_iff k z)

theorem productField_eq_zero_iff (sign : Fin n → Bool) (z : Plane) :
    productField sign z = 0 ↔ ∃ a : Label n, z = zeroPoint a := by
  rw [productField,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,factor_eq_zero_iff]
  constructor
  · rintro ⟨k,h|h⟩
    · exact ⟨(k,false),h⟩
    · exact ⟨(k,true),h⟩
  · rintro ⟨⟨k,b⟩,h⟩
    cases b
    · exact ⟨k,Or.inl h⟩
    · exact ⟨k,Or.inr h⟩

theorem normalField_eq_zero_iff (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) (z : Plane) :
    normalField sign w z = 0 ↔ ∃ a : Label n, z = zeroPoint a := by
  rw [normalField,mul_eq_zero,or_iff_right hw,boundedField,div_eq_zero_iff,
    or_iff_left (denominator_ne_zero sign z),productField_eq_zero_iff]

theorem zeroSet_eq_range (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w) = range (zeroPoint (n := n)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := (normalField_eq_zero_iff sign w hw z).mp hz.2
    exact ⟨a,ha.symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨ball_subset_closedBall (zeroPoint_mem_interior a),
      (normalField_eq_zero_iff sign w hw _).mpr ⟨a,rfl⟩⟩

theorem finite_zeroSet (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    (ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)).Finite := by
  rw [zeroSet_eq_range sign w hw]
  exact finite_range _

theorem boundary_nonzero (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0)
    (z : Plane) (hz : z ∈ sphere (0 : Plane) (outerRadius n)) : normalField sign w z ≠ 0 := by
  intro h
  obtain ⟨a,rfl⟩ := (normalField_eq_zero_iff sign w hw z).mp h
  exact (ne_of_lt (mem_ball_zero_iff.mp (zeroPoint_mem_interior a)))
    (mem_sphere_zero_iff_norm.mp hz)

end Poincare4D.FiniteCorrectedSection
