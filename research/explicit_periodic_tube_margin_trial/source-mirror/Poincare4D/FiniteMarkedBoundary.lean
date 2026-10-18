import Poincare4D.FiniteMarkedField
import Poincare4D.FiniteOuterTorusTwist
import Poincare4D.FiniteCorrectedOuterMark

/-! Entire outer-circle values of the actual root-cutoff normal field.
The positive radial product is computed before it is cancelled by the
actual normalization. All normal parameters, including zero, are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteMarkedSection
open Set Metric Topology
open GlobalSelfPlumbing (Plane normalRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (outerRadius)
open FiniteOuterTorusTwist (phaseCoordinate)
open scoped BigOperators
variable {n : ℕ}

def outerRadial (n : ℕ) : ℝ := (outerRadius n)^2 / 9

theorem one_le_outerRadial (n : ℕ) : 1 ≤ outerRadial n := by
  have h : 4 ≤ outerRadius n := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [outerRadius]
    linarith
  unfold outerRadial
  nlinarith

theorem outerRadial_pos (n : ℕ) : 0 < outerRadial n :=
  lt_of_lt_of_le (by norm_num) (one_le_outerRadial n)

theorem quadratic_outer (k : Fin n) (z : sphere (0 : Plane) (outerRadius n)) :
    quadratic k z = (z : Plane)^2 / 9 := by
  rw [quadratic, rootCutoff_outer (mem_sphere_zero_iff_norm.mp z.property).ge]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, pow_two]

theorem weight_outer (z : sphere (0 : Plane) (outerRadius n)) :
    FiniteCorrectedSection.weight n z = 0 := by
  apply weight_zero_outside
  rw [mem_sphere_zero_iff_norm.mp z.property]
  dsimp [innerRadius, outerRadius]
  linarith

theorem outerCircle_phase (z : sphere (0 : Plane) (outerRadius n)) :
    (z : Plane) = (outerRadius n : Plane) *
      (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z) : Plane) := by
  have h := FiniteOuterCoordinates.circleCoordinate_symm_coe n
    (FiniteOuterCoordinates.circleCoordinate n z)
  rw [Homeomorph.symm_apply_apply] at h
  simpa only [phaseCoordinate, Complex.real_smul] using h

theorem twist_radial_square (b : Bool) (r : ℝ) (q : Circle) :
    KinkyPlumbing.planeTwist (!b) (((r : Plane) * (q : Plane))^2 / 9) =
      ((r^2 / 9 : ℝ) : Plane) *
        ((q ^ (if b then (2 : ℤ) else -2) : Circle) : Plane) := by
  cases b
  · have hformula (x : Plane) : starRingEnd Plane (((r : Plane) * x)^2 / 9) =
        ((r^2 / 9 : ℝ) : Plane) * (starRingEnd Plane x)^2 := by
      simp only [map_div₀, map_pow, map_mul, Complex.conj_ofReal, map_ofNat]
      push_cast
      ring
    have hp : q ^ (-2 : ℤ) = (q⁻¹)^2 := by simp [zpow_neg, zpow_ofNat, inv_pow]
    change starRingEnd Plane (((r : Plane) * (q : Plane))^2 / 9) =
      ((r^2 / 9 : ℝ) : Plane) * ((q ^ (-2 : ℤ) : Circle) : Plane)
    calc
      _ = ((r^2 / 9 : ℝ) : Plane) * (starRingEnd Plane (q : Plane))^2 := hformula _
      _ = ((r^2 / 9 : ℝ) : Plane) * ((q⁻¹ : Circle) : Plane)^2 :=
        congrArg (fun x : Plane => ((r^2 / 9 : ℝ) : Plane) * x^2) (Circle.coe_inv_eq_conj q).symm
      _ = ((r^2 / 9 : ℝ) : Plane) * (((q⁻¹)^2 : Circle) : Plane) :=
        congrArg (fun x : Plane => ((r^2 / 9 : ℝ) : Plane) * x) (Circle.coe_pow q⁻¹ 2).symm
      _ = _ := congrArg (fun x : Circle => ((r^2 / 9 : ℝ) : Plane) * (x : Plane)) hp.symm
  · have hformula (x : Plane) : ((r : Plane) * x)^2 / 9 =
        ((r^2 / 9 : ℝ) : Plane) * x^2 := by push_cast; ring
    change ((r : Plane) * (q : Plane))^2 / 9 =
      ((r^2 / 9 : ℝ) : Plane) * ((q ^ (2 : ℤ) : Circle) : Plane)
    exact (hformula _).trans
      (congrArg (fun x : Plane => ((r^2 / 9 : ℝ) : Plane) * x) (Circle.coe_pow q 2).symm)

theorem factor_outer (sign : Fin n → Bool) (k : Fin n)
    (z : sphere (0 : Plane) (outerRadius n)) :
    factor sign k z = (outerRadial n : Plane) *
      (((phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z)) ^
        (if sign k then (2 : ℤ) else -2) : Circle) : Plane) := by
  rw [factor, blend, weight_outer z]
  simp only [Complex.ofReal_zero, sub_zero, one_mul, add_zero]
  rw [quadratic_outer k z, outerCircle_phase z]
  exact twist_radial_square (sign k) (outerRadius n) _

theorem prod_circle_zpow {ι : Type*} (s : Finset ι) (e : ι → ℤ) (q : Circle) :
    (∏ k ∈ s, q ^ e k) = q ^ (∑ k ∈ s, e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => simp [hk, ih, zpow_add]

theorem exponent_sum (sign : Fin n → Bool) :
    (∑ k : Fin n, (if sign k then (2 : ℤ) else -2)) =
      (-2 : ℤ) * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases sign k <;> norm_num

theorem productField_outer (sign : Fin n → Bool)
    (z : sphere (0 : Plane) (outerRadius n)) :
    productField sign z = ((outerRadial n)^n : Plane) *
      (((phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z)) ^
        ((-2 : ℤ) * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1)) : Circle) : Plane) := by
  rw [productField]
  simp_rw [factor_outer sign _ z]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h := congrArg (fun q : Circle => (q : Plane))
    (prod_circle_zpow (Finset.univ : Finset (Fin n))
      (fun k => if sign k then (2 : ℤ) else -2)
      (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z)))
  rw [exponent_sum] at h
  exact (map_prod Circle.coeHom
    (fun k : Fin n => (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z)) ^
      (if sign k then (2 : ℤ) else -2)) Finset.univ).symm.trans h

theorem norm_productField_outer (sign : Fin n → Bool)
    (z : sphere (0 : Plane) (outerRadius n)) :
    ‖productField sign z‖ = (outerRadial n)^n := by
  rw [productField_outer, norm_mul, Circle.norm_coe, mul_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (outerRadial_pos n)]

theorem denominator_outer (sign : Fin n → Bool)
    (z : sphere (0 : Plane) (outerRadius n)) : denominator sign z = (outerRadial n)^n := by
  rw [denominator, norm_productField_outer]
  exact max_eq_right (one_le_pow₀ (one_le_outerRadial n))

theorem boundedField_outer (sign : Fin n → Bool)
    (z : sphere (0 : Plane) (outerRadius n)) :
    boundedField sign z =
      (((phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z)) ^
        ((-2 : ℤ) * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1)) : Circle) : Plane) := by
  rw [boundedField, productField_outer, denominator_outer]
  have h : ((outerRadial n)^n : Plane) ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr (outerRadial_pos n).ne')
  rw [Complex.ofReal_pow]
  field_simp

theorem normalField_outer (sign : Fin n → Bool) (w : Plane)
    (z : sphere (0 : Plane) (outerRadius n)) :
    normalField sign w z =
      (((phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z)) ^
        (FiniteCorrectedOuterMark.correction sign) : Circle) : Plane) * w := by
  rw [normalField, boundedField_outer, mul_comm]
  rfl

theorem normalSection_outer (sign : Fin n → Bool) (w : NormalDisk)
    (z : sphere (0 : Plane) (outerRadius n)) :
    (normalSection sign w ⟨z, sphere_subset_closedBall z.property⟩ : Plane) =
      (((phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z)) ^
        (FiniteCorrectedOuterMark.correction sign) : Circle) : Plane) * (w : Plane) :=
  normalField_outer sign w z

end Poincare4D.FiniteMarkedSection
