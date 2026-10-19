import Poincare4D.FiniteCorrectedIndex

/-! A finite normal field with the prescribed entire outer-circle rotation.
The roots are moved only outside a ball containing every old zero and hole.
The field is unchanged on that ball; no zero or index claim is an input. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteMarkedSection
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius)
open FiniteCorrectedSection (zeroPoint weight)
open scoped BigOperators
variable {n : ℕ}

def innerRadius (n : ℕ) : ℝ := 4 * (n : ℝ) + 2
def rootCutoff (n : ℕ) (z : Plane) : ℝ := min 1 (max 0 ((outerRadius n - ‖z‖) / 2))

@[fun_prop] theorem continuous_rootCutoff (n : ℕ) : Continuous (rootCutoff n) := by
  unfold rootCutoff
  fun_prop

theorem rootCutoff_nonneg (n : ℕ) (z : Plane) : 0 ≤ rootCutoff n z :=
  le_min (by norm_num) (le_max_left _ _)

theorem rootCutoff_le_one (n : ℕ) (z : Plane) : rootCutoff n z ≤ 1 := min_le_left _ _

theorem rootCutoff_inner {z : Plane} (hz : ‖z‖ ≤ innerRadius n) : rootCutoff n z = 1 := by
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  dsimp [innerRadius, outerRadius] at hz ⊢
  linarith

theorem rootCutoff_outer {z : Plane} (hz : outerRadius n ≤ ‖z‖) : rootCutoff n z = 0 := by
  unfold rootCutoff
  rw [max_eq_left (by linarith)]
  norm_num

theorem zeroPoint_norm_lt_inner (a : Label n) : ‖zeroPoint a‖ < innerRadius n := by
  have hn := norm_add_le (FiniteKinkGeneratorTubes.blockCenter a.1)
    (NormalSectionZeros.zeroPoint a.2)
  have hc : ‖FiniteKinkGeneratorTubes.blockCenter a.1‖ = 4 * (a.1 : ℝ) := by
    rw [FiniteKinkGeneratorTubes.blockCenter, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg a.1.val))]
  rw [hc, NormalSectionZeros.norm_zeroPoint] at hn
  have hk : (a.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast a.1.isLt.le
  change ‖FiniteKinkGeneratorTubes.blockCenter a.1 + NormalSectionZeros.zeroPoint a.2‖ < _
  dsimp [innerRadius]
  linarith

theorem norm_lt_inner_of_hole (a : Label n) {z : Plane}
    (hz : dist z (FiniteKinkPorts.center a) ≤ 3 / 8) : ‖z‖ < innerRadius n := by
  have ht := dist_triangle z (FiniteKinkPorts.center a) 0
  rw [dist_zero_right, dist_zero_right] at ht
  have hc := FiniteKinkPorts.norm_center_le a
  dsimp [innerRadius]
  linarith

theorem weight_zero_outside {z : Plane} (hz : innerRadius n ≤ ‖z‖) : weight n z = 0 := by
  unfold FiniteCorrectedSection.weight
  apply Finset.sum_eq_zero
  intro a _
  by_contra h
  have hd := (FiniteCorrectedSection.beta_pos_iff a z).mp
    (lt_of_le_of_ne (FiniteCorrectedSection.beta_nonneg a z) (Ne.symm h))
  have ht := dist_triangle z (FiniteKinkPorts.center a) 0
  rw [dist_zero_right, dist_zero_right] at ht
  have hc := FiniteKinkPorts.norm_center_le a
  dsimp [innerRadius] at hz
  linarith

def quadratic (k : Fin n) (z : Plane) : Plane :=
  ((z - (rootCutoff n z : Plane) * zeroPoint (k, true)) *
    (z - (rootCutoff n z : Plane) * zeroPoint (k, false))) / 9

def blend (k : Fin n) (z : Plane) : Plane :=
  (1 - (weight n z : Plane)) * quadratic k z + (weight n z : Plane)

def factor (sign : Fin n → Bool) (k : Fin n) (z : Plane) : Plane :=
  KinkyPlumbing.planeTwist (!(sign k)) (blend k z)

def productField (sign : Fin n → Bool) (z : Plane) : Plane := ∏ k : Fin n, factor sign k z
def denominator (sign : Fin n → Bool) (z : Plane) : ℝ := max 1 ‖productField sign z‖
def boundedField (sign : Fin n → Bool) (z : Plane) : Plane :=
  productField sign z / (denominator sign z : Plane)
def normalField (sign : Fin n → Bool) (w z : Plane) : Plane := w * boundedField sign z

@[fun_prop] theorem continuous_quadratic (k : Fin n) : Continuous (quadratic k) := by
  unfold quadratic
  fun_prop
@[fun_prop] theorem continuous_blend (k : Fin n) : Continuous (blend k) := by unfold blend; fun_prop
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
theorem denominator_ne_zero (sign : Fin n → Bool) (z : Plane) : (denominator sign z : Plane) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (denominator_pos sign z).ne'
@[fun_prop] theorem continuous_boundedField (sign : Fin n → Bool) : Continuous (boundedField sign) :=
  (continuous_productField sign).div
    (Complex.continuous_ofReal.comp (continuous_denominator sign)) (denominator_ne_zero sign)
@[fun_prop] theorem continuous_normalField (sign : Fin n → Bool) (w : Plane) : Continuous (normalField sign w) :=
  continuous_const.mul (continuous_boundedField sign)

theorem norm_boundedField_le_one (sign : Fin n → Bool) (z : Plane) : ‖boundedField sign z‖ ≤ 1 := by
  rw [boundedField, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (denominator_pos sign z)]
  exact (div_le_one (denominator_pos sign z)).mpr (le_max_right _ _)

theorem norm_normalField_le (sign : Fin n → Bool) (w z : Plane) : ‖normalField sign w z‖ ≤ ‖w‖ := by
  rw [normalField, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_boundedField_le_one sign z) (norm_nonneg w)).trans_eq (mul_one _)

theorem quadratic_inner (k : Fin n) {z : Plane} (hz : ‖z‖ ≤ innerRadius n) :
    quadratic k z = FiniteCorrectedSection.quadratic k z := by
  rw [quadratic, rootCutoff_inner hz]
  simp only [Complex.ofReal_one, one_mul]
  unfold FiniteCorrectedSection.quadratic NormalSectionLocalIndices.polynomial
  rw [NormalSectionZeros.quadratic_factorization]
  congr 1
  simp only [FiniteCorrectedSection.zeroPoint]
  ring

theorem productField_inner (sign : Fin n → Bool) {z : Plane} (hz : ‖z‖ ≤ innerRadius n) :
    productField sign z = FiniteCorrectedSection.productField sign z := by
  apply Finset.prod_congr rfl
  intro k _
  simp only [factor, blend, quadratic_inner k hz, FiniteCorrectedSection.factor,
    FiniteCorrectedSection.blend]

theorem normalField_inner (sign : Fin n → Bool) (w : Plane) {z : Plane}
    (hz : ‖z‖ ≤ innerRadius n) :
    normalField sign w z = FiniteCorrectedSection.normalField sign w z := by
  simp only [normalField, boundedField, denominator, productField_inner sign hz,
    FiniteCorrectedSection.normalField, FiniteCorrectedSection.boundedField,
    FiniteCorrectedSection.denominator]

theorem normalField_hole (sign : Fin n → Bool) (w : Plane) (a : Label n) {z : Plane}
    (hz : dist z (FiniteKinkPorts.center a) ≤ 3 / 8) : normalField sign w z = w := by
  rw [normalField_inner sign w (norm_lt_inner_of_hole a hz).le]
  exact FiniteCorrectedSection.normalField_hole sign w a hz

theorem quadratic_ne_zero_outside (k : Fin n) {z : Plane} (hz : innerRadius n ≤ ‖z‖) :
    quadratic k z ≠ 0 := by
  have he (b : Bool) : z ≠ (rootCutoff n z : Plane) * zeroPoint (k, b) := by
    intro h
    have hn := congrArg norm h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (rootCutoff_nonneg n z)] at hn
    have hle := mul_le_mul_of_nonneg_right (rootCutoff_le_one n z)
      (norm_nonneg (zeroPoint (k, b)))
    rw [one_mul] at hle
    have hlt := zeroPoint_norm_lt_inner (k, b)
    linarith
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (he true))
    (sub_ne_zero.mpr (he false))) (by norm_num)

theorem factor_ne_zero_outside (sign : Fin n → Bool) (k : Fin n) {z : Plane}
    (hz : innerRadius n ≤ ‖z‖) : factor sign k z ≠ 0 := by
  have hq := quadratic_ne_zero_outside k hz
  have hw := weight_zero_outside hz
  cases hs : sign k <;> simpa [factor, blend, hw, hs, KinkyPlumbing.planeTwist] using hq

theorem normalField_eq_zero_iff (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) (z : Plane) :
    normalField sign w z = 0 ↔ ∃ a : Label n, z = zeroPoint a := by
  by_cases hz : ‖z‖ ≤ innerRadius n
  · rw [normalField_inner sign w hz]
    exact FiniteCorrectedSection.normalField_eq_zero_iff sign w hw z
  · have hout := (lt_of_not_ge hz).le
    have hp : productField sign z ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun k _ => factor_ne_zero_outside sign k hout)
    have hf : normalField sign w z ≠ 0 := mul_ne_zero hw (div_ne_zero hp (denominator_ne_zero sign z))
    have he : ¬ ∃ a : Label n, z = zeroPoint a := by
      rintro ⟨a, rfl⟩
      exact hz (zeroPoint_norm_lt_inner a).le
    exact iff_of_false hf he

theorem normalField_eventuallyEq_old (sign : Fin n → Bool) (w : Plane) (a : Label n) :
    normalField sign w =ᶠ[𝓝 (zeroPoint a)] FiniteCorrectedSection.normalField sign w := by
  have h := continuous_norm.continuousAt.eventually_lt continuousAt_const (zeroPoint_norm_lt_inner a)
  filter_upwards [h] with z hz
  exact normalField_inner sign w hz.le

def normalSection (sign : Fin n → Bool) (w : NormalDisk) :
    C(FiniteKinkCore.SourceDisk n, NormalDisk) where
  toFun x := ⟨normalField sign w x, mem_closedBall_zero_iff.mpr
    ((norm_normalField_le sign w x).trans (mem_closedBall_zero_iff.mp w.property))⟩
  continuous_toFun := ((continuous_normalField sign w).comp continuous_subtype_val).subtype_mk _

theorem continuous_normalSection_joint (sign : Fin n → Bool) :
    Continuous (fun p : FiniteKinkCore.SourceDisk n × NormalDisk => normalSection sign p.2 p.1) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).mul
    ((continuous_boundedField sign).comp (continuous_subtype_val.comp continuous_fst))

theorem normalField_zero (sign : Fin n → Bool) (z : Plane) : normalField sign 0 z = 0 := by
  simp [normalField]

theorem normalField_zero_kinks (sign : Fin 0 → Bool) (w z : Plane) : normalField sign w z = w := by
  simp [normalField, boundedField, denominator, productField]

end Poincare4D.FiniteMarkedSection
