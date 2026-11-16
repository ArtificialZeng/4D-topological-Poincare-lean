import B2SBirthPatch
noncomputable section
set_option autoImplicit false
namespace Poincare4D.B2S

/-- Axial partial derivative of the product-cutoff birth. -/
def productSlopeX (s0 s1 t u du v : ℝ) : ℝ :=
  3*t^2+s0-(s0+s1)*(u+t*du)*v

/-- Absolute derivative control suffices in the axial transition region. -/
theorem product_axial_lower {a c s0 s1 t u du v : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1)
    (hta : a ≤ |t|) (ht2 : |t| ≤ 2*a)
    (hu : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hdu : |du| ≤ c/a) :
    3*a^2-s1-2*c*(s0+s1) ≤ productSlopeX s0 s1 t u du v := by
  have htSq : a^2 ≤ t^2 := by nlinarith [sq_abs t]
  have hmul : |t*du| ≤ 2*c := by
    rw [abs_mul]
    calc |t| * |du| ≤ (2*a)*(c/a) := mul_le_mul ht2 hdu (abs_nonneg _) (by positivity)
         _ = 2*c := by field_simp
  have htd : t*du ≤ 2*c := (le_abs_self _).trans hmul
  have hprod : (u+t*du)*v ≤ 1+2*c := by
    calc (u+t*du)*v ≤ (1+2*c)*v := mul_le_mul_of_nonneg_right (by linarith) hv0
         _ ≤ (1+2*c)*1 := mul_le_mul_of_nonneg_left hv1 (by positivity)
         _ = 1+2*c := mul_one _
  have hscaled := mul_le_mul_of_nonneg_left hprod (add_nonneg hs0 hs1)
  unfold productSlopeX
  nlinarith

/-- Multiplicative form of s0+s1 <= a²/(1+2c), with a strict safety margin. -/
theorem product_axial_positive {a c s0 s1 t u du v : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1)
    (hta : a ≤ |t|) (ht2 : |t| ≤ 2*a)
    (hu : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hdu : |du| ≤ c/a)
    (hsmall : (1+2*c)*(s0+s1) ≤ a^2) :
    0 < productSlopeX s0 s1 t u du v := by
  have hlow := product_axial_lower ha hc hs0 hs1 hta ht2 hu hv0 hv1 hdu
  have hapos : 0 < a^2 := sq_pos_of_pos ha
  nlinarith

/-- An explicit common positive choice for both parameters. -/
def smallBirthParameter (a R c : ℝ) : ℝ :=
  min (a^2/(16*(1+2*c))) (R^2/(16*a*c))

theorem smallBirthParameter_pos {a R c : ℝ} (ha : 0 < a) (hR : 0 < R) (hc : 0 < c) :
    0 < smallBirthParameter a R c := by
  unfold smallBirthParameter
  positivity

theorem smallBirthParameter_axial {a R c : ℝ}
    (_ha : 0 < a) (_hR : 0 < R) (hc : 0 < c) :
    (1+2*c)*(smallBirthParameter a R c+smallBirthParameter a R c) ≤ a^2 := by
  have hs := min_le_left (a^2/(16*(1+2*c))) (R^2/(16*a*c))
  have hd : 0 < 16*(1+2*c) := by positivity
  have hbound := (le_div_iff₀ hd).mp hs
  unfold smallBirthParameter
  nlinarith [sq_nonneg a]
end Poincare4D.B2S
