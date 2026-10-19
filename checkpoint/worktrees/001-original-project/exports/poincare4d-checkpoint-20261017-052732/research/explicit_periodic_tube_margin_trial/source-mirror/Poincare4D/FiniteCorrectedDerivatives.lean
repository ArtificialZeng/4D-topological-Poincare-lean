import Poincare4D.FiniteCorrectedZeros

/-! At every genuine zero, the actual bounded cutoff field has a polynomial
product germ. The derivative is a nonzero complex multiple of the single
signed quadratic derivative; no differentiability of the global cutoffs is
assumed or needed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteCorrectedSection
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane)
open FiniteKinkPorts (Label)
open FiniteKinkGeneratorTubes (blockCenter)
open NormalSectionLocalIndices (complexMul normalDerivative)
open scoped BigOperators
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

def polynomialFactor (sign : Fin n → Bool) (k : Fin n) (z : Plane) : Plane :=
  KinkyPlumbing.planeTwist (!(sign k)) (quadratic k z)

def polynomialProduct (sign : Fin n → Bool) (z : Plane) : Plane := ∏ k : Fin n, polynomialFactor sign k z

def remainingProduct (sign : Fin n → Bool) (k : Fin n) (z : Plane) : Plane :=
  ∏ j ∈ Finset.univ.erase k, polynomialFactor sign j z

def coefficient (sign : Fin n → Bool) (w : Plane) (a : Label n) : Plane :=
  w * remainingProduct sign a.1 (zeroPoint a)

def polynomialFactorDerivative (sign : Fin n → Bool) (k : Fin n) (z : Plane) : Plane →L[ℝ] Plane :=
  (KinkyPlumbing.planeTwist (!(sign k))).toContinuousLinearMap.comp
    (complexMul (2 * (z - blockCenter k) / 9))

theorem polynomialProduct_split (sign : Fin n → Bool) (k : Fin n) (z : Plane) :
    polynomialProduct sign z = remainingProduct sign k z * polynomialFactor sign k z := by
  exact (Finset.prod_erase_mul Finset.univ (fun j => polynomialFactor sign j z) (Finset.mem_univ k)).symm

theorem polynomialFactor_eq_zero_iff (sign : Fin n → Bool) (k : Fin n) (z : Plane) :
    polynomialFactor sign k z = 0 ↔ z = zeroPoint (k,false) ∨ z = zeroPoint (k,true) := by
  have ht : polynomialFactor sign k z = 0 ↔ quadratic k z = 0 := by
    cases h : sign k <;> simp [polynomialFactor,h,KinkyPlumbing.planeTwist]
  exact ht.trans (quadratic_eq_zero_iff k z)

theorem polynomialFactor_zero (sign : Fin n → Bool) (a : Label n) :
    polynomialFactor sign a.1 (zeroPoint a) = 0 := by
  apply (polynomialFactor_eq_zero_iff sign a.1 _).mpr
  cases h : a.2
  · exact Or.inl (congrArg zeroPoint (Prod.ext rfl h))
  · exact Or.inr (congrArg zeroPoint (Prod.ext rfl h))

theorem remainingProduct_ne_zero (sign : Fin n → Bool) (a : Label n) :
    remainingProduct sign a.1 (zeroPoint a) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have hja : j ≠ a.1 := (Finset.mem_erase.mp hj).1
  rcases (polynomialFactor_eq_zero_iff sign j _).mp he with he | he
  all_goals exact hja (congrArg Prod.fst (zeroPoint_injective he)).symm

theorem coefficient_ne_zero (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) (a : Label n) :
    coefficient sign w a ≠ 0 := mul_ne_zero hw (remainingProduct_ne_zero sign a)

theorem hasFDerivAt_polynomialFactor (sign : Fin n → Bool) (k : Fin n) (z : Plane) :
    HasFDerivAt (polynomialFactor sign k) (polynomialFactorDerivative sign k z) z := by
  have hq := (NormalSectionLocalIndices.hasFDerivAt_polynomial (z - blockCenter k)).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (blockCenter k))
  have ht := (KinkyPlumbing.planeTwist (!(sign k))).toContinuousLinearMap.hasFDerivAt.comp z hq
  convert ht using 1
  · rfl
  · ext v
    rfl

theorem differentiableAt_remainingProduct (sign : Fin n → Bool) (k : Fin n) (z : Plane) :
    DifferentiableAt ℝ (remainingProduct sign k) z := by
  exact (HasFDerivAt.finsetProd
    (fun j _ => hasFDerivAt_polynomialFactor sign j z)).differentiableAt

theorem weight_eventually_zero (a : Label n) :
    weight n =ᶠ[𝓝 (zeroPoint a)] (fun _ => 0) := by
  have hi : ∀ᶠ z : Plane in 𝓝 (zeroPoint a), (1 / 2 : ℝ) < |z.im| :=
    continuousAt_const.eventually_lt Complex.continuous_im.abs.continuousAt
      (by rw [abs_zeroPoint_im]; norm_num)
  filter_upwards [hi] with z hz
  exact weight_eq_zero_of_im_ge hz.le

theorem productField_eq_polynomial_of_weight_zero (sign : Fin n → Bool) {z : Plane}
    (hz : weight n z = 0) : productField sign z = polynomialProduct sign z := by
  apply Finset.prod_congr rfl
  intro k _
  simp [factor,polynomialFactor,blend,hz]

theorem normalField_eventuallyEq_polynomialProduct (sign : Fin n → Bool) (w : Plane) (a : Label n) :
    normalField sign w =ᶠ[𝓝 (zeroPoint a)] (fun z => w * polynomialProduct sign z) := by
  have hz : productField sign (zeroPoint a) = 0 :=
    (productField_eq_zero_iff sign _).mpr ⟨a,rfl⟩
  have hs : ∀ᶠ z : Plane in 𝓝 (zeroPoint a), ‖productField sign z‖ < 1 :=
    (continuous_productField sign).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [hz]; norm_num)
  filter_upwards [weight_eventually_zero a,hs] with z hw hsmall
  simp only [normalField,boundedField,denominator,max_eq_left hsmall.le,
    Complex.ofReal_one,div_one]
  rw [productField_eq_polynomial_of_weight_zero sign hw]

theorem hasFDerivAt_normalField_zero (sign : Fin n → Bool) (w : Plane) (a : Label n) :
    HasFDerivAt (normalField sign w)
      (normalDerivative (sign a.1) (coefficient sign w a) (NormalSectionZeros.zeroPoint a.2))
      (zeroPoint a) := by
  have hg := (differentiableAt_remainingProduct sign a.1 (zeroPoint a)).hasFDerivAt.const_mul w
  have hq := hasFDerivAt_polynomialFactor sign a.1 (zeroPoint a)
  have hp : HasFDerivAt (fun z => w * polynomialProduct sign z)
      (coefficient sign w a • polynomialFactorDerivative sign a.1 (zeroPoint a)) (zeroPoint a) := by
    convert hg.mul hq using 1
    · funext z
      rw [polynomialProduct_split sign a.1]
      exact (mul_assoc _ _ _).symm
    · rw [polynomialFactor_zero,zero_smul,add_zero]
      rfl
  have hd : coefficient sign w a • polynomialFactorDerivative sign a.1 (zeroPoint a) =
      normalDerivative (sign a.1) (coefficient sign w a) (NormalSectionZeros.zeroPoint a.2) := by
    ext v
    simp [polynomialFactorDerivative,normalDerivative,complexMul,zeroPoint,
      ContinuousLinearMap.comp_apply]
  rw [hd] at hp
  exact hp.congr_of_eventuallyEq (normalField_eventuallyEq_polynomialProduct sign w a)

theorem det_normalField_zero (sign : Fin n → Bool) (w : Plane) (a : Label n) :
    (fderiv ℝ (normalField sign w) (zeroPoint a)).toLinearMap.det =
      if sign a.1 then ‖coefficient sign w a‖^2 / 9 else -(‖coefficient sign w a‖^2 / 9) := by
  rw [(hasFDerivAt_normalField_zero sign w a).fderiv]
  have hz : NormalSectionZeros.zeroPoint a.2 = NormalSectionLocalIndices.zeroPoint a.2 := by
    cases a.2 <;> rfl
  rw [hz]
  exact NormalSectionLocalIndices.det_normalDerivative_zero (sign a.1) a.2 _

theorem det_normalField_zero_ne (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) (a : Label n) :
    (fderiv ℝ (normalField sign w) (zeroPoint a)).toLinearMap.det ≠ 0 := by
  have hp : 0 < ‖coefficient sign w a‖^2 / 9 :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (coefficient_ne_zero sign w hw a))) (by norm_num)
  rw [det_normalField_zero]
  cases sign a.1 <;> simp [ne_of_gt hp]

theorem sign_det_normalField_zero (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) (a : Label n) :
    (SignType.sign (fderiv ℝ (normalField sign w) (zeroPoint a)).toLinearMap.det : ℤ) =
      if sign a.1 then 1 else -1 := by
  have hp : 0 < ‖coefficient sign w a‖^2 / 9 :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (coefficient_ne_zero sign w hw a))) (by norm_num)
  rw [det_normalField_zero]
  cases sign a.1
  · simp [sign_neg (neg_lt_zero.mpr hp)]
  · simp [sign_pos hp]

end Poincare4D.FiniteCorrectedSection
