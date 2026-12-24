import Submission.P4D.Port436
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic

noncomputable section

/-! Essential control geometry for Freedman's actual capped cobordism.
The native projection is not used. Standard radial coordinates send every
missing top-face point to infinity. This is only the Euclidean model; the
actual puncture transfer is a separate construction. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology
open scoped ContinuousMap

universe u
variable {X : Type u} [TopologicalSpace X]

/-- The actual subspace formula (X × [0,1)) ∪ (U × {1}). -/
def CappedCylinder (U : Set X) : Set (X × unitInterval) :=
  {z | z.2 < 1 ∨ z.1 ∈ U}

/-- Bottom inclusion into the literal capped subspace. -/
def bottom (U : Set X) : C(X, CappedCylinder U) :=
  ⟨fun x => ⟨(x, 0), Or.inl (by norm_num)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- Top inclusion, whose domain is the actual open cap U. -/
def top (U : Set X) : C(U, CappedCylinder U) :=
  ⟨fun x => ⟨(x.val, 1), Or.inr x.property⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev UnitCap (E : Type*) [NormedAddCommGroup E] := ball (0 : E) 1
abbrev StandardCap (E : Type*) [NormedAddCommGroup E] := CappedCylinder (UnitCap E)

/-- Denominator of the controlled inverse. It vanishes only on deleted top
points, never on the actual capped space. -/
def capDen (z : StandardCap E) : ℝ := 1 - (z.val.2 : ℝ) * min ‖z.val.1‖ 1

omit [NormedSpace ℝ E] in
theorem capDen_pos (z : StandardCap E) : 0 < capDen z := by
  have ht0 := z.val.2.property.1
  have ht1 := z.val.2.property.2
  have hn0 := norm_nonneg z.val.1
  have hm0 : 0 ≤ min ‖z.val.1‖ 1 := le_min hn0 (by norm_num)
  have hm1 : min ‖z.val.1‖ 1 ≤ 1 := min_le_right _ _
  rcases z.property with ht | hx
  · have ht' : (z.val.2 : ℝ) < 1 := ht
    have hprod : (z.val.2 : ℝ) * min ‖z.val.1‖ 1 ≤ (z.val.2 : ℝ) := by nlinarith
    dsimp [capDen]
    linarith
  · have hx' : ‖z.val.1‖ < 1 := mem_ball_zero_iff.mp hx
    have hm : min ‖z.val.1‖ 1 = ‖z.val.1‖ := min_eq_left hx'.le
    dsimp [capDen]
    rw [hm]
    nlinarith

/-- Exact repaired proper inverse candidate. -/
def capRadial (z : StandardCap E) : E := (capDen z)⁻¹ • z.val.1

/-- Continuous product-coordinate inverse, with positive denominator at
both included boundary faces. -/
theorem continuous_capRadial : Continuous (capRadial : StandardCap E → E) := by
  have hd : Continuous (capDen : StandardCap E → ℝ) := by change Continuous (fun z : StandardCap E => 1 - (z.val.2 : ℝ) * min ‖z.val.1‖ 1);fun_prop
  exact (hd.inv₀ (fun z => (capDen_pos z).ne')).smul (by fun_prop)

/-- Inverse coefficient; max selects the two exact radial regimes. -/
def capScale (z : E × unitInterval) : ℝ :=
  max (1 - (z.2 : ℝ)) (1 / (1 + (z.2 : ℝ) * ‖z.1‖))

omit [NormedSpace ℝ E] in
theorem capScale_pos (z : E × unitInterval) : 0 < capScale z := by
  have ht0 : 0 ≤ (z.2 : ℝ) := z.2.property.1
  have hd : 0 < 1 + (z.2 : ℝ) * ‖z.1‖ := by positivity
  exact lt_of_lt_of_le (one_div_pos.mpr hd) (le_max_right _ _)

/-- The inverse radial coordinate really belongs to the capped subspace. -/
def capUnradial (z : E × unitInterval) : StandardCap E :=
  ⟨(capScale z • z.1, z.2), by
    by_cases ht : z.2 < 1
    · exact Or.inl ht
    · have ht1 : z.2 = 1 := le_antisymm z.2.property.2 (le_of_not_gt ht)
      right
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (capScale_pos z).le]
      have hd : 0 < 1 + ‖z.1‖ := by positivity
      have hs : capScale z = 1 / (1 + ‖z.1‖) := by
        simp [capScale, ht1]
        positivity
      rw [hs, one_div_mul_eq_div]
      exact (div_lt_one hd).mpr (by linarith)⟩

/-- Scalar identity behind the repaired radial product coordinates. -/
theorem capScale_capRadial (z : StandardCap E) :
    capScale (capRadial z, z.val.2) = capDen z := by
  let t : ℝ := z.val.2
  let n : ℝ := ‖z.val.1‖
  let d : ℝ := capDen z
  have hd : 0 < d := capDen_pos z
  have ht0 : 0 ≤ t := z.val.2.property.1
  have ht1 : t ≤ 1 := z.val.2.property.2
  have hn0 : 0 ≤ n := norm_nonneg _
  have hnorm : ‖capRadial z‖ = n / d := by
    rw [capRadial, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le]
    exact inv_mul_eq_div _ _
  change max (1 - t) (1 / (1 + t * ‖capRadial z‖)) = d
  rw [hnorm]
  by_cases hn : n ≤ 1
  · have he : d = 1 - t * n := by dsimp [d, capDen];rw [min_eq_left hn]
    have hcalc : 1 / (1 + t * (n / d)) = d := by
      apply (div_eq_iff (by positivity : 1 + t * (n / d) ≠ 0)).mpr
      field_simp
      nlinarith [he]
    rw [hcalc, max_eq_right]
    nlinarith [he]
  · have he : d = 1 - t := by dsimp [d, capDen];rw [min_eq_right (le_of_not_ge hn), mul_one]
    rw [he, max_eq_left]
    have hcalc : 1 / (1 + t * (n / d)) ≤ d := by
      apply (div_le_iff₀ (by positivity : 0 < 1 + t * (n / d))).mpr
      field_simp
      nlinarith [le_of_not_ge hn, he]
    simpa only [he] using hcalc

/-- Opposite scalar identity, also valid at the included top face. -/
theorem capDen_capUnradial (z : E × unitInterval) :
    capDen (capUnradial z) = capScale z := by
  let t : ℝ := z.2
  let n : ℝ := ‖z.1‖
  let s : ℝ := capScale z
  have ht0 : 0 ≤ t := z.2.property.1
  have ht1 : t ≤ 1 := z.2.property.2
  have hn0 : 0 ≤ n := norm_nonneg _
  have hd : 0 < 1 + t * n := by positivity
  have hs : 0 < s := capScale_pos z
  have hnorm : ‖s • z.1‖ = s * n := norm_smul_of_nonneg hs.le _
  change 1 - t * min ‖s • z.1‖ 1 = s
  rw [hnorm]
  by_cases hn : (1 - t) * n ≤ 1
  · have hcomp : 1 - t ≤ 1 / (1 + t * n) := by
      apply (le_div_iff₀ hd).mpr
      nlinarith
    have he : s = 1 / (1 + t * n) := max_eq_right hcomp
    have hsn : s * n ≤ 1 := by rw [he, one_div_mul_eq_div];apply (div_le_one hd).mpr; nlinarith
    rw [min_eq_left hsn, he]
    field_simp
    ring
  · have hcomp : 1 / (1 + t * n) ≤ 1 - t := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [le_of_not_ge hn]
    have he : s = 1 - t := max_eq_left hcomp
    have hsn : 1 ≤ s * n := by rw [he];exact le_of_not_ge hn
    rw [min_eq_right hsn, he]
    ring

/-- The standard capped cobordism is explicitly a cylinder. This Euclidean
model theorem is not the deep product theorem for the original puncture. -/
def standardCapEquiv : StandardCap E ≃ₜ E × unitInterval where
  toFun := fun z => (capRadial z, z.val.2)
  invFun := capUnradial
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change capScale (capRadial z, z.val.2) • capRadial z = z.val.1
      rw [capScale_capRadial, capRadial, smul_smul, mul_inv_cancel₀ (capDen_pos z).ne', one_smul]
    · rfl
  right_inv z := by
    apply Prod.ext
    · change (capDen (capUnradial z))⁻¹ • (capScale z • z.1) = z.1
      rw [capDen_capUnradial, smul_smul, inv_mul_cancel₀ (capScale_pos z).ne', one_smul]
    · rfl
  continuous_toFun := continuous_capRadial.prodMk (by fun_prop)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk _ (by fun_prop)
    apply Continuous.smul _ (by fun_prop)
    change Continuous (fun z : E × unitInterval => max (1 - (z.2 : ℝ)) (1 / (1 + (z.2 : ℝ) * ‖z.1‖)))
    apply Continuous.max (by fun_prop)
    exact continuous_const.div (by fun_prop) (fun z => by
      have ht0 : 0 ≤ (z.2 : ℝ) := z.2.property.1
      positivity)

end Poincare4D.ProperCobordism
