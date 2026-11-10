import TypeIIRamifiedNormalPhaseBounds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE: the whole-ball varying-rotation normal inverse

The input is abstract: a constant frame angle `F`, the bits `cj` (arc tag) and `s` (port sign), and a real angle
`σ : B → ℝ` with `|σ ξ − σ ξ′| ≤ dist ξ ξ′ / 128`. Put

  `N ξ = C_s (e(σ ξ)⁻² · frameInv F cj ξ)` and `J_σ₀ Z = frameMap F cj (e(σ₀)² · C_s Z)`.

* **The chord.** `‖e(σ)² − e(σ′)²‖ ≤ 2 |σ − σ′|` (`Real.norm_exp_I_mul_ofReal_sub_one_le`).
* **Bi-Lipschitz.** `N` is `31/32`–`33/32` bi-Lipschitz on `B`, because the unit factor moves by at most
  `‖ξ′‖ · 2 |σ − σ′| ≤ dist / 32`.
* **Surjectivity.** For each `Z ∈ B`, `ξ ↦ J_{σ ξ} Z` is a `1/32`-contraction of the complete ball `B`. Its fixed
  point `ξ*` has `N ξ* = Z` (pointwise `N_σ ∘ J_σ = id`).
* **The homeomorphism.** `N` is a continuous bijection of the compact ball (`homeoOfEquivCompactToT2`), with
  `32/31`-Lipschitz inverse and exact inverse identity `ξ = J_{σ ξ} (N ξ)`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedFirstNormal

open Set Metric Topology
open Poincare4D.BingShrinking.Whitehead (frameMap frameInv frameMap_frameInv frameInv_frameMap norm_frameMap
  norm_frameInv)
open Poincare4D.ActualDesignOpenCharts (angleH)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf conjIf_conjIf norm_conjIf)
open Poincare4D.ActualTypeIISecondPort (J_N N_J norm_J conjIf_sub frameMap_sub)

/-- The squared chart unit at a real angle. -/
theorem sqUnit_eq (σ : ℝ) :
    (((angleH ((σ : ℝ) : Real.Angle)) ^ 2 : Circle) : ℂ) = Complex.exp (((2 * σ : ℝ) : ℂ) * Complex.I) := by
  rw [Poincare4D.ActualDesignOpenCharts.angleH_apply, Real.Angle.toCircle_coe, Circle.coe_pow, Circle.coe_exp,
    ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- **The chord**: `‖e(σ)² − e(σ′)²‖ ≤ 2 |σ − σ′|`. -/
theorem sqUnit_dist (σ σ' : ℝ) :
    ‖(((angleH ((σ : ℝ) : Real.Angle)) ^ 2 : Circle) : ℂ) - (((angleH ((σ' : ℝ) : Real.Angle)) ^ 2 : Circle) : ℂ)‖ ≤
      2 * |σ - σ'| := by
  rw [sqUnit_eq, sqUnit_eq]
  have e : Complex.exp (((2 * σ : ℝ) : ℂ) * Complex.I) - Complex.exp (((2 * σ' : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * σ' : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((2 * (σ - σ') : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The inverse squared unit is the conjugate, with the same chord bound. -/
theorem invSqUnit_dist (σ σ' : ℝ) :
    ‖((((angleH ((σ : ℝ) : Real.Angle)) ^ 2)⁻¹ : Circle) : ℂ) -
      ((((angleH ((σ' : ℝ) : Real.Angle)) ^ 2)⁻¹ : Circle) : ℂ)‖ ≤ 2 * |σ - σ'| := by
  rw [Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, ← map_sub, Complex.norm_conj]
  exact sqUnit_dist σ σ'

theorem frameInv_sub (F : ℝ) (cj : Bool) (z z' : ℂ) : frameInv F cj z - frameInv F cj z' = frameInv F cj (z - z') := by
  unfold frameInv
  cases cj <;> simp [map_sub, mul_sub]

variable (F : ℝ) (cj s : Bool) (σ : closedBall (0 : ℂ) 2 → ℝ)

/-- The varying-rotation normal map. -/
def normalMap (ξ : closedBall (0 : ℂ) 2) : ℂ :=
  conjIf s (((((angleH ((σ ξ : ℝ) : Real.Angle)) ^ 2)⁻¹ : Circle) : ℂ) * frameInv F cj ξ)

/-- The rotation inverse at a frozen angle `σ₀`. -/
def frozenInv (σ₀ : ℝ) (Z : ℂ) : ℂ :=
  frameMap F cj ((((angleH ((σ₀ : ℝ) : Real.Angle)) ^ 2 : Circle) : ℂ) * conjIf s Z)

theorem norm_normalMap (ξ : closedBall (0 : ℂ) 2) : ‖normalMap F cj s σ ξ‖ = ‖(ξ : ℂ)‖ := by
  unfold normalMap
  rw [norm_conjIf, norm_mul, Circle.norm_coe, one_mul, norm_frameInv]

theorem norm_frozenInv (σ₀ : ℝ) (Z : ℂ) : ‖frozenInv F cj s σ₀ Z‖ = ‖Z‖ := norm_J _ _ _ _ Z

/-- The exact pointwise inverse identity `ξ = J_{σ ξ} (N ξ)`. -/
theorem frozenInv_normalMap (ξ : closedBall (0 : ℂ) 2) :
    frozenInv F cj s (σ ξ) (normalMap F cj s σ ξ) = ξ := J_N _ _ _ _ _

theorem normalMap_frozenInv (ξ : closedBall (0 : ℂ) 2) (Z : ℂ) (hξ : (ξ : ℂ) = frozenInv F cj s (σ ξ) Z) :
    normalMap F cj s σ ξ = Z := by
  unfold normalMap
  rw [hξ]
  exact N_J _ _ _ _ Z

variable {σ}

/-- **Bi-Lipschitz**, `31/32`–`33/32`. -/
theorem normalMap_bilip (hσ : ∀ ξ ξ' : closedBall (0 : ℂ) 2, |σ ξ - σ ξ'| ≤ (1 / 128 : ℝ) * dist ξ ξ')
    (ξ ξ' : closedBall (0 : ℂ) 2) :
    (31 / 32 : ℝ) * dist ξ ξ' ≤ dist (normalMap F cj s σ ξ) (normalMap F cj s σ ξ') ∧
      dist (normalMap F cj s σ ξ) (normalMap F cj s σ ξ') ≤ (33 / 32 : ℝ) * dist ξ ξ' := by
  set u : ℂ := ((((angleH ((σ ξ : ℝ) : Real.Angle)) ^ 2)⁻¹ : Circle) : ℂ)
  set u' : ℂ := ((((angleH ((σ ξ' : ℝ) : Real.Angle)) ^ 2)⁻¹ : Circle) : ℂ)
  have hu : ‖u‖ = 1 := Circle.norm_coe _
  have hw : ‖frameInv F cj ξ - frameInv F cj ξ'‖ = dist ξ ξ' := by
    rw [frameInv_sub, norm_frameInv, Subtype.dist_eq, dist_eq_norm]
  have hw' : ‖frameInv F cj ξ'‖ ≤ 2 := by rw [norm_frameInv]; exact mem_closedBall_zero_iff.1 ξ'.2
  have huu : ‖u - u'‖ ≤ (1 / 64 : ℝ) * dist ξ ξ' := by
    refine (invSqUnit_dist (σ ξ) (σ ξ')).trans ?_
    linarith [hσ ξ ξ']
  have hd : dist (normalMap F cj s σ ξ) (normalMap F cj s σ ξ') =
      ‖u * (frameInv F cj ξ - frameInv F cj ξ') + (u - u') * frameInv F cj ξ'‖ := by
    unfold normalMap
    rw [dist_eq_norm, conjIf_sub, norm_conjIf]
    congr 1
    ring
  have h1 : ‖u * (frameInv F cj ξ - frameInv F cj ξ')‖ = dist ξ ξ' := by rw [norm_mul, hu, one_mul, hw]
  have h2 : ‖(u - u') * frameInv F cj ξ'‖ ≤ (1 / 32 : ℝ) * dist ξ ξ' := by
    rw [norm_mul]
    calc ‖u - u'‖ * ‖frameInv F cj ξ'‖ ≤ (1 / 64 : ℝ) * dist ξ ξ' * 2 :=
          mul_le_mul huu hw' (norm_nonneg _) (by positivity)
      _ = (1 / 32 : ℝ) * dist ξ ξ' := by ring
  rw [hd]
  constructor
  · have := norm_sub_norm_le (u * (frameInv F cj ξ - frameInv F cj ξ') + (u - u') * frameInv F cj ξ')
      ((u - u') * frameInv F cj ξ')
    rw [add_sub_cancel_right, h1] at this
    have h3 := norm_add_le (u * (frameInv F cj ξ - frameInv F cj ξ') + (u - u') * frameInv F cj ξ')
      (-((u - u') * frameInv F cj ξ'))
    rw [norm_neg, add_neg_cancel_right, h1] at h3
    linarith
  · have := norm_add_le (u * (frameInv F cj ξ - frameInv F cj ξ')) ((u - u') * frameInv F cj ξ')
    rw [h1] at this
    linarith

/-- **The contraction** `ξ ↦ J_{σ ξ} Z` of the whole ball. -/
theorem frozen_contract (hσ : ∀ ξ ξ' : closedBall (0 : ℂ) 2, |σ ξ - σ ξ'| ≤ (1 / 128 : ℝ) * dist ξ ξ')
    (Z : closedBall (0 : ℂ) 2) (ξ ξ' : closedBall (0 : ℂ) 2) :
    dist (frozenInv F cj s (σ ξ) Z) (frozenInv F cj s (σ ξ') Z) ≤ (1 / 32 : ℝ) * dist ξ ξ' := by
  unfold frozenInv
  rw [dist_eq_norm, frameMap_sub, norm_frameMap, ← sub_mul, norm_mul, norm_conjIf]
  have hZ := mem_closedBall_zero_iff.1 Z.2
  calc ‖(((angleH ((σ ξ : ℝ) : Real.Angle)) ^ 2 : Circle) : ℂ) - (((angleH ((σ ξ' : ℝ) : Real.Angle)) ^ 2 : Circle) : ℂ)‖ *
        ‖(Z : ℂ)‖ ≤ (2 * ((1 / 128 : ℝ) * dist ξ ξ')) * 2 :=
        mul_le_mul ((sqUnit_dist _ _).trans (by linarith [hσ ξ ξ'])) hZ (norm_nonneg _) (by positivity)
    _ = (1 / 32 : ℝ) * dist ξ ξ' := by ring

/-- **The whole-ball native normal homeomorphism.** -/
theorem normal_homeo (hσ : ∀ ξ ξ' : closedBall (0 : ℂ) 2, |σ ξ - σ ξ'| ≤ (1 / 128 : ℝ) * dist ξ ξ') :
    ∃ N : closedBall (0 : ℂ) 2 ≃ₜ closedBall (0 : ℂ) 2,
      (∀ ξ, (N ξ : ℂ) = normalMap F cj s σ ξ) ∧
      (∀ ξ ξ', (31 / 32 : ℝ) * dist ξ ξ' ≤ dist (N ξ) (N ξ') ∧ dist (N ξ) (N ξ') ≤ (33 / 32 : ℝ) * dist ξ ξ') ∧
      (∀ Z Z', dist (N.symm Z) (N.symm Z') ≤ (32 / 31 : ℝ) * dist Z Z') ∧
      (∀ Z, ((N.symm Z : closedBall (0 : ℂ) 2) : ℂ) = frozenInv F cj s (σ (N.symm Z)) Z) := by
  have : CompactSpace (closedBall (0 : ℂ) 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 2)
  have : CompleteSpace (closedBall (0 : ℂ) 2) := isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty (closedBall (0 : ℂ) 2) := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩
  let f : closedBall (0 : ℂ) 2 → closedBall (0 : ℂ) 2 := fun ξ =>
    ⟨normalMap F cj s σ ξ, by rw [mem_closedBall_zero_iff, norm_normalMap]; exact mem_closedBall_zero_iff.1 ξ.2⟩
  have hdist : ∀ ξ ξ', dist (f ξ) (f ξ') = dist (normalMap F cj s σ ξ) (normalMap F cj s σ ξ') :=
    fun ξ ξ' => Subtype.dist_eq _ _
  have hinj : Function.Injective f := by
    intro ξ ξ' he
    have h0 := (normalMap_bilip F cj s hσ ξ ξ').1
    rw [← hdist, he, dist_self] at h0
    exact dist_le_zero.1 (by linarith [dist_nonneg (x := ξ) (y := ξ')])
  have hsurj : Function.Surjective f := by
    intro Z
    let T : closedBall (0 : ℂ) 2 → closedBall (0 : ℂ) 2 := fun ξ =>
      ⟨frozenInv F cj s (σ ξ) Z, by rw [mem_closedBall_zero_iff, norm_frozenInv]; exact mem_closedBall_zero_iff.1 Z.2⟩
    have hT : ContractingWith (1 / 32) T := by
      refine ⟨by rw [div_lt_one (by norm_num)]; norm_num, LipschitzWith.of_dist_le_mul fun ξ ξ' => ?_⟩
      rw [Subtype.dist_eq]
      simpa using frozen_contract F cj s hσ Z ξ ξ'
    set ξs := ContractingWith.fixedPoint T hT
    have hfix : T ξs = ξs := ContractingWith.fixedPoint_isFixedPt (f := T) hT
    refine ⟨ξs, Subtype.ext ?_⟩
    exact normalMap_frozenInv F cj s σ ξs Z (congrArg Subtype.val hfix).symm
  have hcont : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨33 / 32, by norm_num⟩) fun ξ ξ' => ?_).continuous
    rw [hdist]
    exact (normalMap_bilip F cj s hσ ξ ξ').2
  let N : closedBall (0 : ℂ) 2 ≃ₜ closedBall (0 : ℂ) 2 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hcont
  have hN : ∀ ξ, N ξ = f ξ := fun _ => rfl
  refine ⟨N, fun ξ => rfl, fun ξ ξ' => ?_, fun Z Z' => ?_, fun Z => ?_⟩
  · rw [hN, hN, hdist]; exact normalMap_bilip F cj s hσ ξ ξ'
  · have h := (normalMap_bilip F cj s hσ (N.symm Z) (N.symm Z')).1
    rw [← hdist, ← hN, ← hN, N.apply_symm_apply, N.apply_symm_apply] at h
    linarith
  · have h1 := frozenInv_normalMap F cj s σ (N.symm Z)
    have h2 : normalMap F cj s σ (N.symm Z) = Z := by
      rw [← congrArg Subtype.val (N.apply_symm_apply Z)]; rfl
    rw [h2] at h1
    exact h1.symm

end Poincare4D.ActualTypeIIRamifiedFirstNormal
