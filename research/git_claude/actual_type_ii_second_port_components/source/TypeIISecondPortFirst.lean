import TypeIISecondPortTarget

/-!
# CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS: the unary first port and the metric toolkit

* **Unary phase.** On a unary port (`n = 1`) the literal sum `phaseLift` over the subsingleton `Fin 1` vanishes, and so
  does `phaseBudget`.
* **The computed angles.** `θ₀(h, b) ≡ −σ_b` with period `2π` (`4π` for `(false, true)`).
* **The normal coordinate and its inverse.** `N ξ = C_s(A⁻¹ · frameInv F cj ξ)` and `J Z = frameMap F cj (A · C_s Z)`
  are mutually inverse on all of `ℂ`. `J` preserves the norm and is an isometry.
* **Distances.** `conjIf`, `diskUinv` and `frameMap` preserve distances. `A + c • ·` scales by `c ≥ 0`, `compW`
  scales by `wtr`, and `hatchMap` is `4 wtr`-Lipschitz in the max metric, since `wtε = 1/32 ≤ 4`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISecondPort

open Set Metric Topology
open Poincare4D.BingShrinking.Whitehead (wtr wtr_pos wtε lq AI AIII frameMap frameInv frameMap_frameInv
  frameInv_frameMap norm_frameMap)
open Poincare4D.ActualDesignOpenCharts (angleH)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf conjIf_conjIf norm_conjIf hatchMap diskUinv)
open Poincare4D.ActualTypeIIRamifiedHatch (phaseLift phaseBudget hatchAlpha sigmaOf)
open Poincare4D.ActualTypeIIComponentDescendant (compW)

/-- On a unary port the literal phase lift vanishes identically. -/
theorem phaseLift_unary {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (hn : n = 1) (v : ℂ) :
    phaseLift sign k v = 0 := by
  unfold phaseLift
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  have hℓ : ℓ = k := Fin.ext (by have := ℓ.isLt; have := k.isLt; omega)
  simp [hℓ]

/-- On a unary port the literal phase budget vanishes. -/
theorem phaseBudget_unary {n : ℕ} (k : Fin n) (hn : n = 1) : phaseBudget k = 0 := by
  unfold phaseBudget
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  have hℓ : ℓ = k := Fin.ext (by have := ℓ.isLt; have := k.isLt; omega)
  simp [hℓ]

/-- **The computed second incoming angle is the unary first angle** `−σ_b`. -/
theorem angle_secondInput (h b : Bool) :
    ((secondInputAngle h b : ℝ) : Real.Angle) = -((sigmaOf b (hatchAlpha h) : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_neg, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  cases h <;> cases b <;> simp only [secondInputAngle, sigmaOf, hatchAlpha, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨2, by push_cast; ring⟩
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨1, by push_cast; ring⟩

theorem frameInv_if (b : Bool) (α : ℝ) (ξ : ℂ) :
    (if b then frameInv (AIII α) true ξ else frameInv (AI α) false ξ) = frameInv (if b then AIII α else AI α) b ξ := by
  cases b <;> rfl

theorem conjIf_sub (s : Bool) (z z' : ℂ) : conjIf s z - conjIf s z' = conjIf s (z - z') := by
  cases s <;> simp [conjIf, map_sub]

theorem frameMap_sub (F : ℝ) (cj : Bool) (z z' : ℂ) : frameMap F cj z - frameMap F cj z' = frameMap F cj (z - z') := by
  unfold frameMap
  cases cj <;> simp [map_sub, mul_sub]

/-- `J (N ξ) = ξ`. -/
theorem J_N (F : ℝ) (cj s : Bool) (A : Circle) (ξ : ℂ) :
    frameMap F cj ((A : ℂ) * conjIf s (conjIf s (((A⁻¹ : Circle) : ℂ) * frameInv F cj ξ))) = ξ := by
  rw [conjIf_conjIf, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul, frameMap_frameInv]

/-- `N (J Z) = Z`. -/
theorem N_J (F : ℝ) (cj s : Bool) (A : Circle) (Z : ℂ) :
    conjIf s (((A⁻¹ : Circle) : ℂ) * frameInv F cj (frameMap F cj ((A : ℂ) * conjIf s Z))) = Z := by
  rw [frameInv_frameMap, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul, conjIf_conjIf]

theorem norm_J (F : ℝ) (cj s : Bool) (A : Circle) (Z : ℂ) : ‖frameMap F cj ((A : ℂ) * conjIf s Z)‖ = ‖Z‖ := by
  rw [norm_frameMap, norm_mul, Circle.norm_coe, one_mul, norm_conjIf]

theorem isometry_J (F : ℝ) (cj s : Bool) (A : Circle) :
    Isometry (fun Z : ℂ => frameMap F cj ((A : ℂ) * conjIf s Z)) := by
  refine Isometry.of_dist_eq fun x y => ?_
  show dist (frameMap F cj ((A : ℂ) * conjIf s x)) (frameMap F cj ((A : ℂ) * conjIf s y)) = dist x y
  rw [dist_eq_norm, dist_eq_norm, frameMap_sub, ← mul_sub, conjIf_sub, norm_J]

theorem dist_conjIf (s : Bool) (x y : ℂ) : dist (conjIf s x) (conjIf s y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, conjIf_sub, norm_conjIf]

theorem dist_diskUinv (s : Bool) (u : Real.Angle) (x y : ℂ) :
    dist (diskUinv s u x) (diskUinv s u y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  unfold diskUinv
  rw [← mul_sub, conjIf_sub, norm_mul, Poincare4D.ActualTypeIIHatchMeridian.norm_angleH_sq, one_mul, norm_conjIf]

theorem dist_compW (b : Bool) (x y : ℂ) : dist (compW b x) (compW b y) = wtr * dist x y := by
  unfold compW
  rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg wtr_pos.le]

/-- The affine normal map `x ↦ A + c • C_m (compW b x)` scales distances by `c · wtr`. -/
theorem dist_inner (A : ℂ) {c : ℝ} (hc : 0 ≤ c) (m b : Bool) (x y : ℂ) :
    dist (A + c • conjIf m (compW b x)) (A + c • conjIf m (compW b y)) = c * wtr * dist x y := by
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hc, dist_conjIf, dist_compW, mul_assoc]

/-- `hatchMap h` is `4 wtr`-Lipschitz in the max metric. -/
theorem dist_hatchMap_le (h : Bool) (x y : ℂ) : dist (hatchMap h x) (hatchMap h y) ≤ 4 * wtr * dist x y := by
  have hw := wtr_pos
  have hre : |x.re - y.re| ≤ dist x y := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have him : |x.im - y.im| ≤ dist x y := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hε0 : 0 ≤ wtε * wtr := by unfold wtε; positivity
  have hε : wtε * wtr ≤ 4 * wtr := by unfold wtε; linarith
  have h4 : (0 : ℝ) ≤ 4 * wtr := by positivity
  have hre' : wtε * wtr * |x.re - y.re| ≤ 4 * wtr * dist x y :=
    (mul_le_mul_of_nonneg_left hre hε0).trans (mul_le_mul_of_nonneg_right hε dist_nonneg)
  have him' : 4 * wtr * |x.im - y.im| ≤ 4 * wtr * dist x y := mul_le_mul_of_nonneg_left him h4
  cases h
  · simp only [hatchMap, Bool.false_eq_true, ↓reduceIte, Poincare4D.ActualTypeIIHatchMeridian.lowMap]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · rw [show (1 / 8 : ℝ) + wtε * wtr * x.re - ((1 / 8 : ℝ) + wtε * wtr * y.re) = wtε * wtr * (x.re - y.re) by ring,
        abs_mul, abs_of_nonneg hε0]
      exact hre'
    · rw [show 4 * wtr * x.im - 4 * wtr * y.im = 4 * wtr * (x.im - y.im) by ring, abs_mul, abs_of_nonneg h4]
      exact him'
  · simp only [hatchMap, ↓reduceIte, Poincare4D.ActualTypeIIHatchMeridian.highMap]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · rw [show 2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * x.re - (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * y.re) =
          -(wtε * wtr * (x.re - y.re)) by ring, abs_neg, abs_mul, abs_of_nonneg hε0]
      exact hre'
    · rw [show -(4 * wtr * x.im) - -(4 * wtr * y.im) = -(4 * wtr * (x.im - y.im)) by ring, abs_neg, abs_mul,
        abs_of_nonneg h4]
      exact him'

end Poincare4D.ActualTypeIISecondPort
