import LocalArcCrossingAtlasTarget

/-!
# CL-ACTUAL-LOCAL-ARC-CROSSING-CHART, CP2 leaf: global injectivity of the regularized collar

`localArcCollarInj_holds : localArcCollarInjTarget`.

Suppose `collarReal p = collarReal p'` with both parameters over the local arc, `|Re ζ|, |Im ζ| < 1/16` and depth
in `[0, 1/16)`.
1. The radii are `≥ normalRadius − d > 0`. Their norms agree, so the radial bijection gives `σ = σ'` and `d = d'`.
2. Cancelling the positive radii, the phases agree modulo `2π`: `a₁' = a₁ + 2πk` and `a₂' = a₂ + 2πl`
   (`Circle.exp_eq_exp`).
3. The angle inverse reads back `Im ζ = a₂ + εa₁ − c`. Since `|Im ζ − Im ζ'| < 1/8 < 2π`, we get `l + εk = 0`, so
   `Im ζ = Im ζ'`.
4. Then `θ' = θ + 2πk`. For the regularized base map `θ − σ = s + Re ζ/2 + const` in both kink cases (`cB_diff`).
   The longitudinal times lie in an interval of length `≤ π + 1/4` and `|Re ζ − Re ζ'|/2 < 1/16`, so `k = 0`.
5. The angle data now agree. The regularized angle and base inverses recover `(s, Re ζ)`, and `s` determines `τ`.

Hence two crossing charts of the same child preserve the exact `τ`, `ζ` and depth.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

/-- The base map shifts `θ − σ` by the longitudinal time. -/
theorem cB_diff (negative : Bool) (p : (ℝ × ℂ) × ℝ) :
    (cB negative p).2 - (cB negative p).1 = cS negative p + p.1.2.re / 2 + (if negative then 0 else Real.pi / 2) := by
  cases negative
  · simp only [cB, collarBase, Bool.false_eq_true, ite_false]; ring
  · simp only [cB, collarBase, ite_true]; ring

theorem cS_mem (negative : Bool) {p : (ℝ × ℂ) × ℝ} (hτ : p.1.1 ∈ Ioo (0 : ℝ) (1 / 2)) :
    leftParameter negative < cS negative p ∧ cS negative p < rightParameter negative := by
  rw [cS_eq]
  have hRL := right_sub_left_pos negative
  constructor <;> nlinarith [hτ.1, hτ.2]

theorem right_sub_left_lt (negative : Bool) : rightParameter negative - leftParameter negative ≤ Real.pi + 1 / 4 := by
  have hπ := Real.pi_pos
  cases negative <;> simp [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter, gap_val] <;>
    linarith

theorem int_eq_zero_of_abs {k : ℤ} {c : ℝ} (hc : |(k : ℝ) * (2 * Real.pi)| < c) (hc2 : c ≤ 2 * Real.pi) : k = 0 := by
  have hπ := Real.pi_pos
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)] at hc
  have h1 : |(k : ℝ)| < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have : |k| < 1 := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.mp this

/-- **The regularized collar is globally injective over the local arc (frozen `localArcCollarInjTarget`).** -/
theorem localArcCollarInj_holds : localArcCollarInjTarget := by
  intro negative p p' hτ hτ' hu hv hu' hv' hd hd16 hd' hd16' heq
  have hnR : normalRadius = 1 / 8 := rfl
  -- radii
  obtain ⟨r1, r2, -⟩ := collarRadius_bounds hd (cA negative p).1
  obtain ⟨r1', r2', -⟩ := collarRadius_bounds hd' (cA negative p').1
  rw [hnR] at r1 r2 r1' r2'
  have p1 : 0 < collarRadius1 p.2 (cA negative p).1 := by linarith
  have p2 : 0 < collarRadius2 p.2 (cA negative p).1 := by linarith
  have p1' : 0 < collarRadius1 p'.2 (cA negative p').1 := by linarith
  have p2' : 0 < collarRadius2 p'.2 (cA negative p').1 := by linarith
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  rw [collarReal_eq, collarReal_eq] at e1 e2
  simp only at e1 e2
  have n1 := congrArg norm e1
  have n2 := congrArg norm e2
  rw [norm_polar p1.le, norm_polar p1'.le] at n1
  rw [norm_polar p2.le, norm_polar p2'.le] at n2
  -- sigma and depth agree
  have hrad := collarRadialInv_radius (cA negative p).1 p.2
  rw [n1, n2, collarRadialInv_radius] at hrad
  have hσ : (cA negative p').1 = (cA negative p).1 := (Prod.mk.inj hrad).1
  have hdd : p'.2 = p.2 := (Prod.mk.inj hrad).2
  -- phases agree up to 2π
  have hexp : ∀ {r a a' : ℝ}, 0 < r → r • (Circle.exp a : ℂ) = r • (Circle.exp a' : ℂ) → Circle.exp a = Circle.exp a' :=
    fun hr h => Circle.ext (smul_right_injective ℂ hr.ne' h)
  rw [← hσ, ← hdd] at e1 e2
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (hexp (by rw [hdd, hσ]; exact p1) e1)
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.mp (hexp (by rw [hdd, hσ]; exact p2) e2)
  -- the angle inverse reads back θ and Im ζ
  have hA := collarAngleInv_angle negative p.2 ((cB negative p).1, (cB negative p).2, p.1.2.im)
  have hA' := collarAngleInv_angle negative p'.2 ((cB negative p').1, (cB negative p').2, p'.1.2.im)
  have hvp : (cA negative p).2.2 + epsilon negative * (cA negative p).2.1 - phaseConstant negative = p.1.2.im :=
    congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hA
  have hvp' : (cA negative p').2.2 + epsilon negative * (cA negative p').2.1 - phaseConstant negative = p'.1.2.im :=
    congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hA'
  have hθp : (cA negative p).2.1 - epsilon negative * smoothWeight p.2 (cA negative p).1 *
      ((cA negative p).2.2 + epsilon negative * (cA negative p).2.1 - phaseConstant negative) = (cB negative p).2 :=
    congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hA
  have hθp' : (cA negative p').2.1 - epsilon negative * smoothWeight p'.2 (cA negative p').1 *
      ((cA negative p').2.2 + epsilon negative * (cA negative p').2.1 - phaseConstant negative) = (cB negative p').2 :=
    congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hA'
  have hσB : (cB negative p).1 = (cA negative p).1 := rfl
  have hσB' : (cB negative p').1 = (cA negative p').1 := rfl
  -- the transverse imaginary parts force l = -ε k
  have hπ := Real.pi_pos
  have h2π := Real.two_le_pi
  have hεk : l + (if negative then -k else k) = 0 := by
    have hdiff : p.1.2.im - p'.1.2.im = ((l + (if negative then -k else k) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [← hvp, ← hvp', hk, hl]
      cases negative <;> simp [epsilon] <;> ring
    apply int_eq_zero_of_abs (c := 1 / 8) _ (by linarith)
    rw [← hdiff]
    rw [abs_lt] at hv hv' ⊢
    constructor <;> linarith [hv.1, hv.2, hv'.1, hv'.2]
  have himv : p.1.2.im = p'.1.2.im := by
    rw [← hvp, ← hvp', hk, hl]
    have hl' : (l : ℝ) = -(if negative then -k else k : ℤ) := by exact_mod_cast eq_neg_of_add_eq_zero_left hεk
    rw [hl']
    cases negative
    · simp [epsilon]; ring
    · simp [epsilon]
  -- θ shifts by 2πk, hence so does the longitudinal time
  have hθ : (cB negative p).2 - (cB negative p').2 = (k : ℝ) * (2 * Real.pi) := by
    rw [← hθp, ← hθp', hvp, hvp', himv, hdd, hσ, hk]
    ring
  have hdiffB := cB_diff negative p
  have hdiffB' := cB_diff negative p'
  have hsσ : (cB negative p).1 = (cB negative p').1 := by rw [hσB, hσB', hσ]
  have hk0 : k = 0 := by
    have hs := cS_mem negative hτ
    have hs' := cS_mem negative hτ'
    have hRL := right_sub_left_lt negative
    have hshift : (k : ℝ) * (2 * Real.pi) = (cS negative p - cS negative p') + (p.1.2.re - p'.1.2.re) / 2 := by
      rw [← hθ]; linarith
    apply int_eq_zero_of_abs (c := Real.pi + 1 / 4 + 1 / 16) _ (by linarith)
    rw [hshift, abs_lt]
    rw [abs_lt] at hu hu'
    constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
  subst hk0
  have hl0 : l = 0 := by simpa using hεk
  subst hl0
  simp only [Int.cast_zero, zero_mul, add_zero] at hk hl
  -- the angle data agree, hence the base data, hence the parameters
  have hcA : cA negative p = cA negative p' := Prod.ext hσ.symm (Prod.ext hk hl)
  have hcB : cB negative p = cB negative p' := by
    have h1 : collarAngleInv negative p.2 (cA negative p) = ((cB negative p).1, (cB negative p).2, p.1.2.im) :=
      collarAngleInv_angle negative p.2 _
    have h2 : collarAngleInv negative p'.2 (cA negative p') = ((cB negative p').1, (cB negative p').2, p'.1.2.im) :=
      collarAngleInv_angle negative p'.2 _
    rw [hcA, show p.2 = p'.2 from hdd.symm] at h1
    have h := h1.symm.trans h2
    exact Prod.ext (congrArg (fun x : ℝ × ℝ × ℝ => x.1) h) (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) h)
  have hsu : (cS negative p, p.1.2.re) = (cS negative p', p'.1.2.re) := by
    have h3 : collarBaseInv negative p.2 (cB negative p) = (cS negative p, p.1.2.re) := collarBaseInv_base negative p.2 _
    have h4 : collarBaseInv negative p'.2 (cB negative p') = (cS negative p', p'.1.2.re) :=
      collarBaseInv_base negative p'.2 _
    rw [hcB, show p.2 = p'.2 from hdd.symm] at h3
    exact h3.symm.trans h4
  have hs : cS negative p = cS negative p' := congrArg Prod.fst hsu
  have hre : p.1.2.re = p'.1.2.re := congrArg Prod.snd hsu
  have hτeq : p.1.1 = p'.1.1 := by
    rw [cS_eq, cS_eq] at hs
    have hRL := (right_sub_left_pos negative).ne'
    have : 2 * p.1.1 * (rightParameter negative - leftParameter negative) =
        2 * p'.1.1 * (rightParameter negative - leftParameter negative) := by linarith
    have := mul_right_cancel₀ hRL this
    linarith
  exact Prod.ext (Prod.ext hτeq (Complex.ext hre himv)) hdd.symm

end Poincare4D.ThreeStageSmoothAtlas
