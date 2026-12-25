import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalGeomData5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Kink-Framed Inner Whitney Discs, Double-Tubed Nullhomotopic
Clifford Duals, Unconditional Step 3 Assembly, and Nonempty `κ = Unit` Non-Vacuity

This module completes Parts 2D, 3, and 4 of the unconditional BKKPR Chapter 20 Step 3 bridge,
building on `BKKPR20_Step3_UnconditionalGeomData5D` and `BKKPR20_Step3_OuterCollarsAndDualsBuild5D`:

1. **Part 2D — Smooth `S¹ → S¹` Winding Calculus, `kinkMap` `∓2` Framing Twist, `Spin(4)` Parity,
   Kink Insertion, Upper-Triangular Gram-Schmidt Boundary Splice, and Radial Fiber Ramp**:
   - Exact calculus-based `windingInt` for `C¹` `2π`-periodic loops `ℝ → S¹` (`angleLift`,
     homotopy invariance, additivity under `SO(2)` multiplication, inner-product positivity,
     disc vanishing, annulus invariance, and zero-winding smooth angle lift on an annulus).
   - `kinkMap_householder_transition_winding`: exact winding `-2` (`s = true`) / `+2` (`s = false`)
     of the `SO(2)` transition between `(houseP1, houseP2)` and `(houseN1, houseN2)` on `‖p‖ = 1/2`.
   - `spin4_rot23_closed_lift_iff_even`: explicit `Spin(4) = S³ × S³` quaternion parity criterion.
   - `exists_cinfFramedDisc_rel_inward_collar_4d`: unconditionally produces genuine
     `CInfFramedDisc (C.b_int k)` satisfying every `disc_*` field of `BKKPR20Step34AnnularGeomData`
     and unique transverse intersection with `C.φ k ∘ thinSuperEllipsoidSphere4D m (1/4096)`.

2. **Part 3 — Constructive Annular Parallel Pushoffs, Annular Smooth Framed Necks, Explicit
   3-Stage Nullhomotopy Contraction (`doubleTubed_to_cinfFramedSphere_4d`), and End-to-End Assembly**:
   - Self-contained annular framed sphere operations (`AnnularCInfFramedSphere.shiftFrame`,
     `reverseOrient`, `exists_oppositeSign_annular_parallelPushoff_pair_4d`,
     `AnnularSmoothFramedNeckData`, `SolidCapAnnularNeckData`, `doubleTube_algebraic_duality_annular_4d`).
   - `doubleTubed_nullhomotopic_4d` & `doubleTubed_to_cinfFramedSphere_4d`: explicit 3-stage
     nullhomotopy contraction upgrading ANY double-tubed Clifford dual `L #_{N₁} gPos #_{N₂} gNeg`
     (even for non-nullhomotopic partner spheres `G`!) into a genuine `CInfFramedSphere M K_W`.
   - `exists_annularGeomData_of_smoothOuterCollarSystem_and_necks_4d` & direct Step 5 chaining.

3. **Part 4 — Nonempty `κ = Unit` Non-Vacuity Witness & `#print axioms` Verification**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 2D — Smooth `S¹ → S¹` Winding Calculus & `kinkMap` `∓2` Normal Frame Twist -/

section Part2DWindingAndKinkTwist

/-- Complex product on unit vectors in `Euc 2`: `(p₀ q₀ - p₁ q₁, p₀ q₁ + p₁ q₀)`. -/
def unitCircleProd (p q : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![p 0 * q 0 - p 1 * q 1, p 0 * q 1 + p 1 * q 0]

/-- Complex conjugate on `Euc 2`: `(p₀, -p₁)`. -/
def unitCircleConj (p : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![p 0, -p 1]

/-- Unit vector `(cos θ, sin θ)` in `Euc 2`. -/
def euc2Unit (θ : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

lemma euc2Unit_norm_sq (θ : ℝ) : (euc2Unit θ 0) ^ 2 + (euc2Unit θ 1) ^ 2 = 1 := by
  simp only [euc2Unit, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Real.cos_sq_add_sin_sq θ

lemma euc2Unit_norm (θ : ℝ) : ‖euc2Unit θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [euc2Unit_norm_sq, Real.sqrt_one]

lemma unitCircleProd_euc2Unit (α β : ℝ) :
    unitCircleProd (euc2Unit α) (euc2Unit β) = euc2Unit (α + β) := by
  ext i; fin_cases i
  · change Real.cos α * Real.cos β - Real.sin α * Real.sin β = Real.cos (α + β)
    exact (Real.cos_add α β).symm
  · change Real.cos α * Real.sin β + Real.sin α * Real.cos β = Real.sin (α + β)
    linarith [Real.sin_add α β]

lemma unitCircleConj_euc2Unit (α : ℝ) :
    unitCircleConj (euc2Unit α) = euc2Unit (-α) := by
  ext i; fin_cases i
  · change Real.cos α = Real.cos (-α); exact (Real.cos_neg α).symm
  · change -Real.sin α = Real.sin (-α); exact (Real.sin_neg α).symm

lemma unitCircleProd_norm_sq {p q : Euc 2}
    (hp : p 0 ^ 2 + p 1 ^ 2 = 1) (hq : q 0 ^ 2 + q 1 ^ 2 = 1) :
    unitCircleProd p q 0 ^ 2 + unitCircleProd p q 1 ^ 2 = 1 := by
  simp only [unitCircleProd, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (q 0 ^ 2 + q 1 ^ 2) * hp + hq

lemma unitCircleConj_norm_sq {p : Euc 2} (hp : p 0 ^ 2 + p 1 ^ 2 = 1) :
    unitCircleConj p 0 ^ 2 + unitCircleConj p 1 ^ 2 = 1 := by
  simp only [unitCircleConj, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

lemma contDiff_unitCircleProd : ContDiff ℝ ∞ (fun pq : Euc 2 × Euc 2 => unitCircleProd pq.1 pq.2) := by
  have hc0 : ContDiff ℝ ∞ (fun pq : Euc 2 × Euc 2 => pq.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
  have hc1 : ContDiff ℝ ∞ (fun pq : Euc 2 × Euc 2 => pq.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
  have hd0 : ContDiff ℝ ∞ (fun pq : Euc 2 × Euc 2 => pq.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hd1 : ContDiff ℝ ∞ (fun pq : Euc 2 × Euc 2 => pq.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
    fin_cases i
    · exact (hc0.mul hd0).sub (hc1.mul hd1)
    · exact (hc0.mul hd1).add (hc1.mul hd0))

lemma contDiff_unitCircleConj : ContDiff ℝ ∞ unitCircleConj := by
  have hc0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
    fin_cases i
    · exact hc0
    · exact hc1.neg)

lemma contDiff_euc2Unit : ContDiff ℝ ∞ euc2Unit :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin)

/-- Angular velocity `q₀ q₁' - q₁ q₀'` of a curve `q : ℝ → Euc 2`. -/
def angVel (q : ℝ → Euc 2) (t : ℝ) : ℝ :=
  q t 0 * deriv (fun s => q s 1) t - q t 1 * deriv (fun s => q s 0) t

/-- Smooth angle lift `θ(t) = θ₀ + ∫₀ᵗ (q₀ q₁' - q₁ q₀') dτ` of a `C¹` unit-norm curve `q : ℝ → Euc 2`. -/
def angleLift (q : ℝ → Euc 2) (θ₀ : ℝ) (t : ℝ) : ℝ :=
  θ₀ + ∫ τ in (0 : ℝ)..t, angVel q τ

lemma continuous_angVel {q : ℝ → Euc 2} (hq : ContDiff ℝ 1 q) : Continuous (angVel q) := by
  have h0 : ContDiff ℝ 1 (fun t => q t 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hq
  have h1 : ContDiff ℝ 1 (fun t => q t 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hq
  exact (h0.continuous.mul (h1.continuous_deriv le_rfl)).sub (h1.continuous.mul (h0.continuous_deriv le_rfl))

lemma hasDerivAt_angleLift {q : ℝ → Euc 2} (hq : ContDiff ℝ 1 q) (θ₀ t : ℝ) :
    HasDerivAt (angleLift q θ₀) (angVel q t) t := by
  have hc := continuous_angVel hq
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact hi.const_add θ₀

/-- Every unit vector `v ∈ Euc 2` equals `euc2Unit θ₀` for some `θ₀ ∈ ℝ`. -/
lemma exists_euc2Unit_eq {v : Euc 2} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    ∃ θ₀ : ℝ, euc2Unit θ₀ = v := by
  refine ⟨Complex.arg ⟨v 0, v 1⟩, ?_⟩
  have hn : ‖(⟨v 0, v 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = 1
    rw [hv, Real.sqrt_one]
  ext i; fin_cases i
  · change Real.cos (Complex.arg ⟨v 0, v 1⟩) = v 0
    have h := Complex.cos_arg (show (⟨v 0, v 1⟩ : ℂ) ≠ 0 from fun h0 => by
      have := congrArg norm h0; rw [hn, norm_zero] at this; exact one_ne_zero this)
    rw [hn, div_one] at h; exact h
  · change Real.sin (Complex.arg ⟨v 0, v 1⟩) = v 1
    have h := Complex.sin_arg (⟨v 0, v 1⟩ : ℂ)
    rw [hn, div_one] at h; exact h

/-- Exact angle-lift identity: for ANY `C¹` unit-norm curve `q : ℝ → Euc 2` with `q 0 = euc2Unit θ₀`,
`q t = euc2Unit (angleLift q θ₀ t)` identically for ALL `t : ℝ`! -/
theorem euc2Unit_angleLift_eq {q : ℝ → Euc 2} (hq : ContDiff ℝ 1 q)
    (hunit : ∀ t, q t 0 ^ 2 + q t 1 ^ 2 = 1) {θ₀ : ℝ} (h0 : q 0 = euc2Unit θ₀) (t : ℝ) :
    euc2Unit (angleLift q θ₀ t) = q t := by
  let θ := angleLift q θ₀
  have hθd : ∀ s, HasDerivAt θ (angVel q s) s := hasDerivAt_angleLift hq θ₀
  have h0c : ContDiff ℝ 1 (fun s => q s 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hq
  have h1c : ContDiff ℝ 1 (fun s => q s 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hq
  have hd0 : ∀ s, HasDerivAt (fun x => q x 0) (deriv (fun x => q x 0) s) s := fun s =>
    (h0c.differentiable one_ne_zero s).hasDerivAt
  have hd1 : ∀ s, HasDerivAt (fun x => q x 1) (deriv (fun x => q x 1) s) s := fun s =>
    (h1c.differentiable one_ne_zero s).hasDerivAt
  have horth : ∀ s, q s 0 * deriv (fun x => q x 0) s + q s 1 * deriv (fun x => q x 1) s = 0 := fun s => by
    have hsq : HasDerivAt (fun x => q x 0 ^ 2 + q x 1 ^ 2)
        (2 * q s 0 * deriv (fun x => q x 0) s + 2 * q s 1 * deriv (fun x => q x 1) s) s := by
      have ha := ((hd0 s).pow 2).congr_deriv (by ring : 2 * q s 0 ^ (2 - 1) * deriv (fun x => q x 0) s = 2 * q s 0 * deriv (fun x => q x 0) s)
      have hb := ((hd1 s).pow 2).congr_deriv (by ring : 2 * q s 1 ^ (2 - 1) * deriv (fun x => q x 1) s = 2 * q s 1 * deriv (fun x => q x 1) s)
      exact ha.add hb
    have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s 1
    have hfun : (fun x => q x 0 ^ 2 + q x 1 ^ 2) = fun _ => (1 : ℝ) := funext hunit
    rw [hfun] at hsq
    linarith [hsq.unique hconst]
  let A : ℝ → ℝ := fun s => q s 0 * Real.cos (θ s) + q s 1 * Real.sin (θ s)
  let B : ℝ → ℝ := fun s => -q s 0 * Real.sin (θ s) + q s 1 * Real.cos (θ s)
  have hAd : ∀ s, HasDerivAt A 0 s := fun s => by
    have hcos : HasDerivAt (fun x => Real.cos (θ x)) (-Real.sin (θ s) * angVel q s) s :=
      (Real.hasDerivAt_cos (θ s)).comp s (hθd s)
    have hsin : HasDerivAt (fun x => Real.sin (θ x)) (Real.cos (θ s) * angVel q s) s :=
      (Real.hasDerivAt_sin (θ s)).comp s (hθd s)
    refine (((hd0 s).mul hcos).add ((hd1 s).mul hsin)).congr_deriv ?_
    unfold angVel
    linear_combination (Real.cos (θ s) * q s 0 + Real.sin (θ s) * q s 1) * horth s -
      (Real.cos (θ s) * deriv (fun x => q x 0) s + Real.sin (θ s) * deriv (fun x => q x 1) s) *
        hunit s
  have hBd : ∀ s, HasDerivAt B 0 s := fun s => by
    have hcos : HasDerivAt (fun x => Real.cos (θ x)) (-Real.sin (θ s) * angVel q s) s :=
      (Real.hasDerivAt_cos (θ s)).comp s (hθd s)
    have hsin : HasDerivAt (fun x => Real.sin (θ x)) (Real.cos (θ s) * angVel q s) s :=
      (Real.hasDerivAt_sin (θ s)).comp s (hθd s)
    refine ((((hd0 s).fun_neg).mul hsin).add ((hd1 s).mul hcos)).congr_deriv ?_
    unfold angVel
    linear_combination (Real.cos (θ s) * q s 1 - Real.sin (θ s) * q s 0) * horth s -
      (Real.cos (θ s) * deriv (fun x => q x 1) s - Real.sin (θ s) * deriv (fun x => q x 0) s) *
        hunit s
  have hAeq : A t = A 0 := is_const_of_deriv_eq_zero
    (fun s => (hAd s).differentiableAt) (fun s => (hAd s).deriv) t 0
  have hBeq : B t = B 0 := is_const_of_deriv_eq_zero
    (fun s => (hBd s).differentiableAt) (fun s => (hBd s).deriv) t 0
  have hθ0 : θ 0 = θ₀ := by simp [θ, angleLift]
  have hq0_0 : q 0 0 = Real.cos θ₀ := by rw [h0]; rfl
  have hq0_1 : q 0 1 = Real.sin θ₀ := by rw [h0]; rfl
  have hA1 : A t = 1 := by
    rw [hAeq]; dsimp only [A]; rw [hθ0, hq0_0, hq0_1]
    have := Real.cos_sq_add_sin_sq θ₀; nlinarith
  have hB0 : B t = 0 := by
    rw [hBeq]; dsimp only [B]; rw [hθ0, hq0_0, hq0_1]; ring
  have hcs := Real.cos_sq_add_sin_sq (θ t)
  ext i; fin_cases i
  · change Real.cos (θ t) = q t 0
    dsimp only [A, B] at hA1 hB0
    linear_combination -Real.cos (θ t) * hA1 + Real.sin (θ t) * hB0 + q t 0 * hcs
  · change Real.sin (θ t) = q t 1
    dsimp only [A, B] at hA1 hB0
    linear_combination -Real.sin (θ t) * hA1 - Real.cos (θ t) * hB0 + q t 1 * hcs

/-- Real-valued winding integral `(1 / 2π) ∫₀^{2π} (q₀ q₁' - q₁ q₀') dt` of a curve `q : ℝ → Euc 2`. -/
def windingReal (q : ℝ → Euc 2) : ℝ :=
  (∫ τ in (0 : ℝ)..(2 * Real.pi), angVel q τ) / (2 * Real.pi)

/-- Integer winding number `round (windingReal q)` of a `C¹` `2π`-periodic unit-norm loop. -/
def windingInt (q : ℝ → Euc 2) : ℤ :=
  round (windingReal q)

lemma exists_int_eq_windingReal {q : ℝ → Euc 2} (hq : ContDiff ℝ 1 q)
    (hunit : ∀ t, q t 0 ^ 2 + q t 1 ^ 2 = 1) (hper : q (2 * Real.pi) = q 0) :
    ∃ d : ℤ, windingReal q = (d : ℝ) := by
  obtain ⟨θ₀, hθ₀⟩ := exists_euc2Unit_eq (hunit 0)
  have h2pi := euc2Unit_angleLift_eq hq hunit hθ₀.symm (2 * Real.pi)
  rw [hper, ← hθ₀] at h2pi
  have hcos : Real.cos (angleLift q θ₀ (2 * Real.pi)) = Real.cos θ₀ :=
    congrArg (fun v : Euc 2 => v 0) h2pi
  have hsin : Real.sin (angleLift q θ₀ (2 * Real.pi)) = Real.sin θ₀ :=
    congrArg (fun v : Euc 2 => v 1) h2pi
  have hdiff_cos : Real.cos (angleLift q θ₀ (2 * Real.pi) - θ₀) = 1 := by
    rw [Real.cos_sub, hcos, hsin]; have := Real.cos_sq_add_sin_sq θ₀; linarith
  have hcos_iff := (Real.cos_eq_one_iff _).mp hdiff_cos
  rcases hcos_iff with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  unfold windingReal
  have hsub : angleLift q θ₀ (2 * Real.pi) - θ₀ = ∫ τ in (0 : ℝ)..(2 * Real.pi), angVel q τ := by
    simp [angleLift]
  rw [← hsub, ← hd]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

lemma windingInt_cast_eq {q : ℝ → Euc 2} (hq : ContDiff ℝ 1 q)
    (hunit : ∀ t, q t 0 ^ 2 + q t 1 ^ 2 = 1) (hper : q (2 * Real.pi) = q 0) :
    (windingInt q : ℝ) = windingReal q := by
  obtain ⟨d, hd⟩ := exists_int_eq_windingReal hq hunit hper
  unfold windingInt
  rw [hd, round_intCast]

lemma windingReal_euc2Unit_comp {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) :
    windingReal (fun t => euc2Unit (θ t)) = (θ (2 * Real.pi) - θ 0) / (2 * Real.pi) := by
  have hvel : ∀ t, angVel (fun s => euc2Unit (θ s)) t = deriv θ t := fun t => by
    have hdθ : HasDerivAt θ (deriv θ t) t := (hθ.differentiable one_ne_zero t).hasDerivAt
    have hd0 : HasDerivAt (fun s => euc2Unit (θ s) 0) (-Real.sin (θ t) * deriv θ t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t hdθ
    have hd1 : HasDerivAt (fun s => euc2Unit (θ s) 1) (Real.cos (θ t) * deriv θ t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t hdθ
    unfold angVel
    rw [hd0.deriv, hd1.deriv]
    change Real.cos (θ t) * (Real.cos (θ t) * deriv θ t) -
      Real.sin (θ t) * (-Real.sin (θ t) * deriv θ t) = deriv θ t
    have hcs := Real.cos_sq_add_sin_sq (θ t)
    linear_combination deriv θ t * hcs
  unfold windingReal
  simp_rw [hvel]
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hθ.differentiable one_ne_zero t)
    ((hθ.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi))]

lemma windingInt_euc2Unit_linear (k : ℤ) (φ : ℝ) :
    windingInt (fun t => euc2Unit ((k : ℝ) * t + φ)) = k := by
  have hθ : ContDiff ℝ 1 (fun t : ℝ => (k : ℝ) * t + φ) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hq : ContDiff ℝ 1 (fun t => euc2Unit ((k : ℝ) * t + φ)) :=
    (contDiff_euc2Unit.of_le (by simp)).comp hθ
  have hper : euc2Unit ((k : ℝ) * (2 * Real.pi) + φ) = euc2Unit ((k : ℝ) * 0 + φ) := by
    have harg : (k : ℝ) * (2 * Real.pi) + φ = ((k : ℝ) * 0 + φ) + k * (2 * Real.pi) := by ring
    rw [harg]
    ext i; fin_cases i
    · change Real.cos (((k : ℝ) * 0 + φ) + k * (2 * Real.pi)) = Real.cos ((k : ℝ) * 0 + φ)
      exact Real.cos_add_int_mul_two_pi _ k
    · change Real.sin (((k : ℝ) * 0 + φ) + k * (2 * Real.pi)) = Real.sin ((k : ℝ) * 0 + φ)
      exact Real.sin_add_int_mul_two_pi _ k
  have hcast := windingInt_cast_eq hq (fun t => euc2Unit_norm_sq _) hper
  rw [windingReal_euc2Unit_comp hθ] at hcast
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrhs : (((k : ℝ) * (2 * Real.pi) + φ) - ((k : ℝ) * 0 + φ)) / (2 * Real.pi) = (k : ℝ) := by
    field_simp [hpi]; ring
  rw [hrhs] at hcast
  exact Int.cast_injective hcast

lemma windingInt_const {v : Euc 2} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    windingInt (fun _ => v) = 0 := by
  obtain ⟨θ₀, rfl⟩ := exists_euc2Unit_eq hv
  have h := windingInt_euc2Unit_linear 0 θ₀
  simpa using h

lemma windingInt_mul {p q : ℝ → Euc 2}
    (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
    (hp_u : ∀ t, p t 0 ^ 2 + p t 1 ^ 2 = 1) (hq_u : ∀ t, q t 0 ^ 2 + q t 1 ^ 2 = 1)
    (hp_per : p (2 * Real.pi) = p 0) (hq_per : q (2 * Real.pi) = q 0) :
    windingInt (fun t => unitCircleProd (p t) (q t)) = windingInt p + windingInt q := by
  obtain ⟨α₀, hα₀⟩ := exists_euc2Unit_eq (hp_u 0)
  obtain ⟨β₀, hβ₀⟩ := exists_euc2Unit_eq (hq_u 0)
  let α := angleLift p α₀
  let β := angleLift q β₀
  have hα_c1 : ContDiff ℝ 1 α := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hasDerivAt_angleLift hp α₀ t).differentiableAt, ?_⟩
    have hda : deriv α = angVel p := funext fun t => (hasDerivAt_angleLift hp α₀ t).deriv
    rw [hda]; exact continuous_angVel hp
  have hβ_c1 : ContDiff ℝ 1 β := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hasDerivAt_angleLift hq β₀ t).differentiableAt, ?_⟩
    have hdb : deriv β = angVel q := funext fun t => (hasDerivAt_angleLift hq β₀ t).deriv
    rw [hdb]; exact continuous_angVel hq
  have hfun : (fun t => unitCircleProd (p t) (q t)) = fun t => euc2Unit (α t + β t) := by
    funext t
    rw [← euc2Unit_angleLift_eq hp hp_u hα₀.symm t, ← euc2Unit_angleLift_eq hq hq_u hβ₀.symm t,
      unitCircleProd_euc2Unit]
  have hpq_c1 : ContDiff ℝ 1 (fun t => unitCircleProd (p t) (q t)) :=
    (contDiff_unitCircleProd.of_le (by simp)).comp (hp.prodMk hq)
  have hpq_per : unitCircleProd (p (2 * Real.pi)) (q (2 * Real.pi)) = unitCircleProd (p 0) (q 0) := by
    rw [hp_per, hq_per]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add, windingInt_cast_eq hpq_c1 (fun t => unitCircleProd_norm_sq (hp_u t) (hq_u t)) hpq_per,
    windingInt_cast_eq hp hp_u hp_per, windingInt_cast_eq hq hq_u hq_per]
  rw [hfun, windingReal_euc2Unit_comp (hα_c1.add hβ_c1)]
  have hα_sub : α (2 * Real.pi) - α 0 = ∫ τ in (0 : ℝ)..(2 * Real.pi), angVel p τ := by
    simp [α, angleLift]
  have hβ_sub : β (2 * Real.pi) - β 0 = ∫ τ in (0 : ℝ)..(2 * Real.pi), angVel q τ := by
    simp [β, angleLift]
  unfold windingReal
  rw [← hα_sub, ← hβ_sub]
  ring

lemma windingInt_conj {q : ℝ → Euc 2}
    (hq : ContDiff ℝ 1 q) (hq_u : ∀ t, q t 0 ^ 2 + q t 1 ^ 2 = 1) (hq_per : q (2 * Real.pi) = q 0) :
    windingInt (fun t => unitCircleConj (q t)) = -windingInt q := by
  have hprod : (fun t => unitCircleProd (q t) (unitCircleConj (q t))) = fun _ => euc2Unit 0 := by
    funext t; ext i; fin_cases i
    · change q t 0 * q t 0 - q t 1 * (-q t 1) = Real.cos 0
      rw [Real.cos_zero]; nlinarith [hq_u t]
    · change q t 0 * (-q t 1) + q t 1 * q t 0 = Real.sin 0
      rw [Real.sin_zero]; ring
  have hqc : ContDiff ℝ 1 (fun t => unitCircleConj (q t)) :=
    (contDiff_unitCircleConj.of_le (by simp)).comp hq
  have hmul := windingInt_mul hq hqc
    hq_u (fun t => unitCircleConj_norm_sq (hq_u t)) hq_per (by rw [hq_per])
  rw [hprod, windingInt_const (euc2Unit_norm_sq 0)] at hmul
  linarith

/-- **Homotopy Invariance of `windingInt`**:
For any `C¹` 1-parameter family `H : ℝ × ℝ → Euc 2` (`(s, t) ↦ H (s, t)`) of unit-norm
`2π`-periodic loops, `windingInt (H 0) = windingInt (H 1)`! -/
theorem windingInt_homotopy_invariant {H : ℝ × ℝ → Euc 2}
    (hH : ContDiff ℝ 1 H)
    (hunit : ∀ s t, H (s, t) 0 ^ 2 + H (s, t) 1 ^ 2 = 1)
    (hper : ∀ s, H (s, 2 * Real.pi) = H (s, 0)) :
    windingInt (fun t => H (0, t)) = windingInt (fun t => H (1, t)) := by
  let w : ℝ → ℝ := fun s => windingReal (fun t => H (s, t))
  -- Joint continuity of `angVel (H s) t` on `ℝ × ℝ`
  have hH0 : ContDiff ℝ 1 (fun p : ℝ × ℝ => H p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hH
  have hH1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => H p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hH
  have hdt0_cont : Continuous (fun p : ℝ × ℝ => deriv (fun t => H (p.1, t) 0) p.2) := by
    have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => H q 0) p (0, 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp (hH0.continuous_fderiv one_ne_zero)
    refine hfd.congr fun p => ?_
    have hcomp : HasDerivAt (fun t : ℝ => H (p.1, t) 0)
        (fderiv ℝ (fun q : ℝ × ℝ => H q 0) p (0, 1)) p.2 := by
      have h1 : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (hH0.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 h1
    exact hcomp.deriv.symm
  have hdt1_cont : Continuous (fun p : ℝ × ℝ => deriv (fun t => H (p.1, t) 1) p.2) := by
    have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => H q 1) p (0, 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp (hH1.continuous_fderiv one_ne_zero)
    refine hfd.congr fun p => ?_
    have hcomp : HasDerivAt (fun t : ℝ => H (p.1, t) 1)
        (fderiv ℝ (fun q : ℝ × ℝ => H q 1) p (0, 1)) p.2 := by
      have h1 : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (hH1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 h1
    exact hcomp.deriv.symm
  have hvel_cont : Continuous (fun p : ℝ × ℝ => angVel (fun t => H (p.1, t)) p.2) :=
    (hH0.continuous.mul hdt1_cont).sub (hH1.continuous.mul hdt0_cont)
  -- Continuity of `w` on `[0, 1]` via uniform continuity of `angVel` on `[0, 1] × [0, 2π]`
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) 1) := by
    have hK_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    have huc := hK_cpt.uniformContinuousOn_of_continuous hvel_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    intro s₀ hs₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
    have hdiff : w s - w s₀ =
        (∫ τ in (0 : ℝ)..(2 * Real.pi),
          (angVel (fun t => H (s, t)) τ - angVel (fun t => H (s₀, t)) τ)) / (2 * Real.pi) := by
      have hcs : ∀ s', Continuous (fun τ => angVel (fun t => H (s', t)) τ) := fun s' =>
        hvel_cont.comp (continuous_const.prodMk continuous_id)
      unfold w windingReal
      rw [← sub_div, intervalIntegral.integral_sub
        ((hcs s).intervalIntegrable _ _) ((hcs s₀).intervalIntegrable _ _)]
    rw [Real.dist_eq, hdiff, abs_div, abs_of_pos h2pi_pos, div_lt_iff₀ h2pi_pos]
    have hbd : ‖∫ τ in (0 : ℝ)..(2 * Real.pi),
        (angVel (fun t => H (s, t)) τ - angVel (fun t => H (s₀, t)) τ)‖ ≤
        (ε / 2) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      rw [Set.uIoc_of_le (le_of_lt h2pi_pos)] at hτ
      have hτ_mem : τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hτ.1, hτ.2⟩
      have hp_dist : dist ((s, τ) : ℝ × ℝ) (s₀, τ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      have hval := hδ (s, τ) ⟨hs, hτ_mem⟩ (s₀, τ) ⟨hs₀, hτ_mem⟩ hp_dist
      rw [Real.dist_eq] at hval
      exact le_of_lt (by simpa [Real.norm_eq_abs] using hval)
    rw [sub_zero, abs_of_pos h2pi_pos, Real.norm_eq_abs] at hbd
    nlinarith
  have hw_int : ∀ s : ℝ, ∃ d : ℤ, w s = (d : ℝ) := fun s =>
    exists_int_eq_windingReal (hH.comp (contDiff_const.prodMk contDiff_id)) (hunit s) (hper s)
  -- Continuous integer-valued function on `[0, 1]` is constant via IVT!
  have hw_eq : w 0 = w 1 := by
    by_contra hne
    obtain ⟨d₀, hd₀⟩ := hw_int 0
    obtain ⟨d₁, hd₁⟩ := hw_int 1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmid : (d₀ : ℝ) + 1 / 2 ∈ Set.Icc (w 0) (w 1) := by
        rw [hd₀, hd₁]; constructor
        · linarith
        · have : d₀ + 1 ≤ d₁ := by exact_mod_cast (show (d₀ : ℤ) < d₁ by exact_mod_cast (by linarith : (d₀ : ℝ) < d₁))
          have : (d₀ : ℝ) + 1 ≤ d₁ := by exact_mod_cast this
          linarith
      obtain ⟨s, hs, hws⟩ := intermediate_value_Icc zero_le_one hw_cont hmid
      obtain ⟨ds, hds⟩ := hw_int s
      rw [hds] at hws
      have h2 : (2 * ds : ℤ) = 2 * d₀ + 1 := by
        have : ((2 * ds : ℤ) : ℝ) = ((2 * d₀ + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_injective this
      omega
    · have hmid : (d₁ : ℝ) + 1 / 2 ∈ Set.Icc (w 1) (w 0) := by
        rw [hd₀, hd₁]; constructor
        · linarith
        · have : d₁ + 1 ≤ d₀ := by exact_mod_cast (show (d₁ : ℤ) < d₀ by exact_mod_cast (by linarith : (d₁ : ℝ) < d₀))
          have : (d₁ : ℝ) + 1 ≤ d₀ := by exact_mod_cast this
          linarith
      obtain ⟨s, hs, hws⟩ := intermediate_value_Icc' zero_le_one hw_cont hmid
      obtain ⟨ds, hds⟩ := hw_int s
      rw [hds] at hws
      have h2 : (2 * ds : ℤ) = 2 * d₁ + 1 := by
        have : ((2 * ds : ℤ) : ℝ) = ((2 * d₁ + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_injective this
      omega
  have hHs : ∀ s, ContDiff ℝ 1 (fun t => H (s, t)) := fun s =>
    hH.comp (contDiff_const.prodMk contDiff_id)
  apply Int.cast_injective (α := ℝ)
  rw [windingInt_cast_eq (hHs 0) (hunit 0) (hper 0),
    windingInt_cast_eq (hHs 1) (hunit 1) (hper 1)]
  exact hw_eq

/-- Smooth globally-defined ramp `s ↦ sin²(π s / 2)` taking values in `[0, 1]` on all of `ℝ`,
with `0 ↦ 0` and `1 ↦ 1`. -/
def trigClamp01 (s : ℝ) : ℝ :=
  Real.sin (Real.pi / 2 * s) ^ 2

lemma trigClamp01_zero : trigClamp01 0 = 0 := by simp [trigClamp01]

lemma trigClamp01_one : trigClamp01 1 = 1 := by simp [trigClamp01]

lemma trigClamp01_mem_Icc (s : ℝ) : trigClamp01 s ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨sq_nonneg _, by
    have := Real.sin_sq_le_one (Real.pi / 2 * s)
    simpa [trigClamp01] using this⟩

lemma contDiff_trigClamp01 : ContDiff ℝ ∞ trigClamp01 :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2

/-- If two `C¹` `2π`-periodic unit-norm loops `p, q : ℝ → Euc 2` satisfy `0 < p t 0 * q t 0 + p t 1 * q t 1`
for all `t` (never antipodal, in fact acute angle everywhere), then `windingInt p = windingInt q`. -/
theorem windingInt_eq_of_inner_pos {p q : ℝ → Euc 2}
    (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
    (hp_u : ∀ t, p t 0 ^ 2 + p t 1 ^ 2 = 1) (hq_u : ∀ t, q t 0 ^ 2 + q t 1 ^ 2 = 1)
    (hp_per : p (2 * Real.pi) = p 0) (hq_per : q (2 * Real.pi) = q 0)
    (hpos : ∀ t, 0 < p t 0 * q t 0 + p t 1 * q t 1) :
    windingInt p = windingInt q := by
  let v : ℝ × ℝ → Euc 2 := fun st => (1 - trigClamp01 st.1) • p st.2 + trigClamp01 st.1 • q st.2
  have hv_c1 : ContDiff ℝ 1 v := by
    have hα : ContDiff ℝ 1 (fun st : ℝ × ℝ => trigClamp01 st.1) :=
      (contDiff_trigClamp01.of_le (by simp)).comp contDiff_fst
    exact ((contDiff_const.sub hα).smul (hp.comp contDiff_snd)).add
      (hα.smul (hq.comp contDiff_snd))
  have hv_sq_pos : ∀ st : ℝ × ℝ, 0 < v st 0 ^ 2 + v st 1 ^ 2 := fun st => by
    obtain ⟨h0, h1⟩ := trigClamp01_mem_Icc st.1
    set a := trigClamp01 st.1
    have hcalc : v st 0 ^ 2 + v st 1 ^ 2 =
        (1 - a) ^ 2 * (p st.2 0 ^ 2 + p st.2 1 ^ 2) +
        a ^ 2 * (q st.2 0 ^ 2 + q st.2 1 ^ 2) +
        2 * (1 - a) * a * (p st.2 0 * q st.2 0 + p st.2 1 * q st.2 1) := by
      simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hcalc, hp_u st.2, hq_u st.2]
    have hnonneg : 0 ≤ 2 * (1 - a) * a * (p st.2 0 * q st.2 0 + p st.2 1 * q st.2 1) := by
      have ha1 : 0 ≤ 1 - a := by linarith
      have hpq := le_of_lt (hpos st.2)
      positivity
    nlinarith [sq_nonneg (2 * a - 1)]
  let H : ℝ × ℝ → Euc 2 := fun st => (Real.sqrt (v st 0 ^ 2 + v st 1 ^ 2))⁻¹ • v st
  have hH_c1 : ContDiff ℝ 1 H := by
    have hv0 : ContDiff ℝ 1 (fun st => v st 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv_c1
    have hv1 : ContDiff ℝ 1 (fun st => v st 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv_c1
    have hsq : ContDiff ℝ 1 (fun st => v st 0 ^ 2 + v st 1 ^ 2) := (hv0.pow 2).add (hv1.pow 2)
    have hsqrt : ContDiff ℝ 1 (fun st => Real.sqrt (v st 0 ^ 2 + v st 1 ^ 2)) :=
      hsq.sqrt (fun st => ne_of_gt (hv_sq_pos st))
    have hinv : ContDiff ℝ 1 (fun st => (Real.sqrt (v st 0 ^ 2 + v st 1 ^ 2))⁻¹) :=
      hsqrt.inv (fun st => ne_of_gt (Real.sqrt_pos.mpr (hv_sq_pos st)))
    exact hinv.smul hv_c1
  have hH_unit : ∀ s t, H (s, t) 0 ^ 2 + H (s, t) 1 ^ 2 = 1 := fun s t => by
    have hpos_sq := hv_sq_pos (s, t)
    have hsqrt_ne : Real.sqrt (v (s, t) 0 ^ 2 + v (s, t) 1 ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hpos_sq)
    simp only [H, PiLp.smul_apply, smul_eq_mul]
    have hsq_eq : Real.sqrt (v (s, t) 0 ^ 2 + v (s, t) 1 ^ 2) ^ 2 = v (s, t) 0 ^ 2 + v (s, t) 1 ^ 2 :=
      Real.sq_sqrt (le_of_lt hpos_sq)
    field_simp [hsqrt_ne]
    nlinarith
  have hH_per : ∀ s, H (s, 2 * Real.pi) = H (s, 0) := fun s => by
    have hv_per : v (s, 2 * Real.pi) = v (s, 0) := by simp only [v, hp_per, hq_per]
    simp only [H, hv_per]
  have hH0 : (fun t => H (0, t)) = p := by
    funext t
    have hv0 : v (0, t) = p t := by simp [v, trigClamp01_zero]
    simp only [H, hv0, hp_u t, Real.sqrt_one, inv_one, one_smul]
  have hH1 : (fun t => H (1, t)) = q := by
    funext t
    have hv1 : v (1, t) = q t := by simp [v, trigClamp01_one]
    simp only [H, hv1, hq_u t, Real.sqrt_one, inv_one, one_smul]
  have hinv := windingInt_homotopy_invariant hH_c1 hH_unit hH_per
  rwa [hH0, hH1] at hinv

/-- If `Q : Euc 2 → Euc 2` is `C¹` and unit-norm on `ball 0 R` (`0 < r < R`), then the loop
`t ↦ Q (r • euc2Unit t)` has winding number `0`. -/
theorem windingInt_eq_zero_of_disk_ext {Q : Euc 2 → Euc 2} {r R : ℝ}
    (hr : 0 < r) (hR : r < R)
    (hQ : ContDiffOn ℝ 1 Q (Metric.ball 0 R))
    (hunit : ∀ u ∈ Metric.ball 0 R, Q u 0 ^ 2 + Q u 1 ^ 2 = 1) :
    windingInt (fun t => Q (r • euc2Unit t)) = 0 := by
  let g : ℝ × ℝ → Euc 2 := fun st => (trigClamp01 st.1 * r) • euc2Unit st.2
  have hg_c1 : ContDiff ℝ 1 g :=
    (((contDiff_trigClamp01.of_le (by simp)).comp contDiff_fst).mul contDiff_const).smul
      ((contDiff_euc2Unit.of_le (by simp)).comp contDiff_snd)
  have hg_mem : ∀ st : ℝ × ℝ, g st ∈ Metric.ball 0 R := fun st => by
    obtain ⟨h0, h1⟩ := trigClamp01_mem_Icc st.1
    rw [Metric.mem_ball, dist_zero_right]
    simp only [g, norm_smul, Real.norm_eq_abs, euc2Unit_norm, mul_one]
    rw [abs_of_nonneg (mul_nonneg h0 (le_of_lt hr))]
    nlinarith
  have hH_c1 : ContDiff ℝ 1 (Q ∘ g) :=
    hQ.comp_contDiff hg_c1 hg_mem
  have hper : ∀ s, (Q ∘ g) (s, 2 * Real.pi) = (Q ∘ g) (s, 0) := fun s => by
    have he : euc2Unit (2 * Real.pi) = euc2Unit 0 := by
      ext i; fin_cases i
      · change Real.cos (2 * Real.pi) = Real.cos 0; simp
      · change Real.sin (2 * Real.pi) = Real.sin 0; simp
    simp only [Function.comp_apply, g, he]
  have hinv := windingInt_homotopy_invariant hH_c1 (fun s t => hunit _ (hg_mem (s, t))) hper
  have h0 : (fun t => (Q ∘ g) (0, t)) = fun _ => Q 0 := by
    funext t; simp [g, trigClamp01_zero]
  have h1 : (fun t => (Q ∘ g) (1, t)) = fun t => Q (r • euc2Unit t) := by
    funext t; simp [g, trigClamp01_one]
  rw [h0, h1] at hinv
  rw [← hinv]
  exact windingInt_const (hunit 0 (Metric.mem_ball_self (by linarith)))

/-- Radial invariance of `windingInt` across an open annulus `{u | r_lo < ‖u‖ < r_hi}`. -/
theorem windingInt_annulus_eq {Q : Euc 2 → Euc 2} {r_lo r_hi r₁ r₂ : ℝ}
    (hr_lo : 0 ≤ r_lo) (h1_lo : r_lo < r₁) (h1_hi : r₁ < r_hi)
    (h2_lo : r_lo < r₂) (h2_hi : r₂ < r_hi)
    (hQ : ContDiffOn ℝ 1 Q {u : Euc 2 | r_lo < ‖u‖ ∧ ‖u‖ < r_hi})
    (hunit : ∀ u, r_lo < ‖u‖ → ‖u‖ < r_hi → Q u 0 ^ 2 + Q u 1 ^ 2 = 1) :
    windingInt (fun t => Q (r₁ • euc2Unit t)) = windingInt (fun t => Q (r₂ • euc2Unit t)) := by
  let ρ : ℝ → ℝ := fun s => (1 - trigClamp01 s) * r₁ + trigClamp01 s * r₂
  let g : ℝ × ℝ → Euc 2 := fun st => ρ st.1 • euc2Unit st.2
  have hρ_c1 : ContDiff ℝ 1 ρ :=
    ((contDiff_const.sub (contDiff_trigClamp01.of_le (by simp))).mul contDiff_const).add
      ((contDiff_trigClamp01.of_le (by simp)).mul contDiff_const)
  have hg_c1 : ContDiff ℝ 1 g :=
    (hρ_c1.comp contDiff_fst).smul ((contDiff_euc2Unit.of_le (by simp)).comp contDiff_snd)
  have hg_mem : ∀ st : ℝ × ℝ, g st ∈ {u : Euc 2 | r_lo < ‖u‖ ∧ ‖u‖ < r_hi} := fun st => by
    obtain ⟨h0, h1⟩ := trigClamp01_mem_Icc st.1
    have hρ_lo : r_lo < ρ st.1 := by
      dsimp only [ρ]
      have hmin : r_lo < min r₁ r₂ := lt_min h1_lo h2_lo
      have hle1 : min r₁ r₂ ≤ r₁ := min_le_left _ _
      have hle2 : min r₁ r₂ ≤ r₂ := min_le_right _ _
      nlinarith
    have hρ_hi : ρ st.1 < r_hi := by
      dsimp only [ρ]
      have hmax : max r₁ r₂ < r_hi := max_lt h1_hi h2_hi
      have hge1 : r₁ ≤ max r₁ r₂ := le_max_left _ _
      have hge2 : r₂ ≤ max r₁ r₂ := le_max_right _ _
      nlinarith
    have hρ_pos : 0 < ρ st.1 := lt_of_le_of_lt hr_lo hρ_lo
    simp only [Set.mem_ofPred_eq, g, norm_smul, Real.norm_eq_abs, euc2Unit_norm, mul_one,
      abs_of_pos hρ_pos]
    exact ⟨hρ_lo, hρ_hi⟩
  have hH_c1 : ContDiff ℝ 1 (Q ∘ g) := hQ.comp_contDiff hg_c1 hg_mem
  have hper : ∀ s, (Q ∘ g) (s, 2 * Real.pi) = (Q ∘ g) (s, 0) := fun s => by
    have he : euc2Unit (2 * Real.pi) = euc2Unit 0 := by
      ext i; fin_cases i
      · change Real.cos (2 * Real.pi) = Real.cos 0; simp
      · change Real.sin (2 * Real.pi) = Real.sin 0; simp
    simp only [Function.comp_apply, g, he]
  have hinv := windingInt_homotopy_invariant hH_c1
    (fun s t => hunit _ (hg_mem (s, t)).1 (hg_mem (s, t)).2) hper
  have h0 : (fun t => (Q ∘ g) (0, t)) = fun t => Q (r₁ • euc2Unit t) := by
    funext t; simp [g, ρ, trigClamp01_zero]
  have h1 : (fun t => (Q ∘ g) (1, t)) = fun t => Q (r₂ • euc2Unit t) := by
    funext t; simp [g, ρ, trigClamp01_one]
  rwa [h0, h1] at hinv

/-- **Zero-Winding Smooth Angle Lift on an Open Annulus**:
If `Q : Euc 2 → Euc 2` is `C^∞` and unit-norm on the open annulus `A = {u | r_lo < ‖u‖ < r_hi}`
(`0 < r_lo < r_hi`) and `windingInt (t ↦ Q (r_mid • euc2Unit t)) = 0` at some `r_mid ∈ (r_lo, r_hi)`,
then there exists a `C^∞` angle function `Θ : Euc 2 → ℝ` on `A` such that `euc2Unit (Θ u) = Q u`
for every `u ∈ A`! -/
theorem exists_smooth_angle_of_winding_zero {Q : Euc 2 → Euc 2} {r_lo r_hi r_mid : ℝ}
    (hr_lo : 0 < r_lo) (hmid_lo : r_lo < r_mid) (hmid_hi : r_mid < r_hi)
    (hQ : ContDiffOn ℝ ∞ Q {u : Euc 2 | r_lo < ‖u‖ ∧ ‖u‖ < r_hi})
    (hunit : ∀ u, r_lo < ‖u‖ → ‖u‖ < r_hi → Q u 0 ^ 2 + Q u 1 ^ 2 = 1)
    (hwind : windingInt (fun t => Q (r_mid • euc2Unit t)) = 0) :
    ∃ Θ : Euc 2 → ℝ,
      ContDiffOn ℝ ∞ Θ {u : Euc 2 | r_lo < ‖u‖ ∧ ‖u‖ < r_hi} ∧
      ∀ u, r_lo < ‖u‖ → ‖u‖ < r_hi → euc2Unit (Θ u) = Q u := by
  let A : Set (Euc 2) := {u : Euc 2 | r_lo < ‖u‖ ∧ ‖u‖ < r_hi}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hmid_mem : ∀ t, r_mid • euc2Unit t ∈ A := fun t => by
    simp only [A, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, euc2Unit_norm, mul_one,
      abs_of_pos (lt_trans hr_lo hmid_lo)]
    exact ⟨hmid_lo, hmid_hi⟩
  let Q_mid : ℝ → Euc 2 := fun t => Q (r_mid • euc2Unit t)
  have hQ_mid_c1 : ContDiff ℝ 1 Q_mid :=
    (hQ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiff
      ((contDiff_euc2Unit.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).const_smul r_mid) hmid_mem
  have hQ_mid_per : Q_mid (2 * Real.pi) = Q_mid 0 := by
    have he : euc2Unit (2 * Real.pi) = euc2Unit 0 := by
      ext i; fin_cases i
      · change Real.cos (2 * Real.pi) = Real.cos 0; simp
      · change Real.sin (2 * Real.pi) = Real.sin 0; simp
    simp [Q_mid, he]
  obtain ⟨θ₀, hθ₀⟩ := exists_euc2Unit_eq (hunit _ (hmid_mem 0).1 (hmid_mem 0).2)
  -- Radial curve for fixed `(ρ, θ)` uses `r ↦ Q (r • euc2Unit θ)` on `(r_lo, r_hi)`.
  -- For smoothness we lift polar `(ρ, θ)` via `Ψ(ρ, θ) = angleLift Q_mid θ₀ θ + ∫_{r_mid}^ρ radialVel(r, θ) dr`.
  let radVel : ℝ × ℝ → ℝ := fun rθ =>
    let u := rθ.1 • euc2Unit rθ.2
    let e := euc2Unit rθ.2
    Q u 0 * (fderiv ℝ (fun x => Q x 1) u e) - Q u 1 * (fderiv ℝ (fun x => Q x 0) u e)
  let Ψ : ℝ × ℝ → ℝ := fun ρθ =>
    angleLift Q_mid θ₀ ρθ.2 + ∫ r in r_mid..ρθ.1, radVel (r, ρθ.2)
  -- Helper: `Q_mid` has integral `0` over `[0, 2π]`, hence `angleLift Q_mid θ₀` is `2π`-periodic!
  have hint_zero : ∫ τ in (0 : ℝ)..(2 * Real.pi), angVel Q_mid τ = 0 := by
    have hcast := windingInt_cast_eq hQ_mid_c1
      (fun t => hunit _ (hmid_mem t).1 (hmid_mem t).2) hQ_mid_per
    rw [hwind, Int.cast_zero] at hcast
    unfold windingReal at hcast
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp hcast.symm).resolve_right hpi
  have hQ_mid_shift : ∀ τ, Q_mid (τ + 2 * Real.pi) = Q_mid τ := fun τ => by
    have he : euc2Unit (τ + 2 * Real.pi) = euc2Unit τ := by
      ext i; fin_cases i
      · change Real.cos (τ + 2 * Real.pi) = Real.cos τ; exact Real.cos_add_two_pi τ
      · change Real.sin (τ + 2 * Real.pi) = Real.sin τ; exact Real.sin_add_two_pi τ
    simp [Q_mid, he]
  have hangVel_shift : ∀ τ, angVel Q_mid (τ + 2 * Real.pi) = angVel Q_mid τ := fun τ => by
    have hd0 : deriv (fun s => Q_mid s 0) (τ + 2 * Real.pi) = deriv (fun s => Q_mid s 0) τ := by
      have hcomp : (fun s => Q_mid s 0) ∘ (fun s => s + 2 * Real.pi) = fun s => Q_mid s 0 := by
        funext s; exact congrArg (fun v : Euc 2 => v 0) (hQ_mid_shift s)
      have h0d : HasDerivAt (fun s => Q_mid s 0) (deriv (fun s => Q_mid s 0) (τ + 2 * Real.pi))
          (τ + 2 * Real.pi) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hQ_mid_c1).differentiable one_ne_zero _).hasDerivAt
      have hshift := h0d.comp τ ((hasDerivAt_id τ).add_const (2 * Real.pi))
      rw [mul_one] at hshift
      have hshift' : HasDerivAt (fun s => Q_mid s 0) (deriv (fun s => Q_mid s 0) (τ + 2 * Real.pi)) τ :=
        hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
          congrArg (fun v : Euc 2 => v 0) (hQ_mid_shift s).symm)
      exact hshift'.deriv.symm
    have hd1 : deriv (fun s => Q_mid s 1) (τ + 2 * Real.pi) = deriv (fun s => Q_mid s 1) τ := by
      have h1d : HasDerivAt (fun s => Q_mid s 1) (deriv (fun s => Q_mid s 1) (τ + 2 * Real.pi))
          (τ + 2 * Real.pi) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hQ_mid_c1).differentiable one_ne_zero _).hasDerivAt
      have hshift := h1d.comp τ ((hasDerivAt_id τ).add_const (2 * Real.pi))
      rw [mul_one] at hshift
      have hshift' : HasDerivAt (fun s => Q_mid s 1) (deriv (fun s => Q_mid s 1) (τ + 2 * Real.pi)) τ :=
        hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
          congrArg (fun v : Euc 2 => v 1) (hQ_mid_shift s).symm)
      exact hshift'.deriv.symm
    unfold angVel
    rw [hQ_mid_shift, hd0, hd1]
  have hΨ_per : ∀ ρ θ, Ψ (ρ, θ + 2 * Real.pi) = Ψ (ρ, θ) := fun ρ θ => by
    have he : euc2Unit (θ + 2 * Real.pi) = euc2Unit θ := by
      ext i; fin_cases i
      · change Real.cos (θ + 2 * Real.pi) = Real.cos θ; exact Real.cos_add_two_pi θ
      · change Real.sin (θ + 2 * Real.pi) = Real.sin θ; exact Real.sin_add_two_pi θ
    have hrad : ∀ r, radVel (r, θ + 2 * Real.pi) = radVel (r, θ) := fun r => by
      simp only [radVel, he]
    have hc := continuous_angVel hQ_mid_c1
    have hsplit : ∫ τ in (0 : ℝ)..(θ + 2 * Real.pi), angVel Q_mid τ =
        (∫ τ in (0 : ℝ)..(2 * Real.pi), angVel Q_mid τ) +
        (∫ τ in (2 * Real.pi)..(θ + 2 * Real.pi), angVel Q_mid τ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    have htrans : ∫ τ in (2 * Real.pi)..(θ + 2 * Real.pi), angVel Q_mid τ =
        ∫ τ in (0 : ℝ)..θ, angVel Q_mid τ := by
      have hcomp := intervalIntegral.integral_comp_add_right (f := angVel Q_mid) (a := 0) (b := θ) (2 * Real.pi)
      simp only [zero_add] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun τ _ => hangVel_shift τ
    dsimp only [Ψ, angleLift]
    simp_rw [hrad]
    rw [hsplit, hint_zero, zero_add, htrans]
  -- Continuity of `radVel` on `(r_lo, r_hi) × ℝ`
  have hQ0_c1 : ContDiffOn ℝ 1 (fun x => Q x 0) A :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn (hQ.of_le (by simp))
  have hQ1_c1 : ContDiffOn ℝ 1 (fun x => Q x 1) A :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn (hQ.of_le (by simp))
  let pol : ℝ × ℝ → Euc 2 := fun rθ => rθ.1 • euc2Unit rθ.2
  have hpol_mem : ∀ p ∈ Set.Ioo r_lo r_hi ×ˢ (Set.univ : Set ℝ), pol p ∈ A := fun p hp => by
    simp only [A, Set.mem_ofPred_eq, pol, norm_smul, Real.norm_eq_abs, euc2Unit_norm, mul_one,
      abs_of_pos (lt_trans hr_lo hp.1.1)]
    exact hp.1
  have hpol_cont : Continuous pol := continuous_fst.smul (contDiff_euc2Unit.continuous.comp continuous_snd)
  have hradVel_cont : ContinuousOn radVel (Set.Ioo r_lo r_hi ×ˢ (Set.univ : Set ℝ)) := by
    have hfd0 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fun x => Q x 0) (pol p) (euc2Unit p.2))
        (Set.Ioo r_lo r_hi ×ˢ Set.univ) := by
      have h1 : ContinuousOn (fun x => fderiv ℝ (fun y => Q y 0) x) A :=
        (hQ0_c1.continuousOn_fderivWithin hA_open.uniqueDiffOn le_rfl).congr fun x hx =>
          (fderivWithin_of_isOpen hA_open hx).symm
      exact ContinuousOn.clm_apply (h1.comp hpol_cont.continuousOn hpol_mem)
        (contDiff_euc2Unit.continuous.comp continuous_snd).continuousOn
    have hfd1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fun x => Q x 1) (pol p) (euc2Unit p.2))
        (Set.Ioo r_lo r_hi ×ˢ Set.univ) := by
      have h1 : ContinuousOn (fun x => fderiv ℝ (fun y => Q y 1) x) A :=
        (hQ1_c1.continuousOn_fderivWithin hA_open.uniqueDiffOn le_rfl).congr fun x hx =>
          (fderivWithin_of_isOpen hA_open hx).symm
      exact ContinuousOn.clm_apply (h1.comp hpol_cont.continuousOn hpol_mem)
        (contDiff_euc2Unit.continuous.comp continuous_snd).continuousOn
    have hq0 : ContinuousOn (fun p : ℝ × ℝ => Q (pol p) 0) (Set.Ioo r_lo r_hi ×ˢ Set.univ) :=
      hQ0_c1.continuousOn.comp hpol_cont.continuousOn hpol_mem
    have hq1 : ContinuousOn (fun p : ℝ × ℝ => Q (pol p) 1) (Set.Ioo r_lo r_hi ×ˢ Set.univ) :=
      hQ1_c1.continuousOn.comp hpol_cont.continuousOn hpol_mem
    exact (hq0.mul hfd1).sub (hq1.mul hfd0)
  -- Exact lifting property `euc2Unit (Ψ (ρ, θ)) = Q (ρ • euc2Unit θ)` for all `ρ ∈ (r_lo, r_hi)`
  have hΨ_eq : ∀ ρ ∈ Set.Ioo r_lo r_hi, ∀ θ : ℝ, euc2Unit (Ψ (ρ, θ)) = Q (ρ • euc2Unit θ) := fun ρ hρ θ => by
    let ψ : ℝ → ℝ := fun r => Ψ (r, θ)
    have hψ_deriv : ∀ r ∈ Set.Ioo r_lo r_hi, HasDerivAt ψ (radVel (r, θ)) r := fun r hr => by
      let a₀ := (r_lo + min r_mid r) / 2
      let b₀ := (max r_mid r + r_hi) / 2
      have ha₀_lo : r_lo < a₀ := by dsimp only [a₀]; linarith [lt_min hmid_lo hr.1]
      have ha₀_le : a₀ < min r_mid r := by dsimp only [a₀]; linarith [lt_min hmid_lo hr.1]
      have hb₀_hi : b₀ < r_hi := by dsimp only [b₀]; linarith [max_lt hmid_hi hr.2]
      have hb₀_ge : max r_mid r < b₀ := by dsimp only [b₀]; linarith [max_lt hmid_hi hr.2]
      have hab₀ : a₀ ≤ b₀ := by
        have : min r_mid r ≤ max r_mid r := le_trans (min_le_left _ _) (le_max_left _ _)
        linarith
      let clamp : ℝ → ℝ := fun s => max a₀ (min b₀ s)
      have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Ioo r_lo r_hi := fun s => by
        dsimp only [clamp]
        refine ⟨lt_of_lt_of_le ha₀_lo (le_max_left _ _), max_lt (lt_of_le_of_lt hab₀ hb₀_hi)
          (lt_of_le_of_lt (min_le_left _ _) hb₀_hi)⟩
      have hclamp_eq : ∀ s ∈ Set.Icc a₀ b₀, clamp s = s := fun s hs => by
        dsimp only [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
      let f_cl : ℝ → ℝ := fun s => radVel (clamp s, θ)
      have hfcl_cont : Continuous f_cl :=
        hradVel_cont.comp_continuous
          ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const)
          (fun s => ⟨hclamp_mem s, trivial⟩)
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hfcl_cont.intervalIntegrable r_mid r)
        (hfcl_cont.stronglyMeasurableAtFilter _ _)
        hfcl_cont.continuousAt
      have hr_ab : r ∈ Set.Ioo a₀ b₀ :=
        ⟨lt_of_lt_of_le ha₀_le (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hb₀_ge⟩
      have hmid_ab : r_mid ∈ Set.Icc a₀ b₀ :=
        ⟨le_of_lt (lt_of_lt_of_le ha₀_le (min_le_left _ _)), le_of_lt (lt_of_le_of_lt (le_max_left _ _) hb₀_ge)⟩
      have hev : ψ =ᶠ[𝓝 r] fun t => angleLift Q_mid θ₀ θ + ∫ s in r_mid..t, f_cl s := by
        filter_upwards [isOpen_Ioo.mem_nhds hr_ab] with t ht
        dsimp only [ψ, Ψ]; congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs_ab : s ∈ Set.Icc a₀ b₀ := Set.uIcc_subset_Icc hmid_ab ⟨ht.1.le, ht.2.le⟩ hs
        simp only [f_cl, hclamp_eq s hs_ab]
      have hval : f_cl r = radVel (r, θ) := by simp only [f_cl, hclamp_eq r ⟨hr_ab.1.le, hr_ab.2.le⟩]
      rw [← hval]
      exact (hi.const_add (angleLift Q_mid θ₀ θ)).congr_of_eventuallyEq hev
    have hq0_d : ∀ r ∈ Set.Ioo r_lo r_hi,
        HasDerivAt (fun s => Q (s • euc2Unit θ) 0)
          (fderiv ℝ (fun x => Q x 0) (r • euc2Unit θ) (euc2Unit θ)) r := fun r hr => by
      have hdiff : DifferentiableAt ℝ (fun x => Q x 0) (r • euc2Unit θ) :=
        (hQ0_c1.differentiableOn one_ne_zero _ (hpol_mem (r, θ) ⟨hr, trivial⟩)).differentiableAt
          (hA_open.mem_nhds (hpol_mem (r, θ) ⟨hr, trivial⟩))
      have hline : HasDerivAt (fun s : ℝ => s • euc2Unit θ) (euc2Unit θ) r := by
        simpa using (hasDerivAt_id r).smul_const (euc2Unit θ)
      exact hdiff.hasFDerivAt.comp_hasDerivAt r hline
    have hq1_d : ∀ r ∈ Set.Ioo r_lo r_hi,
        HasDerivAt (fun s => Q (s • euc2Unit θ) 1)
          (fderiv ℝ (fun x => Q x 1) (r • euc2Unit θ) (euc2Unit θ)) r := fun r hr => by
      have hdiff : DifferentiableAt ℝ (fun x => Q x 1) (r • euc2Unit θ) :=
        (hQ1_c1.differentiableOn one_ne_zero _ (hpol_mem (r, θ) ⟨hr, trivial⟩)).differentiableAt
          (hA_open.mem_nhds (hpol_mem (r, θ) ⟨hr, trivial⟩))
      have hline : HasDerivAt (fun s : ℝ => s • euc2Unit θ) (euc2Unit θ) r := by
        simpa using (hasDerivAt_id r).smul_const (euc2Unit θ)
      exact hdiff.hasFDerivAt.comp_hasDerivAt r hline
    have horth_r : ∀ r ∈ Set.Ioo r_lo r_hi,
        Q (r • euc2Unit θ) 0 * fderiv ℝ (fun x => Q x 0) (r • euc2Unit θ) (euc2Unit θ) +
        Q (r • euc2Unit θ) 1 * fderiv ℝ (fun x => Q x 1) (r • euc2Unit θ) (euc2Unit θ) = 0 := fun r hr => by
      have hsq : HasDerivAt (fun s => Q (s • euc2Unit θ) 0 ^ 2 + Q (s • euc2Unit θ) 1 ^ 2)
          (2 * Q (r • euc2Unit θ) 0 * fderiv ℝ (fun x => Q x 0) (r • euc2Unit θ) (euc2Unit θ) +
           2 * Q (r • euc2Unit θ) 1 * fderiv ℝ (fun x => Q x 1) (r • euc2Unit θ) (euc2Unit θ)) r := by
        have ha : HasDerivAt (fun s => Q (s • euc2Unit θ) 0 ^ 2)
            (2 * Q (r • euc2Unit θ) 0 * fderiv ℝ (fun x => Q x 0) (r • euc2Unit θ) (euc2Unit θ)) r :=
          ((hq0_d r hr).pow 2).congr_deriv (by ring)
        have hb : HasDerivAt (fun s => Q (s • euc2Unit θ) 1 ^ 2)
            (2 * Q (r • euc2Unit θ) 1 * fderiv ℝ (fun x => Q x 1) (r • euc2Unit θ) (euc2Unit θ)) r :=
          ((hq1_d r hr).pow 2).congr_deriv (by ring)
        exact ha.add hb
      have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 r := hasDerivAt_const r 1
      have hloc : (fun s => Q (s • euc2Unit θ) 0 ^ 2 + Q (s • euc2Unit θ) 1 ^ 2) =ᶠ[nhds r]
          fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
        exact hunit _ (hpol_mem (s, θ) ⟨hs, trivial⟩).1 (hpol_mem (s, θ) ⟨hs, trivial⟩).2
      linarith [(hsq.congr_of_eventuallyEq hloc.symm).unique hconst]
    let A_fn : ℝ → ℝ := fun r => Q (r • euc2Unit θ) 0 * Real.cos (ψ r) + Q (r • euc2Unit θ) 1 * Real.sin (ψ r)
    let B_fn : ℝ → ℝ := fun r => -Q (r • euc2Unit θ) 0 * Real.sin (ψ r) + Q (r • euc2Unit θ) 1 * Real.cos (ψ r)
    have hAd : ∀ r ∈ Set.Ioo r_lo r_hi, HasDerivAt A_fn 0 r := fun r hr => by
      have hu := hunit _ (hpol_mem (r, θ) ⟨hr, trivial⟩).1 (hpol_mem (r, θ) ⟨hr, trivial⟩).2
      have hcos : HasDerivAt (fun s => Real.cos (ψ s)) (-Real.sin (ψ r) * radVel (r, θ)) r :=
        (Real.hasDerivAt_cos (ψ r)).comp r (hψ_deriv r hr)
      have hsin : HasDerivAt (fun s => Real.sin (ψ s)) (Real.cos (ψ r) * radVel (r, θ)) r :=
        (Real.hasDerivAt_sin (ψ r)).comp r (hψ_deriv r hr)
      refine (((hq0_d r hr).mul hcos).add ((hq1_d r hr).mul hsin)).congr_deriv ?_
      dsimp only [radVel]
      linear_combination (Real.cos (ψ r) * Q (r • euc2Unit θ) 0 + Real.sin (ψ r) * Q (r • euc2Unit θ) 1) *
          horth_r r hr -
        (Real.cos (ψ r) * fderiv ℝ (fun x => Q x 0) (r • euc2Unit θ) (euc2Unit θ) +
         Real.sin (ψ r) * fderiv ℝ (fun x => Q x 1) (r • euc2Unit θ) (euc2Unit θ)) * hu
    have hBd : ∀ r ∈ Set.Ioo r_lo r_hi, HasDerivAt B_fn 0 r := fun r hr => by
      have hu := hunit _ (hpol_mem (r, θ) ⟨hr, trivial⟩).1 (hpol_mem (r, θ) ⟨hr, trivial⟩).2
      have hcos : HasDerivAt (fun s => Real.cos (ψ s)) (-Real.sin (ψ r) * radVel (r, θ)) r :=
        (Real.hasDerivAt_cos (ψ r)).comp r (hψ_deriv r hr)
      have hsin : HasDerivAt (fun s => Real.sin (ψ s)) (Real.cos (ψ r) * radVel (r, θ)) r :=
        (Real.hasDerivAt_sin (ψ r)).comp r (hψ_deriv r hr)
      refine ((((hq0_d r hr).fun_neg).mul hsin).add ((hq1_d r hr).mul hcos)).congr_deriv ?_
      dsimp only [radVel]
      linear_combination (Real.cos (ψ r) * Q (r • euc2Unit θ) 1 - Real.sin (ψ r) * Q (r • euc2Unit θ) 0) *
          horth_r r hr -
        (Real.cos (ψ r) * fderiv ℝ (fun x => Q x 1) (r • euc2Unit θ) (euc2Unit θ) -
         Real.sin (ψ r) * fderiv ℝ (fun x => Q x 0) (r • euc2Unit θ) (euc2Unit θ)) * hu
    have hA_eq : A_fn ρ = A_fn r_mid :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo r_lo r_hi)
        (fun r hr => (hAd r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [fderivWithin_of_isOpen isOpen_Ioo hr]
          exact (hAd r hr).hasFDerivAt.fderiv.trans (by simp))
        hρ ⟨hmid_lo, hmid_hi⟩
    have hB_eq : B_fn ρ = B_fn r_mid :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo r_lo r_hi)
        (fun r hr => (hBd r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [fderivWithin_of_isOpen isOpen_Ioo hr]
          exact (hBd r hr).hasFDerivAt.fderiv.trans (by simp))
        hρ ⟨hmid_lo, hmid_hi⟩
    have hmid_lift : euc2Unit (ψ r_mid) = Q (r_mid • euc2Unit θ) := by
      have : ψ r_mid = angleLift Q_mid θ₀ θ := by simp [ψ, Ψ]
      rw [this]
      exact euc2Unit_angleLift_eq hQ_mid_c1 (fun t => hunit _ (hmid_mem t).1 (hmid_mem t).2) hθ₀.symm θ
    have hm0 : Q (r_mid • euc2Unit θ) 0 = Real.cos (ψ r_mid) :=
      (congrArg (fun v : Euc 2 => v 0) hmid_lift).symm
    have hm1 : Q (r_mid • euc2Unit θ) 1 = Real.sin (ψ r_mid) :=
      (congrArg (fun v : Euc 2 => v 1) hmid_lift).symm
    have hA1 : A_fn ρ = 1 := by
      rw [hA_eq]; dsimp only [A_fn]; rw [hm0, hm1]
      nlinarith [Real.cos_sq_add_sin_sq (ψ r_mid)]
    have hB0 : B_fn ρ = 0 := by
      rw [hB_eq]; dsimp only [B_fn]; rw [hm0, hm1]; ring
    have hcs := Real.cos_sq_add_sin_sq (ψ ρ)
    ext i; fin_cases i
    · change Real.cos (ψ ρ) = Q (ρ • euc2Unit θ) 0
      dsimp only [A_fn, B_fn] at hA1 hB0
      linear_combination -Real.cos (ψ ρ) * hA1 + Real.sin (ψ ρ) * hB0 + Q (ρ • euc2Unit θ) 0 * hcs
    · change Real.sin (ψ ρ) = Q (ρ • euc2Unit θ) 1
      dsimp only [A_fn, B_fn] at hA1 hB0
      linear_combination -Real.sin (ψ ρ) * hA1 - Real.cos (ψ ρ) * hB0 + Q (ρ • euc2Unit θ) 1 * hcs
  -- Continuity of `Ψ` on `(r_lo, r_hi) × ℝ`
  have hΨ_cont : ContinuousOn Ψ (Set.Ioo r_lo r_hi ×ˢ (Set.univ : Set ℝ)) := by
    intro p₀ hp₀
    have hp₀_open : Set.Ioo r_lo r_hi ×ˢ (Set.univ : Set ℝ) ∈ nhds p₀ :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds hp₀
    -- Pick compact rectangle `[a, b] × [θ₀ - 1, θ₀ + 1]` containing `r_mid` and `p₀.1`
    let a := (r_lo + min r_mid p₀.1) / 2
    let b := (max r_mid p₀.1 + r_hi) / 2
    have ha_lo : r_lo < a := by dsimp only [a]; linarith [lt_min hmid_lo hp₀.1.1]
    have ha_le : a < min r_mid p₀.1 := by dsimp only [a]; linarith [lt_min hmid_lo hp₀.1.1]
    have hb_hi : b < r_hi := by dsimp only [b]; linarith [max_lt hmid_hi hp₀.1.2]
    have hb_ge : max r_mid p₀.1 < b := by dsimp only [b]; linarith [max_lt hmid_hi hp₀.1.2]
    have hrect_sub : Set.Icc a b ×ˢ Set.Icc (p₀.2 - 1) (p₀.2 + 1) ⊆ Set.Ioo r_lo r_hi ×ˢ Set.univ :=
      fun q hq => ⟨⟨lt_of_lt_of_le ha_lo hq.1.1, lt_of_le_of_lt hq.1.2 hb_hi⟩, trivial⟩
    have hK_cpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (p₀.2 - 1) (p₀.2 + 1)) :=
      isCompact_Icc.prod isCompact_Icc
    have hK_cont : ContinuousOn radVel (Set.Icc a b ×ˢ Set.Icc (p₀.2 - 1) (p₀.2 + 1)) :=
      hradVel_cont.mono hrect_sub
    obtain ⟨M_val, hM_val⟩ := hK_cpt.exists_bound_of_continuousOn hK_cont
    have hM_nn : 0 ≤ max M_val 1 := by positivity
    set M := max M_val 1
    have huc := hK_cpt.uniformContinuousOn_of_continuous hK_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    -- Continuous at `p₀` for the angleLift term + integral term
    have hang_cont : Continuous (fun p : ℝ × ℝ => angleLift Q_mid θ₀ p.2) :=
      (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_angleLift hQ_mid_c1 θ₀ t).continuousAt).comp continuous_snd
    suffices hint_cont : ContinuousAt (fun p : ℝ × ℝ => ∫ r in r_mid..p.1, radVel (r, p.2)) p₀ by
      exact (hang_cont.continuousAt.add hint_cont).continuousWithinAt
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlen_pos : 0 < b - a + 1 := by
      have : a < b := lt_trans ha_le (lt_of_le_of_lt (le_trans (min_le_left _ _) (le_max_left _ _)) hb_ge)
      linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (ε / (3 * (b - a + 1))) (by positivity)
    let δ_box := min (min (p₀.1 - a) (b - p₀.1)) 1
    have hδ_box_pos : 0 < δ_box := by
      dsimp only [δ_box]
      refine lt_min (lt_min ?_ ?_) zero_lt_one
      · linarith [lt_of_lt_of_le ha_le (min_le_right r_mid p₀.1)]
      · linarith [lt_of_le_of_lt (le_max_right r_mid p₀.1) hb_ge]
    let δ := min (min δ₁ δ_box) (ε / (3 * M))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ_box_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun p hp => ?_⟩
    have hp1_dist : |p.1 - p₀.1| < δ := by
      have := lt_of_le_of_lt (le_max_left (dist p.1 p₀.1) (dist p.2 p₀.2)) (by rwa [Prod.dist_eq] at hp)
      rwa [Real.dist_eq] at this
    have hp2_dist : |p.2 - p₀.2| < δ := by
      have := lt_of_le_of_lt (le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)) (by rwa [Prod.dist_eq] at hp)
      rwa [Real.dist_eq] at this
    have hp1_mem : p.1 ∈ Set.Icc a b := by
      have h1 : |p.1 - p₀.1| < p₀.1 - a :=
        lt_of_lt_of_le hp1_dist (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
      have h2 : |p.1 - p₀.1| < b - p₀.1 :=
        lt_of_lt_of_le hp1_dist (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
      rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
    have hp2_mem : p.2 ∈ Set.Icc (p₀.2 - 1) (p₀.2 + 1) := by
      have h1 : |p.2 - p₀.2| < 1 :=
        lt_of_lt_of_le hp2_dist (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
    have hp0_mem : p₀.1 ∈ Set.Icc a b :=
      ⟨le_of_lt (lt_of_lt_of_le ha_le (min_le_right _ _)), le_of_lt (lt_of_le_of_lt (le_max_right _ _) hb_ge)⟩
    have hmid_ab : r_mid ∈ Set.Icc a b :=
      ⟨le_of_lt (lt_of_lt_of_le ha_le (min_le_left _ _)), le_of_lt (lt_of_le_of_lt (le_max_left _ _) hb_ge)⟩
    have hint_p : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ ∈ Set.Icc (p₀.2 - 1) (p₀.2 + 1),
        IntervalIntegrable (fun r => radVel (r, θ)) MeasureTheory.volume r₁ r₂ := fun r₁ hr₁ r₂ hr₂ θ hθ => by
      apply ContinuousOn.intervalIntegrable
      exact (hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hr, hθ⟩)).mono (Set.uIcc_subset_Icc hr₁ hr₂)
    have hsplit : (∫ r in r_mid..p.1, radVel (r, p.2)) - (∫ r in r_mid..p₀.1, radVel (r, p₀.2)) =
        (∫ r in p₀.1..p.1, radVel (r, p.2)) +
        (∫ r in r_mid..p₀.1, (radVel (r, p.2) - radVel (r, p₀.2))) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_p r_mid hmid_ab p₀.1 hp0_mem p.2 hp2_mem)
        (hint_p p₀.1 hp0_mem p.1 hp1_mem p.2 hp2_mem)
      rw [← h1, intervalIntegral.integral_sub
        (hint_p r_mid hmid_ab p₀.1 hp0_mem p.2 hp2_mem)
        (hint_p r_mid hmid_ab p₀.1 hp0_mem p₀.2 ⟨by linarith, by linarith⟩)]
      ring
    rw [Real.dist_eq, hsplit]
    have hterm1 : |∫ r in p₀.1..p.1, radVel (r, p.2)| ≤ M * |p.1 - p₀.1| := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (a := p₀.1) (b := p.1) (f := fun r => radVel (r, p.2)) fun r hr => by
          have hr_ab : r ∈ Set.Icc a b :=
            Set.uIcc_subset_Icc hp0_mem hp1_mem (Set.uIoc_subset_uIcc hr)
          exact le_trans (hM_val (r, p.2) ⟨hr_ab, hp2_mem⟩) (le_max_left _ _)
      simpa [Real.norm_eq_abs] using hb
    have hterm2 : |∫ r in r_mid..p₀.1, (radVel (r, p.2) - radVel (r, p₀.2))| ≤
        (ε / (3 * (b - a + 1))) * |p₀.1 - r_mid| := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε / (3 * (b - a + 1))) (a := r_mid) (b := p₀.1)
        (f := fun r => radVel (r, p.2) - radVel (r, p₀.2)) fun r hr => by
          have hr_ab : r ∈ Set.Icc a b :=
            Set.uIcc_subset_Icc hmid_ab hp0_mem (Set.uIoc_subset_uIcc hr)
          have hdist_r : dist ((r, p.2) : ℝ × ℝ) (r, p₀.2) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
            exact lt_of_lt_of_le hp2_dist (le_trans (min_le_left _ _) (min_le_left _ _))
          have hval := hδ₁ (r, p.2) ⟨hr_ab, hp2_mem⟩ (r, p₀.2) ⟨hr_ab, ⟨by linarith, by linarith⟩⟩ hdist_r
          rw [Real.dist_eq] at hval
          exact le_of_lt (by simpa [Real.norm_eq_abs] using hval)
      simpa [Real.norm_eq_abs] using hb
    have hlen_le : |p₀.1 - r_mid| ≤ b - a := by
      rw [abs_le]; exact ⟨by linarith [hp0_mem.1, hmid_ab.2], by linarith [hp0_mem.2, hmid_ab.1]⟩
    have h1_lt : M * |p.1 - p₀.1| < ε / 3 := by
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hlt : |p.1 - p₀.1| < ε / (3 * M) := lt_of_lt_of_le hp1_dist (min_le_right _ _)
      have : M * |p.1 - p₀.1| < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hlt hM_pos
      have hsimp : M * (ε / (3 * M)) = ε / 3 := by field_simp [ne_of_gt hM_pos]
      linarith
    have h2_le : (ε / (3 * (b - a + 1))) * |p₀.1 - r_mid| ≤ ε / 3 := by
      have hdiv_nn : 0 ≤ ε / (3 * (b - a + 1)) := by positivity
      calc (ε / (3 * (b - a + 1))) * |p₀.1 - r_mid|
          ≤ (ε / (3 * (b - a + 1))) * (b - a + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hdiv_nn
        _ = ε / 3 := by field_simp [ne_of_gt hlen_pos]
    calc |(∫ r in p₀.1..p.1, radVel (r, p.2)) + (∫ r in r_mid..p₀.1, (radVel (r, p.2) - radVel (r, p₀.2)))|
        ≤ |∫ r in p₀.1..p.1, radVel (r, p.2)| + |∫ r in r_mid..p₀.1, (radVel (r, p.2) - radVel (r, p₀.2))| :=
          abs_add_le _ _
      _ ≤ M * |p.1 - p₀.1| + (ε / (3 * (b - a + 1))) * |p₀.1 - r_mid| := add_le_add hterm1 hterm2
      _ < ε := by linarith
  -- Define `Θ u := Ψ (‖u‖, Complex.arg ⟨u 0, u 1⟩)` on `Euc 2`.
  let Θ : Euc 2 → ℝ := fun u => Ψ (‖u‖, Complex.arg ⟨u 0, u 1⟩)
  have hΘ_eq : ∀ u ∈ A, euc2Unit (Θ u) = Q u := fun u hu => by
    have hu_pos : 0 < ‖u‖ := lt_trans hr_lo hu.1
    have hc_norm : ‖(⟨u 0, u 1⟩ : ℂ)‖ = ‖u‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hpol_u : ‖u‖ • euc2Unit (Complex.arg ⟨u 0, u 1⟩) = u := by
      have hc_ne : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg norm h0; rw [hc_norm, norm_zero] at this; exact ne_of_gt hu_pos this
      ext i; fin_cases i
      · change ‖u‖ * Real.cos (Complex.arg ⟨u 0, u 1⟩) = u 0
        rw [Complex.cos_arg hc_ne, hc_norm]; field_simp [ne_of_gt hu_pos]
      · change ‖u‖ * Real.sin (Complex.arg ⟨u 0, u 1⟩) = u 1
        rw [Complex.sin_arg, hc_norm]; field_simp [ne_of_gt hu_pos]
    calc euc2Unit (Θ u) = Q (‖u‖ • euc2Unit (Complex.arg ⟨u 0, u 1⟩)) := hΨ_eq ‖u‖ hu _
      _ = Q u := by rw [hpol_u]
  have hΨ_per_int : ∀ (ρ θ : ℝ) (k : ℤ), Ψ (ρ, θ + (k : ℝ) * (2 * Real.pi)) = Ψ (ρ, θ) := fun ρ θ k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have harg : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [harg, hΨ_per, ih]
    | pred n ih =>
      have harg : θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + (((-(n : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      have h1 := hΨ_per ρ (θ + (((-(n : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi))
      rw [← harg] at h1
      exact h1.symm.trans ih
  -- Continuity of `Θ` on `A` (handling the negative real axis via `u ↦ -u` + `hΨ_per_int`)
  have hΘ_cont : ContinuousOn Θ A := by
    intro u₀ hu₀
    have hu₀_pos : 0 < ‖u₀‖ := lt_trans hr_lo hu₀.1
    have harg_of_pos_re : ∀ u ∈ A, ¬(u 0 ≤ 0 ∧ u 1 = 0) →
        ContinuousAt (fun x : Euc 2 => Complex.arg ⟨x 0, x 1⟩) u := fun u _ hnot => by
      have hslit : (⟨u 0, u 1⟩ : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_contra h; push Not at h; exact hnot h
      have hcont_c : Continuous (fun x : Euc 2 => (⟨x 0, x 1⟩ : ℂ)) :=
        (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).add
          ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mul
            (continuous_const (y := Complex.I))) |>.congr fun x => by apply Complex.ext <;> simp
      exact ContinuousAt.comp (g := Complex.arg) (f := fun x : Euc 2 => (⟨x 0, x 1⟩ : ℂ))
        (Complex.continuousAt_arg hslit) hcont_c.continuousAt
    by_cases hneg : u₀ 0 ≤ 0 ∧ u₀ 1 = 0
    · -- On the negative real axis: `u₀ 0 < 0`, so `(-u) 0 > 0` near `u₀`, and `Θ u = Ψ(‖u‖, arg(-u) + π)`!
      have hu₀0_neg : u₀ 0 < 0 := by
        rcases lt_or_eq_of_le hneg.1 with h | h
        · exact h
        · exfalso
          have : ‖u₀‖ = 0 := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h, hneg.2]; simp
          linarith
      have hev : Θ =ᶠ[nhds u₀] fun x => Ψ (‖x‖, Complex.arg ⟨-x 0, -x 1⟩ + Real.pi) := by
        have hopen : IsOpen {x : Euc 2 | x 0 < 0} :=
          isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous) continuous_const
        filter_upwards [hopen.mem_nhds hu₀0_neg] with x hx
        have hz_ne : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := fun h0 => by
          have := congrArg Complex.re h0; change x 0 = 0 at this; linarith
        have hnz_ne : (⟨-x 0, -x 1⟩ : ℂ) ≠ 0 := fun h0 => by
          have := congrArg Complex.re h0; change -x 0 = 0 at this; linarith
        have hnorm_eq : ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖(⟨-x 0, -x 1⟩ : ℂ)‖ := by
          rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]; simp
        have hcos_neg : Real.cos (Complex.arg ⟨x 0, x 1⟩) = Real.cos (Complex.arg ⟨-x 0, -x 1⟩ + Real.pi) := by
          rw [Real.cos_add_pi, Complex.cos_arg hz_ne, Complex.cos_arg hnz_ne, hnorm_eq]
          change x 0 / ‖(⟨-x 0, -x 1⟩ : ℂ)‖ = -(-x 0 / ‖(⟨-x 0, -x 1⟩ : ℂ)‖); ring
        have hsin_neg : Real.sin (Complex.arg ⟨x 0, x 1⟩) = Real.sin (Complex.arg ⟨-x 0, -x 1⟩ + Real.pi) := by
          rw [Real.sin_add_pi, Complex.sin_arg, Complex.sin_arg, hnorm_eq]
          change x 1 / ‖(⟨-x 0, -x 1⟩ : ℂ)‖ = -(-x 1 / ‖(⟨-x 0, -x 1⟩ : ℂ)‖); ring
        have hcos1 : Real.cos (Complex.arg ⟨x 0, x 1⟩ - (Complex.arg ⟨-x 0, -x 1⟩ + Real.pi)) = 1 := by
          rw [Real.cos_sub, hcos_neg, hsin_neg]
          nlinarith [Real.cos_sq_add_sin_sq (Complex.arg ⟨-x 0, -x 1⟩ + Real.pi)]
        rcases (Real.cos_eq_one_iff _).mp hcos1 with ⟨k, hk⟩
        have harg_eq : Complex.arg ⟨x 0, x 1⟩ = (Complex.arg ⟨-x 0, -x 1⟩ + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
          linarith
        dsimp only [Θ]
        rw [harg_eq, hΨ_per_int]
      have harg_neg_cont : ContinuousAt (fun x : Euc 2 => Complex.arg ⟨-x 0, -x 1⟩ + Real.pi) u₀ := by
        have hslit : (⟨-u₀ 0, -u₀ 1⟩ : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left; change 0 < -u₀ 0; linarith
        have hcont_c : Continuous (fun x : Euc 2 => (⟨-x 0, -x 1⟩ : ℂ)) :=
          (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg)).add
            ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg)).mul
              (continuous_const (y := Complex.I))) |>.congr fun x => by apply Complex.ext <;> simp
        exact (ContinuousAt.comp (g := Complex.arg) (f := fun x : Euc 2 => (⟨-x 0, -x 1⟩ : ℂ))
          (Complex.continuousAt_arg hslit) hcont_c.continuousAt).add continuousAt_const
      have hpair_cont : ContinuousAt (fun x : Euc 2 => (‖x‖, Complex.arg ⟨-x 0, -x 1⟩ + Real.pi)) u₀ :=
        continuous_norm.continuousAt.prodMk harg_neg_cont
      have hΨ_at : ContinuousAt Ψ (‖u₀‖, Complex.arg ⟨-u₀ 0, -u₀ 1⟩ + Real.pi) :=
        hΨ_cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hu₀, trivial⟩)
      exact ((ContinuousAt.comp (g := Ψ) (f := fun x : Euc 2 => (‖x‖, Complex.arg ⟨-x 0, -x 1⟩ + Real.pi))
        hΨ_at hpair_cont).congr hev.symm).continuousWithinAt
    · have hpair_cont : ContinuousAt (fun x : Euc 2 => (‖x‖, Complex.arg ⟨x 0, x 1⟩)) u₀ :=
        continuous_norm.continuousAt.prodMk (harg_of_pos_re u₀ hu₀ hneg)
      have hΨ_at : ContinuousAt Ψ (‖u₀‖, Complex.arg ⟨u₀ 0, u₀ 1⟩) :=
        hΨ_cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hu₀, trivial⟩)
      exact (ContinuousAt.comp (g := Ψ) (f := fun x : Euc 2 => (‖x‖, Complex.arg ⟨x 0, x 1⟩))
        hΨ_at hpair_cont).continuousWithinAt
  -- Upgrade continuous lift `Θ` to `ContDiffOn ℝ ∞ Θ A` locally via `arctan`!
  refine ⟨Θ, fun u₀ hu₀ => ?_, fun u h1 h2 => hΘ_eq u ⟨h1, h2⟩⟩
  let R : Euc 2 → Euc 2 := fun u => unitCircleProd (euc2Unit (-Θ u₀)) (Q u)
  have hR_cinf : ContDiffAt ℝ ∞ R u₀ := by
    have hQ_at : ContDiffAt ℝ ∞ Q u₀ := (hQ u₀ hu₀).contDiffAt (hA_open.mem_nhds hu₀)
    exact contDiff_unitCircleProd.contDiffAt.comp u₀ (contDiffAt_const.prodMk hQ_at)
  have hR_u₀ : R u₀ = euc2Unit 0 := by
    dsimp only [R]
    rw [← hΘ_eq u₀ hu₀, unitCircleProd_euc2Unit, neg_add_cancel]
  have hR0_pos : 0 < R u₀ 0 := by rw [hR_u₀]; change 0 < Real.cos 0; simp
  have hR_cont : ContinuousAt R u₀ := hR_cinf.continuousAt
  have hΘ_at : ContinuousAt Θ u₀ := (hΘ_cont u₀ hu₀).continuousAt (hA_open.mem_nhds hu₀)
  -- Near `u₀`, `R u 0 > 0` and `|Θ u - Θ u₀| < π / 2`, so `Θ u = Θ u₀ + arctan (R u 1 / R u 0)`!
  have hR0_ev : ∀ᶠ u in nhds u₀, 0 < R u 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp hR_cont).eventually
      (isOpen_Ioi.mem_nhds hR0_pos)
  have hΘ_close : ∀ᶠ u in nhds u₀, |Θ u - Θ u₀| < Real.pi / 2 := by
    have hsub : ContinuousAt (fun u => Θ u - Θ u₀) u₀ := hΘ_at.sub continuousAt_const
    have h0 : |Θ u₀ - Θ u₀| < Real.pi / 2 := by simp [Real.pi_pos]
    exact (continuous_abs.continuousAt.comp hsub).eventually (isOpen_Iio.mem_nhds h0)
  have hev_eq : Θ =ᶠ[nhds u₀] fun u => Θ u₀ + Real.arctan (R u 1 / R u 0) := by
    filter_upwards [hA_open.mem_nhds hu₀, hR0_ev, hΘ_close] with u hu hR0 hclose
    have hRu : R u = euc2Unit (Θ u - Θ u₀) := by
      dsimp only [R]
      rw [← hΘ_eq u hu, unitCircleProd_euc2Unit]; congr 1; ring
    have hcos : R u 0 = Real.cos (Θ u - Θ u₀) := congrArg (fun v : Euc 2 => v 0) hRu
    have hsin : R u 1 = Real.sin (Θ u - Θ u₀) := congrArg (fun v : Euc 2 => v 1) hRu
    rw [hsin, hcos, ← Real.tan_eq_sin_div_cos]
    rw [abs_lt] at hclose
    rw [Real.arctan_tan hclose.1 hclose.2]
    ring
  have hloc_cinf : ContDiffAt ℝ ∞ (fun u => Θ u₀ + Real.arctan (R u 1 / R u 0)) u₀ := by
    have hR0_cinf : ContDiffAt ℝ ∞ (fun u => R u 0) u₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp u₀ hR_cinf
    have hR1_cinf : ContDiffAt ℝ ∞ (fun u => R u 1) u₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp u₀ hR_cinf
    exact contDiffAt_const.add
      (Real.contDiff_arctan.contDiffAt.comp u₀ (hR1_cinf.div hR0_cinf (ne_of_gt hR0_pos)))
  exact (hloc_cinf.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- **Exact `±2` Framing Twist of `kinkMap s` on the Circle `‖p‖ = 1/2`**:
Along the boundary circle `p(t) = (1/2) • euc2Unit t`, the `SO(2)` transition matrix between
the `kinkMap` interior normal 2-frame `(houseP1, houseP2)` and the exterior background normal
2-frame `(houseN1, houseN2)` has exact integer winding number `+2` for `s = true` (positive kink)
and `-2` for `s = false` (negative kink) — equivalently `(⟪houseN1, houseP1⟫, ⟪houseN1, houseP2⟫)`
has winding `-2` for `s = true` and `+2` for `s = false`! -/
theorem kinkMap_householder_transition_winding (s : Bool) :
    windingInt (fun t =>
      let τ := kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t)
      WithLp.toLp 2 ![⟪houseP1 τ, houseN1 τ⟫, ⟪houseP1 τ, houseN2 τ⟫]) =
    if s then 2 else -2 := by
  let p : ℝ → Euc 2 := fun t => (1 / 2 : ℝ) • euc2Unit t
  let τ : ℝ → Euc 3 := fun t => kinkTauHat s (p t)
  have hp_norm : ∀ t, ‖p t‖ = 1 / 2 := fun t => by
    simp [p, norm_smul, euc2Unit_norm]
  have hp_cinf : ContDiff ℝ ∞ p := contDiff_euc2Unit.const_smul (1 / 2 : ℝ)
  -- Smoothness of `kinkTau s` and `kinkTauHat s`
  have hk_cinf : ContDiff ℝ ∞ (kinkTau s) := by
    have hp0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hα : ContDiff ℝ ∞ (fun q : Euc 2 => kinkAlpha (q 0)) := kinkAlpha_contDiff.comp hp0
    have hdα : ContDiff ℝ ∞ (fun q : Euc 2 => deriv kinkAlpha (q 0)) := kinkAlpha_contDiff.deriv'.comp hp0
    have hγ : ContDiff ℝ ∞ (fun q : Euc 2 => kinkGamma (q 1)) := kinkGamma_contDiff.comp hp1
    have hη : ContDiff ℝ ∞ (fun q : Euc 2 => kinkEta (q 0)) := kinkEta_contDiff.comp hp0
    have hdη : ContDiff ℝ ∞ (fun q : Euc 2 => deriv kinkEta (q 0)) := kinkEta_contDiff.deriv'.comp hp0
    have hW_cd : ContDiff ℝ ∞ kinkW := (contDiff_const.sub (contDiff_id.pow 2)).mul kinkAlpha_contDiff
    have hdW : ContDiff ℝ ∞ (fun q : Euc 2 => deriv kinkW (q 0)) := hW_cd.deriv'.comp hp0
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.sub ((contDiff_const.mul hγ).mul (hα.add (hp0.mul hdα)))
    · exact (((contDiff_const.mul hp1).mul hγ).mul (hη.add (hp0.mul hdη)))
    · exact hγ.mul hdW
  have hτ_c1 : ContDiff ℝ 1 τ := by
    have hkt_cinf : ContDiff ℝ ∞ (kinkTauHat s) := by
      have h0 : ContDiff ℝ ∞ (fun q => kinkTau s q 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hk_cinf
      have h1 : ContDiff ℝ ∞ (fun q => kinkTau s q 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hk_cinf
      have h2 : ContDiff ℝ ∞ (fun q => kinkTau s q 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hk_cinf
      have hsq : ContDiff ℝ ∞ (fun q => kinkTau s q 0 ^ 2 + kinkTau s q 1 ^ 2 + kinkTau s q 2 ^ 2) :=
        ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)
      have hpos : ∀ q, kinkTau s q 0 ^ 2 + kinkTau s q 1 ^ 2 + kinkTau s q 2 ^ 2 ≠ 0 := fun q => by
        have hne := kinkTau_ne_zero s q
        intro h0z
        apply hne
        ext i; fin_cases i
        · change kinkTau s q 0 = 0
          nlinarith [sq_nonneg (kinkTau s q 0), sq_nonneg (kinkTau s q 1), sq_nonneg (kinkTau s q 2)]
        · change kinkTau s q 1 = 0
          nlinarith [sq_nonneg (kinkTau s q 0), sq_nonneg (kinkTau s q 1), sq_nonneg (kinkTau s q 2)]
        · change kinkTau s q 2 = 0
          nlinarith [sq_nonneg (kinkTau s q 0), sq_nonneg (kinkTau s q 1), sq_nonneg (kinkTau s q 2)]
      have hsqrt : ContDiff ℝ ∞ (fun q => Real.sqrt (kinkTau s q 0 ^ 2 + kinkTau s q 1 ^ 2 + kinkTau s q 2 ^ 2)) :=
        hsq.sqrt hpos
      have hinv : ContDiff ℝ ∞ (fun q => (Real.sqrt (kinkTau s q 0 ^ 2 + kinkTau s q 1 ^ 2 + kinkTau s q 2 ^ 2))⁻¹) :=
        hsqrt.inv fun q => ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (hpos q).symm))
      have heq_hat : kinkTauHat s =
          fun q => (Real.sqrt (kinkTau s q 0 ^ 2 + kinkTau s q 1 ^ 2 + kinkTau s q 2 ^ 2))⁻¹ • kinkTau s q := by
        funext q
        simp only [kinkTauHat, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      rw [heq_hat]
      exact hinv.smul hk_cinf
    exact (hkt_cinf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (hp_cinf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  -- On `‖p t‖ = 1/2`, `(-p t 0) * τ t 2 + (signReal s * p t 1) * τ t 1 > 0`, so `τ t 1 ^ 2 + τ t 2 ^ 2 > 0`!
  have hquad_pos : ∀ t, 0 < (-p t 0) * τ t 2 + (signReal s * p t 1) * τ t 1 := fun t => by
    have hhalf := (kinkTau_antipode_and_halfCircle s).2 (p t) (hp_norm t)
    have hnorm_pos : 0 < ‖kinkTau s (p t)‖ := norm_pos_iff.mpr (kinkTau_ne_zero s (p t))
    have hinv_pos : 0 < ‖kinkTau s (p t)‖⁻¹ := inv_pos.mpr hnorm_pos
    have h1 : τ t 1 = ‖kinkTau s (p t)‖⁻¹ * kinkTau s (p t) 1 := rfl
    have h2 : τ t 2 = ‖kinkTau s (p t)‖⁻¹ * kinkTau s (p t) 2 := rfl
    rw [h1, h2]
    have hfac : (-p t 0) * (‖kinkTau s (p t)‖⁻¹ * kinkTau s (p t) 2) +
        (signReal s * p t 1) * (‖kinkTau s (p t)‖⁻¹ * kinkTau s (p t) 1) =
        ‖kinkTau s (p t)‖⁻¹ * ((-p t 0) * kinkTau s (p t) 2 + (signReal s * p t 1) * kinkTau s (p t) 1) := by ring
    rw [hfac]
    exact mul_pos hinv_pos hhalf.2
  have hcd_pos : ∀ t, 0 < τ t 1 ^ 2 + τ t 2 ^ 2 := fun t => by
    have hq := hquad_pos t
    by_contra hle; push Not at hle
    have h1 : τ t 1 = 0 := by nlinarith [sq_nonneg (τ t 1), sq_nonneg (τ t 2)]
    have h2 : τ t 2 = 0 := by nlinarith [sq_nonneg (τ t 1), sq_nonneg (τ t 2)]
    rw [h1, h2] at hq; norm_num at hq
  let ρ : ℝ → ℝ := fun t => Real.sqrt (τ t 1 ^ 2 + τ t 2 ^ 2)
  have hρ_pos : ∀ t, 0 < ρ t := fun t => Real.sqrt_pos.mpr (hcd_pos t)
  let u : ℝ → Euc 2 := fun t => WithLp.toLp 2 ![τ t 2 / ρ t, -(τ t 1) / ρ t]
  have hu_c1 : ContDiff ℝ 1 u := by
    have h1 : ContDiff ℝ 1 (fun t => τ t 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hτ_c1
    have h2 : ContDiff ℝ 1 (fun t => τ t 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hτ_c1
    have hρ_c1 : ContDiff ℝ 1 ρ := ((h1.pow 2).add (h2.pow 2)).sqrt fun t => ne_of_gt (hcd_pos t)
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact h2.div hρ_c1 fun t => ne_of_gt (hρ_pos t)
        · exact h1.neg.div hρ_c1 fun t => ne_of_gt (hρ_pos t))
  have hu_unit : ∀ t, u t 0 ^ 2 + u t 1 ^ 2 = 1 := fun t => by
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hρsq : ρ t ^ 2 = τ t 1 ^ 2 + τ t 2 ^ 2 := Real.sq_sqrt (le_of_lt (hcd_pos t))
    have hρne : ρ t ≠ 0 := ne_of_gt (hρ_pos t)
    field_simp [hρne]
    linarith
  have hp_per : p (2 * Real.pi) = p 0 := by
    have he : euc2Unit (2 * Real.pi) = euc2Unit 0 := by
      ext i; fin_cases i
      · change Real.cos (2 * Real.pi) = Real.cos 0; simp
      · change Real.sin (2 * Real.pi) = Real.sin 0; simp
    simp [p, he]
  have hu_per : u (2 * Real.pi) = u 0 := by
    simp [u, ρ, τ, hp_per]
  -- Exact identity: transition vector equals `unitCircleProd (u t) (u t)`!
  have htrans_eq : (fun t => WithLp.toLp 2 ![⟪houseP1 (τ t), houseN1 (τ t)⟫, ⟪houseP1 (τ t), houseN2 (τ t)⟫]) =
      fun t => unitCircleProd (u t) (u t) := by
    funext t
    have hht := householder_transition_exact (kinkTauHat_norm_sq s (p t)) (ne_of_gt (hcd_pos t))
    have hρsq : ρ t ^ 2 = τ t 1 ^ 2 + τ t 2 ^ 2 := Real.sq_sqrt (le_of_lt (hcd_pos t))
    have hρne : ρ t ≠ 0 := ne_of_gt (hρ_pos t)
    ext i; fin_cases i
    · change ⟪houseP1 (τ t), houseN1 (τ t)⟫ = u t 0 * u t 0 - u t 1 * u t 1
      rw [hht.1]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hρsq]; field_simp [hρne]; rfl
    · change ⟪houseP1 (τ t), houseN2 (τ t)⟫ = u t 0 * u t 1 + u t 1 * u t 0
      rw [hht.2.1]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hρsq]; field_simp [hρne]; ring
  rw [htrans_eq, windingInt_mul hu_c1 hu_c1 hu_unit hu_unit hu_per hu_per]
  -- Compare `u` with `v(t) = (-cos t, -signReal s * sin t) = euc2Unit (k * t + π)` where `k = if s then 1 else -1`!
  let k : ℤ := if s then 1 else -1
  let v : ℝ → Euc 2 := fun t => euc2Unit ((k : ℝ) * t + Real.pi)
  have hv_coords : ∀ t, v t 0 = -Real.cos t ∧ v t 1 = -(signReal s) * Real.sin t := fun t => by
    cases s
    · simp only [k, v, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one, signReal]
      constructor
      · change Real.cos ((-1) * t + Real.pi) = -Real.cos t
        rw [show (-1 : ℝ) * t + Real.pi = Real.pi - t by ring, Real.cos_pi_sub]
      · change Real.sin ((-1) * t + Real.pi) = -(-1) * Real.sin t
        rw [show (-1 : ℝ) * t + Real.pi = Real.pi - t by ring, Real.sin_pi_sub]; ring
    · simp only [k, v, ↓reduceIte, Int.cast_one, one_mul, signReal]
      constructor
      · change Real.cos (t + Real.pi) = -Real.cos t; exact Real.cos_add_pi t
      · change Real.sin (t + Real.pi) = -(1) * Real.sin t; rw [Real.sin_add_pi]; ring
  have hv_c1 : ContDiff ℝ 1 v :=
    (contDiff_euc2Unit.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hv_per : v (2 * Real.pi) = v 0 := by
    ext i; fin_cases i
    · change v (2 * Real.pi) 0 = v 0 0; rw [(hv_coords _).1, (hv_coords _).1]; simp
    · change v (2 * Real.pi) 1 = v 0 1; rw [(hv_coords _).2, (hv_coords _).2]; simp
  have hinner_pos : ∀ t, 0 < u t 0 * v t 0 + u t 1 * v t 1 := fun t => by
    have hq := hquad_pos t
    have hp0 : p t 0 = (1 / 2 : ℝ) * Real.cos t := by simp [p, euc2Unit]
    have hp1 : p t 1 = (1 / 2 : ℝ) * Real.sin t := by simp [p, euc2Unit]
    rw [hp0, hp1] at hq
    rw [(hv_coords t).1, (hv_coords t).2]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfac : (τ t 2 / ρ t) * (-Real.cos t) + (-(τ t 1) / ρ t) * (-(signReal s) * Real.sin t) =
        (2 / ρ t) * ((-((1 / 2 : ℝ) * Real.cos t)) * τ t 2 + (signReal s * ((1 / 2 : ℝ) * Real.sin t)) * τ t 1) := by
      have hρne : ρ t ≠ 0 := ne_of_gt (hρ_pos t)
      field_simp [hρne]
    rw [hfac]
    exact mul_pos (div_pos two_pos (hρ_pos t)) hq
  rw [windingInt_eq_of_inner_pos hu_c1 hv_c1 hu_unit (fun t => euc2Unit_norm_sq _) hu_per hv_per hinner_pos]
  rw [windingInt_euc2Unit_linear k Real.pi]
  cases s <;> norm_num [k]

/-- **Explicit `Spin(4) = S³ × S³` Parity Criterion**:
For a `2π`-periodic `C¹` `SO(2)` rotation loop `q(t) = euc2Unit (θ t)` acting on the normal 2-plane
`ℝ² ⊆ ℝ⁴` (fixing the tangent 2-plane), the unique continuous half-angle lift in the spin double
cover `S¹ ↪ Spin(4)` (`t ↦ euc2Unit (θ t / 2)`) closes up at `t = 2π` **if and only if** the
integer winding number `windingInt q` is **even**! -/
theorem spin4_rot23_closed_lift_iff_even {q : ℝ → Euc 2}
    (hq : ContDiff ℝ 1 q)
    (hunit : ∀ t, q t 0 ^ 2 + q t 1 ^ 2 = 1)
    (hper : q (2 * Real.pi) = q 0)
    {θ₀ : ℝ} (_h0 : q 0 = euc2Unit θ₀) :
    euc2Unit (angleLift q θ₀ (2 * Real.pi) / 2) = euc2Unit (angleLift q θ₀ 0 / 2) ↔
    Even (windingInt q) := by
  have hcast := windingInt_cast_eq hq hunit hper
  have hdiff : angleLift q θ₀ (2 * Real.pi) - angleLift q θ₀ 0 = (windingInt q : ℝ) * (2 * Real.pi) := by
    have h1 : angleLift q θ₀ (2 * Real.pi) - angleLift q θ₀ 0 = ∫ τ in (0 : ℝ)..(2 * Real.pi), angVel q τ := by
      simp [angleLift]
    rw [h1]
    unfold windingReal at hcast
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact ((eq_div_iff hpi).mp hcast).symm
  have hhalf : angleLift q θ₀ (2 * Real.pi) / 2 = angleLift q θ₀ 0 / 2 + (windingInt q : ℝ) * Real.pi := by
    linarith
  rw [hhalf]
  constructor
  · intro heq
    have hcos : Real.cos (angleLift q θ₀ 0 / 2 + (windingInt q : ℝ) * Real.pi) =
        Real.cos (angleLift q θ₀ 0 / 2) := congrArg (fun v : Euc 2 => v 0) heq
    have hsin : Real.sin (angleLift q θ₀ 0 / 2 + (windingInt q : ℝ) * Real.pi) =
        Real.sin (angleLift q θ₀ 0 / 2) := congrArg (fun v : Euc 2 => v 1) heq
    have hc1 : Real.cos ((windingInt q : ℝ) * Real.pi) = 1 := by
      have h := Real.cos_sub (angleLift q θ₀ 0 / 2 + (windingInt q : ℝ) * Real.pi) (angleLift q θ₀ 0 / 2)
      rw [show angleLift q θ₀ 0 / 2 + (windingInt q : ℝ) * Real.pi - angleLift q θ₀ 0 / 2 =
        (windingInt q : ℝ) * Real.pi by ring] at h
      rw [h, hcos, hsin]
      nlinarith [Real.cos_sq_add_sin_sq (angleLift q θ₀ 0 / 2)]
    rcases (Real.cos_eq_one_iff _).mp hc1 with ⟨m, hm⟩
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have h2m : (windingInt q : ℝ) = ((2 * m : ℤ) : ℝ) := by
      push_cast
      have : (windingInt q : ℝ) * Real.pi = (2 * (m : ℝ)) * Real.pi := by linarith
      exact mul_right_cancel₀ hpi_ne this
    exact ⟨m, by have := Int.cast_injective h2m; omega⟩
  · rintro ⟨m, hm⟩
    have harg : (windingInt q : ℝ) * Real.pi = (m : ℤ) * (2 * Real.pi) := by
      rw [hm]; push_cast; ring
    rw [harg]
    ext i; fin_cases i
    · change Real.cos (angleLift q θ₀ 0 / 2 + (m : ℤ) * (2 * Real.pi)) = Real.cos (angleLift q θ₀ 0 / 2)
      exact Real.cos_add_int_mul_two_pi _ m
    · change Real.sin (angleLift q θ₀ 0 / 2 + (m : ℤ) * (2 * Real.pi)) = Real.sin (angleLift q θ₀ 0 / 2)
      exact Real.sin_add_int_mul_two_pi _ m

end Part2DWindingAndKinkTwist

/-! ## Part 2E — Normal Fiber Transition Algebra, Boundary Splice, Kink Insertion, `Spin(4)` Parity,
and `exists_cinfFramedDisc_rel_inward_collar_4d` -/

section Part2EFramedInnerWhitneyDisc

/-! ### Part 2E.1 — Smooth Radial Transitions & Tubular Retraction Derivative -/

/-- Globally `C^∞` radial transition on `Euc 2`: equals `0` for `‖u‖ ≤ a`, `1` for `b ≤ ‖u‖`,
and takes values in `[0, 1]` everywhere (using `‖u‖ ^ 2` to stay `C^∞` at `0`). -/
def radialStep2D (a b : ℝ) (u : Euc 2) : ℝ :=
  Real.smoothTransition ((‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

lemma contDiff_radialStep2D (a b : ℝ) : ContDiff ℝ ∞ (radialStep2D a b) := by
  have hsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
  exact Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const (b ^ 2 - a ^ 2))

lemma radialStep2D_mem_Icc (a b : ℝ) (u : Euc 2) :
    0 ≤ radialStep2D a b u ∧ radialStep2D a b u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma radialStep2D_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : Euc 2} (hu : ‖u‖ ≤ a) :
    radialStep2D a b u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) (by nlinarith)

lemma radialStep2D_eq_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : Euc 2} (hu : b ≤ ‖u‖) :
    radialStep2D a b u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (by nlinarith)]
  nlinarith [norm_nonneg u]

/-- **Exact ambient derivative of `T.Φ ∘ T.π` at `T.Φ p` (`p ∈ T.U₁`)**:
`fderiv ℝ (T.Φ ∘ T.π) (T.Φ p) = T.P_tan p`! -/
lemma fderiv_tube_Phi_pi
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K) {p : M} (hp : p ∈ T.U₁) :
    fderiv ℝ (T.Φ ∘ T.π) (T.Φ p) = T.P_tan p := by
  let e := chartAt Euc4 p
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
  have hp_src : p ∈ e.source := mem_chart_source Euc4 p
  obtain ⟨hE_cd, hE_tan, hE_nor⟩ := T.tubular_exp_fderiv hp he hp_src
  have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e p) := contMDiffAt_iff_contDiffAt.mp
    ((T.contMDiff_Φ (e.symm (e p))).comp (e p)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hp_src))))
  have hΦe_diff : DifferentiableAt ℝ (T.Φ ∘ e.symm) (e p) := hΦe_cd.differentiableAt (by simp)
  have hE_diff : DifferentiableAt ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0 :=
    hE_cd.differentiableAt (by simp)
  have h0_eq : e (T.π (T.Φ p + 0)) = e p := by rw [add_zero, T.π_comp_Φ p hp]
  have hcomp_fd : HasFDerivAt (fun v : Euc T.N => (T.Φ ∘ e.symm) (e (T.π (T.Φ p + v))))
      ((fderiv ℝ (T.Φ ∘ e.symm) (e p)).comp (fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0)) 0 := by
    have h1 : HasFDerivAt (T.Φ ∘ e.symm) (fderiv ℝ (T.Φ ∘ e.symm) (e p)) (e (T.π (T.Φ p + 0))) := by
      rw [h0_eq]; exact hΦe_diff.hasFDerivAt
    exact h1.comp (0 : Euc T.N) hE_diff.hasFDerivAt
  have hev : (fun v : Euc T.N => (T.Φ ∘ e.symm) (e (T.π (T.Φ p + v)))) =ᶠ[𝓝 (0 : Euc T.N)]
      fun v => (T.Φ ∘ T.π) (T.Φ p + v) := by
    have hO : IsOpen {v : Euc T.N | T.Φ p + v ∈ T.W ∧ T.π (T.Φ p + v) ∈ e.source} := by
      have h1 : IsOpen {v : Euc T.N | T.Φ p + v ∈ T.W} :=
        T.isOpen_W.preimage (continuous_const.add continuous_id)
      have hcont : ContinuousOn (fun v : Euc T.N => T.π (T.Φ p + v)) {v | T.Φ p + v ∈ T.W} :=
        T.contMDiffOn_π.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          (fun _ hv => hv)
      exact hcont.isOpen_inter_preimage h1 e.open_source
    have h0_mem : (0 : Euc T.N) ∈ {v : Euc T.N | T.Φ p + v ∈ T.W ∧ T.π (T.Φ p + v) ∈ e.source} :=
      ⟨by rw [add_zero]; exact T.Φ_U₁_subset_W ⟨p, hp, rfl⟩,
       by rw [add_zero, T.π_comp_Φ p hp]; exact hp_src⟩
    filter_upwards [hO.mem_nhds h0_mem] with v hv
    change T.Φ (e.symm (e (T.π (T.Φ p + v)))) = T.Φ (T.π (T.Φ p + v))
    rw [e.left_inv hv.2]
  have hshift_fd : HasFDerivAt (fun v : Euc T.N => (T.Φ ∘ T.π) (T.Φ p + v))
      ((fderiv ℝ (T.Φ ∘ e.symm) (e p)).comp (fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0)) 0 :=
    hcomp_fd.congr_of_eventuallyEq hev.symm
  have hΦπ_at : ContDiffAt ℝ ∞ (T.Φ ∘ T.π) (T.Φ p) := contMDiffAt_iff_contDiffAt.mp
    ((T.contMDiff_Φ _).comp (T.Φ p)
      (T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds (T.Φ_U₁_subset_W ⟨p, hp, rfl⟩))))
  have hshift_fd2 : HasFDerivAt (fun v : Euc T.N => (T.Φ ∘ T.π) (T.Φ p + v))
      (fderiv ℝ (T.Φ ∘ T.π) (T.Φ p)) 0 := by
    have h1 : HasFDerivAt (T.Φ ∘ T.π) (fderiv ℝ (T.Φ ∘ T.π) (T.Φ p)) (T.Φ p + 0) := by
      simpa [add_zero] using (hΦπ_at.differentiableAt (by simp)).hasFDerivAt
    have hc := h1.comp (0 : Euc T.N) ((hasFDerivAt_id (0 : Euc T.N)).const_add (T.Φ p))
    rw [ContinuousLinearMap.comp_id] at hc
    exact hc
  have hL_eq : fderiv ℝ (T.Φ ∘ T.π) (T.Φ p) =
      (fderiv ℝ (T.Φ ∘ e.symm) (e p)).comp (fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0) :=
    hshift_fd2.unique hshift_fd
  rw [hL_eq]
  have hP_eq := T.P_tan_eq_chart p (T.U₁_subset_U₀ hp) e he hp_src
  have hA_inj := T.immersion_Φ p (T.U₁_subset_U₀ hp) e he hp_src
  apply ContinuousLinearMap.ext; intro w
  set w_tan := T.P_tan p w
  set w_nor := w - w_tan
  have hw_split : w = w_tan + w_nor := by dsimp [w_nor]; abel
  have hP_idem : T.P_tan p w_tan = w_tan := by
    dsimp only [w_tan]; rw [hP_eq]; exact orthoProjOfInj_idempotent hA_inj w
  have hP_nor : T.P_tan p w_nor = 0 := by
    dsimp [w_nor]; rw [map_sub, hP_idem, sub_self]
  have htan_range : w_tan ∈ LinearMap.range (fderiv ℝ (T.Φ ∘ e.symm) (e p)).toLinearMap := by
    dsimp [w_tan]; rw [hP_eq]
    exact orthoProjOfInj_mem_range (fderiv ℝ (T.Φ ∘ e.symm) (e p)) w
  rcases htan_range with ⟨h, hh⟩
  conv_lhs => rw [hw_split]
  rw [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hE_nor w_nor hP_nor, map_zero, add_zero]
  change (fderiv ℝ (T.Φ ∘ e.symm) (e p)) h = w_tan at hh
  rw [← hh, hE_tan h]

/-- Helper: `T.P_tan p` is symmetric and idempotent on `p ∈ T.U₀`, and maps `Euc T.N` onto the
4-dimensional tangent space `range (fderiv (T.Φ ∘ e.symm) (e p))`. -/
lemma tube_P_tan_idem_and_symm
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K) {p : M} (hp : p ∈ T.U₀) :
    (∀ v, T.P_tan p (T.P_tan p v) = T.P_tan p v) ∧
    (∀ u v, ⟪T.P_tan p u, v⟫ = ⟪u, T.P_tan p v⟫) ∧
    (∀ v, ‖T.P_tan p v‖ ≤ ‖v‖) := by
  let e := chartAt Euc4 p
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
  have hP := T.P_tan_eq_chart p hp e he (mem_chart_source Euc4 p)
  have hinj := T.immersion_Φ p hp e he (mem_chart_source Euc4 p)
  rw [hP]
  exact ⟨orthoProjOfInj_idempotent hinj, orthoProjOfInj_symmetric hinj, norm_orthoProjOfInj_le hinj⟩

/-- Helper: Any `C^∞` map `f : Euc 2 → M` into `T.U₀` has tangent image inside `im(T.P_tan (f u))`. -/
lemma tube_P_tan_fderiv_comp
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {k : ℕ} {f : Euc k → M} {u : Euc k}
    (hf : ContMDiffAt (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc4)) ∞ f u) (hfu : f u ∈ T.U₀) (h : Euc k) :
    T.P_tan (f u) (fderiv ℝ (T.Φ ∘ f) u h) = fderiv ℝ (T.Φ ∘ f) u h := by
  let e := chartAt Euc4 (f u)
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f u)
  have hsrc : f u ∈ e.source := mem_chart_source Euc4 (f u)
  have hP := T.P_tan_eq_chart (f u) hfu e he hsrc
  have hinj := T.immersion_Φ (f u) hfu e he hsrc
  have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (f u)) := contMDiffAt_iff_contDiffAt.mp
    ((T.contMDiff_Φ _).comp (e (f u))
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hsrc))))
  have hef_cd : ContDiffAt ℝ ∞ (e ∘ f) u := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp u hf)
  have hev : (T.Φ ∘ f) =ᶠ[𝓝 u] (T.Φ ∘ e.symm) ∘ (e ∘ f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with z hz
    change T.Φ (f z) = T.Φ (e.symm (e (f z)))
    rw [e.left_inv hz]
  have hfd : fderiv ℝ (T.Φ ∘ f) u = (fderiv ℝ (T.Φ ∘ e.symm) (e (f u))).comp (fderiv ℝ (e ∘ f) u) := by
    rw [hev.fderiv_eq]
    exact ((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp u
      (hef_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hP, hfd, ContinuousLinearMap.comp_apply]
  exact orthoProjOfInj_apply_mem hinj (fderiv ℝ (e ∘ f) u h)

/-- **4D Orthonormal Frame Completeness in `im(T.P_tan p)`**:
If `f : Euc 2 → M` is an immersion at `u` with `f u ∈ T.U₀` and `(ν₀, ν₁)` is an orthonormal
normal 2-frame at `u` (`T.P_tan (f u) ν_i = ν_i`, `⟪D(T.Φ ∘ f) u h, ν_i⟫ = 0`), then EVERY
vector `w ∈ Euc T.N` with `T.P_tan (f u) w = w` and `∀ h, ⟪D(T.Φ ∘ f) u h, w⟫ = 0` lies in
`span {ν₀, ν₁}` and satisfies `w = ⟪ν₀, w⟫ • ν₀ + ⟪ν₁, w⟫ • ν₁`! -/
lemma normalFiber_decomp_2_4
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {f : Euc 2 → M} {u : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f u)
    (hfu : f u ∈ T.U₀) (himm : IsManifoldImmersionAt 2 4 f u)
    {ν₀ ν₁ : Euc T.N}
    (hν₀_n : ‖ν₀‖ = 1) (hν₁_n : ‖ν₁‖ = 1) (hν01 : ⟪ν₀, ν₁⟫ = 0)
    (hPν₀ : T.P_tan (f u) ν₀ = ν₀) (hPν₁ : T.P_tan (f u) ν₁ = ν₁)
    (horth_ν : ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) u h, ν₀⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ f) u h, ν₁⟫ = 0)
    {w : Euc T.N} (hPw : T.P_tan (f u) w = w)
    (horth_w : ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) u h, w⟫ = 0) :
    w = ⟪ν₀, w⟫ • ν₀ + ⟪ν₁, w⟫ • ν₁ := by
  let e := chartAt Euc4 (f u)
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f u)
  have hsrc : f u ∈ e.source := mem_chart_source Euc4 (f u)
  have hP := T.P_tan_eq_chart (f u) hfu e he hsrc
  have hA_inj := T.immersion_Φ (f u) hfu e he hsrc
  let A : Euc4 →L[ℝ] Euc T.N := fderiv ℝ (T.Φ ∘ e.symm) (e (f u))
  let W : Submodule ℝ (Euc T.N) := LinearMap.range A.toLinearMap
  have hfinW : Module.finrank ℝ W = 4 := by
    rw [LinearMap.finrank_range_of_inj hA_inj, finrank_euclideanSpace_fin]
  have hmemW : ∀ z : Euc T.N, T.P_tan (f u) z = z → z ∈ W := fun z hz => by
    rw [← hz, hP]; exact orthoProjOfInj_mem_range A z
  -- Tangent basis `t₀, t₁` in `W`
  have hdf_inj : Function.Injective (fderiv ℝ (T.Φ ∘ f) u) := by
    have hef_inj : Function.Injective (fderiv ℝ (e ∘ f) u) :=
      (isManifoldImmersionAt_iff_chart hf he hsrc).mp himm
    have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (f u)) := contMDiffAt_iff_contDiffAt.mp
      ((T.contMDiff_Φ _).comp (e (f u))
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc))))
    have hef_cd : ContDiffAt ℝ ∞ (e ∘ f) u := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp u hf)
    have hev : (T.Φ ∘ f) =ᶠ[𝓝 u] (T.Φ ∘ e.symm) ∘ (e ∘ f) := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with z hz
      change T.Φ (f z) = T.Φ (e.symm (e (f z))); rw [e.left_inv hz]
    have hfd : fderiv ℝ (T.Φ ∘ f) u = A.comp (fderiv ℝ (e ∘ f) u) := by
      rw [hev.fderiv_eq]
      exact ((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp u
        (hef_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]; exact hA_inj.comp hef_inj
  let e0 : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)
  let t₀ : Euc T.N := fderiv ℝ (T.Φ ∘ f) u e0
  let t₁ : Euc T.N := fderiv ℝ (T.Φ ∘ f) u e1
  have ht₀_W : t₀ ∈ W := hmemW t₀ (tube_P_tan_fderiv_comp T hf hfu e0)
  have ht₁_W : t₁ ∈ W := hmemW t₁ (tube_P_tan_fderiv_comp T hf hfu e1)
  let B : Fin 4 → W := ![⟨t₀, ht₀_W⟩, ⟨t₁, ht₁_W⟩, ⟨ν₀, hmemW ν₀ hPν₀⟩, ⟨ν₁, hmemW ν₁ hPν₁⟩]
  have hB_li : LinearIndependent ℝ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • t₀ + c 1 • t₁ + c 2 • ν₀ + c 3 • ν₁ = 0 := by
      have hval := congrArg Subtype.val hc
      simp only [Fin.sum_univ_four, B, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Submodule.coe_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at hval
      exact hval
    have hc2 : c 2 = 0 := by
      have h0 := congrArg (fun z => ⟪z, ν₀⟫) hsum
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
        t₀, t₁, (horth_ν e0).1, (horth_ν e1).1, real_inner_self_eq_norm_sq, hν₀_n] at h0
      rw [real_inner_comm ν₀ ν₁, hν01] at h0
      linarith
    have hc3 : c 3 = 0 := by
      have h0 := congrArg (fun z => ⟪z, ν₁⟫) hsum
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
        t₀, t₁, (horth_ν e0).2, (horth_ν e1).2, real_inner_self_eq_norm_sq, hν₁_n, hν01] at h0
      linarith
    rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero] at hsum
    have hlin : fderiv ℝ (T.Φ ∘ f) u (c 0 • e0 + c 1 • e1) = 0 := by
      rw [map_add, map_smul, map_smul]; exact hsum
    have h0_euc : c 0 • e0 + c 1 • e1 = 0 := hdf_inj (hlin.trans (map_zero _).symm)
    have hc0 : c 0 = 0 := by
      have := congrArg (fun z : Euc 2 => z 0) h0_euc; simp [e0, e1] at this; exact this
    have hc1 : c 1 = 0 := by
      have := congrArg (fun z : Euc 2 => z 1) h0_euc; simp [e0, e1] at this; exact this
    intro i; fin_cases i <;> assumption
  have hspan_top : Submodule.span ℝ (Set.range B) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hB_li, Fintype.card_fin, hfinW]
  let bas : Module.Basis (Fin 4) ℝ W := Module.Basis.mk hB_li hspan_top.ge
  let c : Fin 4 → ℝ := bas.repr ⟨w, hmemW w hPw⟩
  have hc : ∑ i : Fin 4, c i • B i = ⟨w, hmemW w hPw⟩ := by
    simpa [c, bas] using bas.sum_repr ⟨w, hmemW w hPw⟩
  have hval : c 0 • t₀ + c 1 • t₁ + c 2 • ν₀ + c 3 • ν₁ = w := by
    have hv := congrArg Subtype.val hc
    simp only [Fin.sum_univ_four, B, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at hv
    exact hv
  have htan0 : c 0 • t₀ + c 1 • t₁ = 0 := by
    have hw_tan : fderiv ℝ (T.Φ ∘ f) u (c 0 • e0 + c 1 • e1) = c 0 • t₀ + c 1 • t₁ := by
      rw [map_add, map_smul, map_smul]
    have hsq : ‖c 0 • t₀ + c 1 • t₁‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : ⟪c 0 • t₀ + c 1 • t₁, w⟫ = 0 := by
        rw [← hw_tan]; exact horth_w (c 0 • e0 + c 1 • e1)
      have h2 : ⟪c 0 • t₀ + c 1 • t₁, ν₀⟫ = 0 := by
        rw [← hw_tan]; exact (horth_ν (c 0 • e0 + c 1 • e1)).1
      have h3 : ⟪c 0 • t₀ + c 1 • t₁, ν₁⟫ = 0 := by
        rw [← hw_tan]; exact (horth_ν (c 0 • e0 + c 1 • e1)).2
      rw [← hval, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, h2, h3] at h1
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [htan0, zero_add] at hval
  have hc2 : c 2 = ⟪ν₀, w⟫ := by
    rw [← hval, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hν₀_n, hν01]; ring
  have hc3 : c 3 = ⟪ν₁, w⟫ := by
    rw [← hval, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hν₁_n, real_inner_comm ν₀ ν₁, hν01]; ring
  rw [hc2, hc3] at hval; exact hval.symm

/-- **2D Normal Frame Transition Algebra (`normalFrame_transition_algebra`)**:
Given two orthonormal normal 2-frames `(ν₀, ν₁)` and `(μ₀, μ₁)` in the SAME 2D normal fiber,
their transition matrix is in `O(2)`: `⟪ν₀, μ₀⟫² + ⟪ν₁, μ₀⟫² = 1`, `det = ±1`, and when
`det = +1` we have exact `SO(2)` rotation equations! -/
lemma normalFrame_transition_algebra
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {f : Euc 2 → M} {u : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f u)
    (hfu : f u ∈ T.U₀) (himm : IsManifoldImmersionAt 2 4 f u)
    {ν₀ ν₁ μ₀ μ₁ : Euc T.N}
    (hν : ‖ν₀‖ = 1 ∧ ‖ν₁‖ = 1 ∧ ⟪ν₀, ν₁⟫ = 0 ∧ T.P_tan (f u) ν₀ = ν₀ ∧ T.P_tan (f u) ν₁ = ν₁ ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) u h, ν₀⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ f) u h, ν₁⟫ = 0)
    (hμ : ‖μ₀‖ = 1 ∧ ‖μ₁‖ = 1 ∧ ⟪μ₀, μ₁⟫ = 0 ∧ T.P_tan (f u) μ₀ = μ₀ ∧ T.P_tan (f u) μ₁ = μ₁ ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) u h, μ₀⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ f) u h, μ₁⟫ = 0) :
    let a := ⟪ν₀, μ₀⟫
    let b := ⟪ν₁, μ₀⟫
    let c := ⟪ν₀, μ₁⟫
    let d := ⟪ν₁, μ₁⟫
    a ^ 2 + b ^ 2 = 1 ∧ c ^ 2 + d ^ 2 = 1 ∧ a * c + b * d = 0 ∧
    (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    (a * d - b * c = 1 → c = -b ∧ d = a ∧ μ₀ = a • ν₀ + b • ν₁ ∧ μ₁ = (-b) • ν₀ + a • ν₁) := by
  have hμ₀ := normalFiber_decomp_2_4 T hf hfu himm hν.1 hν.2.1 hν.2.2.1 hν.2.2.2.1 hν.2.2.2.2.1
    hν.2.2.2.2.2 hμ.2.2.2.1 (fun h => (hμ.2.2.2.2.2 h).1)
  have hμ₁ := normalFiber_decomp_2_4 T hf hfu himm hν.1 hν.2.1 hν.2.2.1 hν.2.2.2.1 hν.2.2.2.2.1
    hν.2.2.2.2.2 hμ.2.2.2.2.1 (fun h => (hμ.2.2.2.2.2 h).2)
  have h10 : ⟪ν₁, ν₀⟫ = 0 := by rw [real_inner_comm]; exact hν.2.2.1
  have hab : ⟪ν₀, μ₀⟫ ^ 2 + ⟪ν₁, μ₀⟫ ^ 2 = 1 := by
    have h1 : ‖μ₀‖ ^ 2 = 1 := by rw [hμ.1, one_pow]
    rw [← real_inner_self_eq_norm_sq, hμ₀] at h1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν.1, hν.2.1, hν.2.2.1, h10] at h1
    linarith
  have hcd : ⟪ν₀, μ₁⟫ ^ 2 + ⟪ν₁, μ₁⟫ ^ 2 = 1 := by
    have h1 : ‖μ₁‖ ^ 2 = 1 := by rw [hμ.2.1, one_pow]
    rw [← real_inner_self_eq_norm_sq, hμ₁] at h1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν.1, hν.2.1, hν.2.2.1, h10] at h1
    linarith
  have horth : ⟪ν₀, μ₀⟫ * ⟪ν₀, μ₁⟫ + ⟪ν₁, μ₀⟫ * ⟪ν₁, μ₁⟫ = 0 := by
    have h1 := hμ.2.2.1
    conv_lhs at h1 => rw [hμ₀, hμ₁]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν.1, hν.2.1, hν.2.2.1, h10] at h1
    linarith
  have hdet_sq : (⟪ν₀, μ₀⟫ * ⟪ν₁, μ₁⟫ - ⟪ν₁, μ₀⟫ * ⟪ν₀, μ₁⟫) ^ 2 = 1 := by
    linear_combination (⟪ν₀, μ₁⟫ ^ 2 + ⟪ν₁, μ₁⟫ ^ 2) * hab + hcd -
      (⟪ν₀, μ₀⟫ * ⟪ν₀, μ₁⟫ + ⟪ν₁, μ₀⟫ * ⟪ν₁, μ₁⟫) * horth
  refine ⟨hab, hcd, horth, sq_eq_one_iff.mp hdet_sq, fun hdet => ?_⟩
  have hc : ⟪ν₀, μ₁⟫ = -⟪ν₁, μ₀⟫ := by
    linear_combination ⟪ν₀, μ₀⟫ * horth - ⟪ν₁, μ₀⟫ * hdet - ⟪ν₀, μ₁⟫ * hab
  have hd : ⟪ν₁, μ₁⟫ = ⟪ν₀, μ₀⟫ := by
    linear_combination ⟪ν₁, μ₀⟫ * horth + ⟪ν₀, μ₀⟫ * hdet - ⟪ν₁, μ₁⟫ * hab
  exact ⟨hc, hd, hμ₀, by rw [hμ₁, hc, hd]⟩

/-- **Composition of Oriented Normal Frame Transitions = `unitCircleProd`**:
For 3 orthonormal normal 2-frames `a, b, c` in the SAME 2D normal fiber with `det(a→b) = 1`
and `det(b→c) = 1`, we have `det(a→c) = 1` and `(a→c) = unitCircleProd (a→b) (b→c)`. -/
lemma normalFrame_transition_mul
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {f : Euc 2 → M} {u : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f u)
    (hfu : f u ∈ T.U₀) (himm : IsManifoldImmersionAt 2 4 f u)
    {a₀ a₁ b₀ b₁ c₀ c₁ : Euc T.N}
    (ha : ‖a₀‖ = 1 ∧ ‖a₁‖ = 1 ∧ ⟪a₀, a₁⟫ = 0 ∧ T.P_tan (f u) a₀ = a₀ ∧ T.P_tan (f u) a₁ = a₁ ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) u h, a₀⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ f) u h, a₁⟫ = 0)
    (hb : ‖b₀‖ = 1 ∧ ‖b₁‖ = 1 ∧ ⟪b₀, b₁⟫ = 0 ∧ T.P_tan (f u) b₀ = b₀ ∧ T.P_tan (f u) b₁ = b₁ ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) u h, b₀⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ f) u h, b₁⟫ = 0)
    (hc : ‖c₀‖ = 1 ∧ ‖c₁‖ = 1 ∧ ⟪c₀, c₁⟫ = 0 ∧ T.P_tan (f u) c₀ = c₀ ∧ T.P_tan (f u) c₁ = c₁ ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) u h, c₀⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ f) u h, c₁⟫ = 0)
    (hab_pos : ⟪a₀, b₀⟫ * ⟪a₁, b₁⟫ - ⟪a₁, b₀⟫ * ⟪a₀, b₁⟫ = 1)
    (hbc_pos : ⟪b₀, c₀⟫ * ⟪b₁, c₁⟫ - ⟪b₁, c₀⟫ * ⟪b₀, c₁⟫ = 1) :
    (⟪a₀, c₀⟫ * ⟪a₁, c₁⟫ - ⟪a₁, c₀⟫ * ⟪a₀, c₁⟫ = 1) ∧
    WithLp.toLp 2 ![⟪a₀, c₀⟫, ⟪a₁, c₀⟫] =
      unitCircleProd (WithLp.toLp 2 ![⟪a₀, b₀⟫, ⟪a₁, b₀⟫]) (WithLp.toLp 2 ![⟪b₀, c₀⟫, ⟪b₁, c₀⟫]) := by
  obtain ⟨h1, _, _, _, h1_pos⟩ := normalFrame_transition_algebra T hf hfu himm ha hb
  obtain ⟨h2, _, _, _, h2_pos⟩ := normalFrame_transition_algebra T hf hfu himm hb hc
  obtain ⟨hab01, hab11, hb0_eq, hb1_eq⟩ := h1_pos hab_pos
  obtain ⟨hbc01, hbc11, hc0_eq, hc1_eq⟩ := h2_pos hbc_pos
  have ha01 : ⟪a₀, a₁⟫ = 0 := ha.2.2.1
  have ha10 : ⟪a₁, a₀⟫ = 0 := by rw [real_inner_comm]; exact ha01
  have ha00 : ⟪a₀, a₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha.1, one_pow]
  have ha11 : ⟪a₁, a₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha.2.1, one_pow]
  have hac00 : ⟪a₀, c₀⟫ = ⟪a₀, b₀⟫ * ⟪b₀, c₀⟫ - ⟪a₁, b₀⟫ * ⟪b₁, c₀⟫ := by
    conv_lhs => rw [hc0_eq]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hab01]; ring
  have hac10 : ⟪a₁, c₀⟫ = ⟪a₀, b₀⟫ * ⟪b₁, c₀⟫ + ⟪a₁, b₀⟫ * ⟪b₀, c₀⟫ := by
    conv_lhs => rw [hc0_eq]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hab11]; ring
  have hac01 : ⟪a₀, c₁⟫ = -⟪a₀, b₀⟫ * ⟪b₁, c₀⟫ - ⟪a₁, b₀⟫ * ⟪b₀, c₀⟫ := by
    conv_lhs => rw [hc1_eq]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hab01]; ring
  have hac11 : ⟪a₁, c₁⟫ = ⟪a₀, b₀⟫ * ⟪b₀, c₀⟫ - ⟪a₁, b₀⟫ * ⟪b₁, c₀⟫ := by
    conv_lhs => rw [hc1_eq]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hab11]; ring
  refine ⟨?_, ?_⟩
  · rw [hac00, hac10, hac01, hac11]
    linear_combination (⟪b₀, c₀⟫ ^ 2 + ⟪b₁, c₀⟫ ^ 2) * h1 + h2
  · ext i; fin_cases i
    · change ⟪a₀, c₀⟫ = ⟪a₀, b₀⟫ * ⟪b₀, c₀⟫ - ⟪a₁, b₀⟫ * ⟪b₁, c₀⟫; exact hac00
    · change ⟪a₁, c₀⟫ = ⟪a₀, b₀⟫ * ⟪b₁, c₀⟫ + ⟪a₁, b₀⟫ * ⟪b₀, c₀⟫; exact hac10

/-- Clean helper: `manNormalProj T f u` projects `Euc T.N` orthogonally onto the normal fiber
of `f` at `u` (`im(T.P_tan (f u)) ∩ (im D(T.Φ ∘ f) u)⊥`). -/
lemma manNormalProj_specs
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {f : Euc 2 → M} {u : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f u)
    (hfu : f u ∈ T.U₀) (himm : IsManifoldImmersionAt 2 4 f u) (v : Euc T.N) :
    let w := manNormalProj T f u v
    T.P_tan (f u) w = w ∧
    (∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) u h, w⟫ = 0) ∧
    (T.P_tan (f u) v = v → (∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) u h, v⟫ = 0) → w = v) ∧
    (∀ h : Euc 2, manNormalProj T f u (fderiv ℝ (T.Φ ∘ f) u h) = 0) ∧
    ⟪w, v⟫ = ‖w‖ ^ 2 := by
  let g := T.Φ ∘ f
  let e := chartAt Euc4 (f u)
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f u)
  have hsrc : f u ∈ e.source := mem_chart_source Euc4 (f u)
  have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (f u)) := contMDiffAt_iff_contDiffAt.mp
    ((T.contMDiff_Φ _).comp (e (f u))
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hsrc))))
  have hef_cd : ContDiffAt ℝ ∞ (e ∘ f) u := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp u hf)
  have hev : g =ᶠ[𝓝 u] (T.Φ ∘ e.symm) ∘ (e ∘ f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with z hz
    change T.Φ (f z) = T.Φ (e.symm (e (f z))); rw [e.left_inv hz]
  have hfd_inj : Function.Injective (fderiv ℝ g u) := by
    rw [hev.fderiv_eq]
    have hcomp := ((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp u
      (hef_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hcomp]
    exact (T.immersion_Φ (f u) hfu e he hsrc).comp
      ((isManifoldImmersionAt_iff_chart hf he hsrc).mp himm)
  let d0 : Euc T.N := fderiv ℝ g u (EuclideanSpace.single 0 1)
  let d1 : Euc T.N := fderiv ℝ g u (EuclideanSpace.single 1 1)
  have ht0_def : manTan0 g u = ‖d0‖⁻¹ • d0 := rfl
  have hw1_def : manTanW1 g u = d1 - ⟪manTan0 g u, d1⟫ • manTan0 g u := rfl
  have ht1_def : manTan1 g u = ‖manTanW1 g u‖⁻¹ • manTanW1 g u := rfl
  have hproj_def : ∀ z : Euc T.N, manNormalProj T f u z =
      T.P_tan (f u) z - ⟪manTan0 g u, z⟫ • manTan0 g u - ⟪manTan1 g u, z⟫ • manTan1 g u := fun _ => rfl
  have hd0_ne : d0 ≠ 0 := fun h0 => by
    have h1 := hfd_inj (h0.trans (map_zero _).symm)
    have h2 := congrArg (fun x : Euc 2 => x 0) h1; simp at h2
  have ht0_n : ‖manTan0 g u‖ = 1 := by
    rw [ht0_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hd0_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd0_ne)]
  have hw1_ne : manTanW1 g u ≠ 0 := fun h0 => by
    rw [hw1_def, ht0_def] at h0
    have hlin : fderiv ℝ g u (EuclideanSpace.single 1 1 -
        (⟪‖d0‖⁻¹ • d0, d1⟫ * ‖d0‖⁻¹) • EuclideanSpace.single 0 1) = 0 := by
      rw [map_sub, map_smul]; change d1 - (⟪‖d0‖⁻¹ • d0, d1⟫ * ‖d0‖⁻¹) • d0 = 0
      rw [mul_smul]; exact h0
    have h1 := hfd_inj (hlin.trans (map_zero _).symm)
    have h2 := congrArg (fun x : Euc 2 => x 1) h1; simp at h2
  have ht1_n : ‖manTan1 g u‖ = 1 := by
    rw [ht1_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw1_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw1_ne)]
  have ht01 : ⟪manTan0 g u, manTan1 g u⟫ = 0 := by
    rw [ht1_def, hw1_def, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, ht0_n]
    ring
  have ht10 : ⟪manTan1 g u, manTan0 g u⟫ = 0 := by rw [real_inner_comm]; exact ht01
  have hPt0 : T.P_tan (f u) (manTan0 g u) = manTan0 g u := by
    rw [ht0_def, map_smul]; exact congrArg (‖d0‖⁻¹ • ·) (tube_P_tan_fderiv_comp T hf hfu _)
  have hPt1 : T.P_tan (f u) (manTan1 g u) = manTan1 g u := by
    rw [ht1_def, hw1_def, map_smul, map_sub, map_smul, hPt0]
    exact congrArg (fun z => ‖manTanW1 g u‖⁻¹ • (z - ⟪manTan0 g u, d1⟫ • manTan0 g u))
      (tube_P_tan_fderiv_comp T hf hfu _)
  obtain ⟨hP_idem, hP_symm, _⟩ := tube_P_tan_idem_and_symm T hfu
  have hd0_span : d0 = ‖d0‖ • manTan0 g u := by
    rw [ht0_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd0_ne), one_smul]
  have hd1_span : d1 = ⟪manTan0 g u, d1⟫ • manTan0 g u + ‖manTanW1 g u‖ • manTan1 g u := by
    have h1 : d1 - ⟪manTan0 g u, d1⟫ • manTan0 g u = ‖manTanW1 g u‖ • manTan1 g u := by
      rw [← hw1_def, ht1_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw1_ne), one_smul]
    rw [← h1]; abel
  have hspan_df : ∀ h : Euc 2, ∃ c₀ c₁ : ℝ, fderiv ℝ g u h = c₀ • manTan0 g u + c₁ • manTan1 g u := fun h => by
    have hh : h = h 0 • EuclideanSpace.single 0 (1 : ℝ) + h 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    have hstep : fderiv ℝ g u h = h 0 • d0 + h 1 • d1 := by
      conv_lhs => rw [hh]
      rw [map_add, map_smul, map_smul]
    refine ⟨h 0 * ‖d0‖ + h 1 * ⟪manTan0 g u, d1⟫, h 1 * ‖manTanW1 g u‖, ?_⟩
    conv_lhs => rw [hstep, hd0_span, hd1_span]
    rw [smul_add, smul_smul, smul_smul, smul_smul, add_smul]
    abel
  have hPw : T.P_tan (f u) (manNormalProj T f u v) = manNormalProj T f u v := by
    rw [hproj_def, map_sub, map_sub, hP_idem, map_smul, map_smul, hPt0, hPt1]
  have hw_t0 : ⟪manTan0 g u, manNormalProj T f u v⟫ = 0 := by
    rw [hproj_def, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, ht0_n, ht01, ← hP_symm, hPt0]; ring
  have hw_t1 : ⟪manTan1 g u, manNormalProj T f u v⟫ = 0 := by
    rw [hproj_def, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, ht1_n, ht10, ← hP_symm, hPt1]; ring
  have hw_orth : ∀ h : Euc 2, ⟪fderiv ℝ g u h, manNormalProj T f u v⟫ = 0 := fun h => by
    rcases hspan_df h with ⟨c₀, c₁, hc⟩
    rw [hc, inner_add_left, inner_smul_left, inner_smul_left, hw_t0, hw_t1]; simp
  refine ⟨hPw, hw_orth, ?_, ?_, ?_⟩
  · intro hPv hvo
    have ht0_o : ⟪manTan0 g u, v⟫ = 0 := by
      rw [ht0_def, inner_smul_left, hvo]; simp
    have ht1_o : ⟪manTan1 g u, v⟫ = 0 := by
      rw [ht1_def, hw1_def, inner_smul_left, inner_sub_left, inner_smul_left, hvo, ht0_o]; simp
    rw [hproj_def, hPv, ht0_o, ht1_o]; simp
  · intro h
    rcases hspan_df h with ⟨c₀, c₁, hc⟩
    rw [hproj_def, hc, map_add, map_smul, map_smul, hPt0, hPt1,
      inner_add_right, inner_smul_right, inner_smul_right,
      inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ht0_n, ht1_n, ht01, ht10]
    simp only [one_pow, mul_one, mul_zero, add_zero, zero_add]
    abel
  · have hsub : ⟪manNormalProj T f u v, v - manNormalProj T f u v⟫ = 0 := by
      have h1 : ⟪manNormalProj T f u v, v⟫ = ⟪manNormalProj T f u v, T.P_tan (f u) v⟫ := by
        rw [← hP_symm, hPw]
      have h2 : ⟪manNormalProj T f u v, manNormalProj T f u v⟫ =
          ⟪manNormalProj T f u v, T.P_tan (f u) v⟫ := by
        conv_lhs => arg 3; rw [hproj_def v]
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          real_inner_comm (manTan0 g u) (manNormalProj T f u v),
          real_inner_comm (manTan1 g u) (manNormalProj T f u v), hw_t0, hw_t1]
        ring
      rw [inner_sub_right, h1, h2, sub_self]
    rw [← real_inner_self_eq_norm_sq]
    rw [inner_sub_right] at hsub
    linarith

/-- Smoothness of `manNormalProj T f u (v u)` on any open set `U` where `f` is a `C^∞` immersion
into `T.U₀` and `v` is `C^∞`. -/
lemma contDiffOn_manNormalProj
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {f : Euc 2 → M} {U : Set (Euc 2)} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hU₀ : ∀ u ∈ U, f u ∈ T.U₀)
    (himm : ∀ u ∈ U, IsManifoldImmersionAt 2 4 f u)
    {v : Euc 2 → Euc T.N} (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun u => manNormalProj T f u (v u)) U := by
  let g := T.Φ ∘ f
  have hg_sm : ContDiffOn ℝ ∞ g U :=
    contMDiffOn_iff_contDiffOn.mp (T.contMDiff_Φ.comp_contMDiffOn hf)
  have hP_sm : ContDiffOn ℝ ∞ (fun u => T.P_tan (f u)) U :=
    contMDiffOn_iff_contDiffOn.mp (T.contMDiffOn_P_tan.comp hf hU₀)
  have hfd_sm : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg_sm.fderiv_of_isOpen hU (by simp)
  have hd0_sm : ContDiffOn ℝ ∞ (fun u => fderiv ℝ g u (EuclideanSpace.single 0 (1 : ℝ))) U :=
    hfd_sm.clm_apply contDiffOn_const
  have hd1_sm : ContDiffOn ℝ ∞ (fun u => fderiv ℝ g u (EuclideanSpace.single 1 (1 : ℝ))) U :=
    hfd_sm.clm_apply contDiffOn_const
  have hnorm_sm : ∀ (w : Euc 2 → Euc T.N), ContDiffOn ℝ ∞ w U → (∀ u ∈ U, w u ≠ 0) →
      ContDiffOn ℝ ∞ (fun u => ‖w u‖⁻¹ • w u) U := fun w hw hne => by
    have hsq : ContDiffOn ℝ ∞ (fun u => ⟪w u, w u⟫) U := hw.inner ℝ hw
    have hinv : ContDiffOn ℝ ∞ (fun u => (Real.sqrt ⟪w u, w u⟫)⁻¹) U :=
      (hsq.sqrt fun u hu => by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne u hu))).inv
        fun u hu => ne_of_gt (Real.sqrt_pos.mpr (by
          rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hne u hu))))
    have hEq : (fun u => ‖w u‖⁻¹ • w u) = fun u => (Real.sqrt ⟪w u, w u⟫)⁻¹ • w u := by
      funext u; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hEq]; exact hinv.smul hw
  have hfd_inj : ∀ u ∈ U, Function.Injective (fderiv ℝ g u) := fun u hu => by
    let e := chartAt Euc4 (f u)
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f u)
    have hsrc : f u ∈ e.source := mem_chart_source Euc4 (f u)
    have hfu_at := hf.contMDiffAt (hU.mem_nhds hu)
    have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (f u)) := contMDiffAt_iff_contDiffAt.mp
      ((T.contMDiff_Φ _).comp (e (f u))
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc))))
    have hef_cd : ContDiffAt ℝ ∞ (e ∘ f) u := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp u hfu_at)
    have hev : g =ᶠ[𝓝 u] (T.Φ ∘ e.symm) ∘ (e ∘ f) := by
      filter_upwards [hfu_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with z hz
      change T.Φ (f z) = T.Φ (e.symm (e (f z))); rw [e.left_inv hz]
    rw [hev.fderiv_eq, ((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp u
      (hef_cd.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact (T.immersion_Φ (f u) (hU₀ u hu) e he hsrc).comp
      ((isManifoldImmersionAt_iff_chart hfu_at he hsrc).mp (himm u hu))
  have ht0_sm : ContDiffOn ℝ ∞ (manTan0 g) U :=
    hnorm_sm _ hd0_sm fun u hu h0 => by
      have h0' : fderiv ℝ g u (EuclideanSpace.single 0 (1 : ℝ)) = 0 := h0
      have h1 := hfd_inj u hu (h0'.trans (map_zero _).symm)
      have h2 := congrArg (fun x : Euc 2 => x 0) h1; simp at h2
  have hw1_sm : ContDiffOn ℝ ∞ (manTanW1 g) U :=
    hd1_sm.sub ((ht0_sm.inner ℝ hd1_sm).smul ht0_sm)
  have ht1_sm : ContDiffOn ℝ ∞ (manTan1 g) U :=
    hnorm_sm _ hw1_sm fun u hu h0 => by
      let d0 := fderiv ℝ g u (EuclideanSpace.single 0 (1 : ℝ))
      let d1 := fderiv ℝ g u (EuclideanSpace.single 1 (1 : ℝ))
      have h0' : d1 - ⟪‖d0‖⁻¹ • d0, d1⟫ • (‖d0‖⁻¹ • d0) = 0 := h0
      have hlin : fderiv ℝ g u (EuclideanSpace.single 1 1 -
          (⟪‖d0‖⁻¹ • d0, d1⟫ * ‖d0‖⁻¹) • EuclideanSpace.single 0 1) = 0 := by
        rw [map_sub, map_smul]; change d1 - (⟪‖d0‖⁻¹ • d0, d1⟫ * ‖d0‖⁻¹) • d0 = 0
        rw [mul_smul]; exact h0'
      have h1 := hfd_inj u hu (hlin.trans (map_zero _).symm)
      have h2 := congrArg (fun x : Euc 2 => x 1) h1; simp at h2
  exact ((hP_sm.clm_apply hv).sub ((ht0_sm.inner ℝ hv).smul ht0_sm)).sub
    ((ht1_sm.inner ℝ hv).smul ht1_sm)

/-! ### Part 2E.2 — Zero-Winding Upper-Triangular Splice & Radial Fiber Ramp → Genuine `CInfFramedDisc` -/

/-- Helper: `whitneyInnerExt (euc2ProdToEuc4 (u, v))` lies in `whitneyModelOuterThickOpen` for
`15/16 ≤ ‖u‖ ≤ 2` and `‖v‖ < 1 + 1/64`. -/
lemma whitneyInnerExt_mem_outerThickOpen_wide {u v : Euc 2}
    (hu_lo : 15 / 16 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 2) (hv : ‖v‖ < 1 + 1 / 64) :
    whitneyInnerExt (euc2ProdToEuc4 (u, v)) ∈ whitneyModelOuterThickOpen := by
  have heq : whitneyInnerExt (euc2ProdToEuc4 (u, v)) =
      WithLp.toLp 2 ![(1 / 8 : ℝ) * u 0, 3 / 2 + (1 / 8 : ℝ) * u 1, v 0, v 1] := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hrad : Real.sqrt (((1 / 8 : ℝ) * u 0) ^ 2 + (3 / 2 + (1 / 8 : ℝ) * u 1 - 3 / 2) ^ 2) =
      (1 / 8 : ℝ) * ‖u‖ := by
    have h1 : ((1 / 8 : ℝ) * u 0) ^ 2 + (3 / 2 + (1 / 8 : ℝ) * u 1 - 3 / 2) ^ 2 = ((1 / 8 : ℝ) * ‖u‖) ^ 2 := by
      nlinarith [hu_sq]
    rw [h1, Real.sqrt_sq (by positivity)]
  refine mem_whitneyModelOuterThickOpen_of_polar ?_ ?_ ?_ ?_
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hrad]; linarith
  · simp only [Matrix.cons_val_two, Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons]
    nlinarith [hv_sq, norm_nonneg v]
  · intro θ _ _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hrad]
    unfold whitneyCollarRad; have hro := (whitneyROut_bounds θ).1; nlinarith
  · intro θ _ _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hrad]
    unfold whitneyCollarRad; have hro := (whitneyROut_bounds θ).1; nlinarith

/-- Collar normal derivatives `(w₀ u, w₁ u)` of `T.Φ ∘ φ ∘ whitneyInnerExt` along `(u, 0)` and
their Gram-Schmidt orthonormal normal 2-frame `(μ₀ u, μ₁ u)` on `{63/64 < ‖u‖ < R_ext}`. -/
def collarDerivW0 {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) (φ : Euc4 → M) (u : Euc 2) : Euc T.N :=
  fderiv ℝ (fun z : Euc4 => T.Φ (φ (whitneyInnerExt z)))
    (euc2ProdToEuc4 (u, (0 : Euc 2))) (EuclideanSpace.single 2 (1 : ℝ))

def collarDerivW1 {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) (φ : Euc4 → M) (u : Euc 2) : Euc T.N :=
  fderiv ℝ (fun z : Euc4 => T.Φ (φ (whitneyInnerExt z)))
    (euc2ProdToEuc4 (u, (0 : Euc 2))) (EuclideanSpace.single 3 (1 : ℝ))

def collarGSNormal0 {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) (f : Euc 2 → M) (φ : Euc4 → M) (u : Euc 2) : Euc T.N :=
  let p0 := manNormalProj T f u (collarDerivW0 T φ u)
  ‖p0‖⁻¹ • p0

def collarGSNormal1 {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) (f : Euc 2 → M) (φ : Euc4 → M) (u : Euc 2) : Euc T.N :=
  let μ0 := collarGSNormal0 T f φ u
  let p1 := manNormalProj T f u (collarDerivW1 T φ u)
  let q1 := p1 - ⟪μ0, p1⟫ • μ0
  ‖q1‖⁻¹ • q1

/-- Properties of `(collarGSNormal0, collarGSNormal1)` on the collar annulus `A_col`:
`C^∞`, orthonormal normal 2-frame, and upper-triangular positive-diagonal relation to `(w₀, w₁)`! -/
lemma collarGSNormal_props
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen)
    (hφ_bij : ∀ z ∈ whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (φ z) ∘ φ) z))
    {g : Euc 2 → M} {R_ext : ℝ} (hR_gt1 : 1 < R_ext) (hR_le : R_ext ≤ 33 / 32)
    (hg_U₀ : ∀ u, 63 / 64 < ‖u‖ → ‖u‖ < R_ext → g u ∈ T.U₀)
    (hg_eq : ∀ u, 63 / 64 < ‖u‖ → ‖u‖ < R_ext → g u = φ (whitneyInnerCoreEuc4 u)) :
    let A_col : Set (Euc 2) := {u | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext}
    ContDiffOn ℝ ∞ (collarDerivW0 T φ) A_col ∧
    ContDiffOn ℝ ∞ (collarDerivW1 T φ) A_col ∧
    ContDiffOn ℝ ∞ (collarGSNormal0 T g φ) A_col ∧
    ContDiffOn ℝ ∞ (collarGSNormal1 T g φ) A_col ∧
    (∀ u ∈ A_col,
      IsManifoldImmersionAt 2 4 g u ∧
      T.P_tan (g u) (collarDerivW0 T φ u) = collarDerivW0 T φ u ∧
      T.P_tan (g u) (collarDerivW1 T φ u) = collarDerivW1 T φ u ∧
      0 < ‖manNormalProj T g u (collarDerivW0 T φ u)‖ ∧
      0 < ‖manNormalProj T g u (collarDerivW1 T φ u) -
        ⟪collarGSNormal0 T g φ u, manNormalProj T g u (collarDerivW1 T φ u)⟫ •
          collarGSNormal0 T g φ u‖ ∧
      ‖collarGSNormal0 T g φ u‖ = 1 ∧ ‖collarGSNormal1 T g φ u‖ = 1 ∧
      ⟪collarGSNormal0 T g φ u, collarGSNormal1 T g φ u⟫ = 0 ∧
      T.P_tan (g u) (collarGSNormal0 T g φ u) = collarGSNormal0 T g φ u ∧
      T.P_tan (g u) (collarGSNormal1 T g φ u) = collarGSNormal1 T g φ u ∧
      ∀ h : Euc 2,
        ⟪fderiv ℝ (T.Φ ∘ g) u h, collarGSNormal0 T g φ u⟫ = 0 ∧
        ⟪fderiv ℝ (T.Φ ∘ g) u h, collarGSNormal1 T g φ u⟫ = 0) := by
  let A_col : Set (Euc 2) := {u | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext}
  have hA_open : IsOpen A_col :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let Ω_col : Set Euc4 := whitneyInnerExt ⁻¹' whitneyModelOuterThickOpen
  have hΩ_open : IsOpen Ω_col :=
    isOpen_whitneyModelOuterThickOpen.preimage contDiff_whitneyInnerExt.continuous
  let F : Euc4 → Euc T.N := fun z => T.Φ (φ (whitneyInnerExt z))
  have hF_sm : ContDiffOn ℝ ∞ F Ω_col := contMDiffOn_iff_contDiffOn.mp
    (T.contMDiff_Φ.comp_contMDiffOn (hφ_sm.comp contDiff_whitneyInnerExt.contMDiff.contMDiffOn
      (fun _ hz => hz)))
  let emb0 : Euc 2 →L[ℝ] Euc4 :=
    ({ toFun := fun u => euc2ProdToEuc4 (u, (0 : Euc 2))
       map_add' := fun a b => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
       map_smul' := fun c a => by ext i; fin_cases i <;> simp [euc2ProdToEuc4] } :
      Euc 2 →ₗ[ℝ] Euc4).toContinuousLinearMap
  have hemb0_maps : MapsTo emb0 A_col Ω_col := fun u hu => by
    change whitneyInnerExt (euc2ProdToEuc4 (u, 0)) ∈ whitneyModelOuterThickOpen
    exact whitneyInnerExt_mem_outerThickOpen (by linarith [hu.1]) (by linarith [hu.2]) (by simp)
  have hfdF_sm : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω_col := hF_sm.fderiv_of_isOpen hΩ_open (by simp)
  have hw0_sm : ContDiffOn ℝ ∞ (collarDerivW0 T φ) A_col :=
    (hfdF_sm.comp emb0.contDiff.contDiffOn hemb0_maps).clm_apply contDiffOn_const
  have hw1_sm : ContDiffOn ℝ ∞ (collarDerivW1 T φ) A_col :=
    (hfdF_sm.comp emb0.contDiff.contDiffOn hemb0_maps).clm_apply contDiffOn_const
  have hg_sm_A : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g A_col := by
    have hsm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun u => φ (whitneyInnerCoreEuc4 u)) A_col :=
      hφ_sm.comp contDiff_whitneyInnerCoreEuc4.contMDiff.contMDiffOn fun u hu =>
        whitneyInnerCoreEuc4_mem_outerThickOpen (by linarith [hu.1]) (by linarith [hu.2])
    exact hsm.congr fun u hu => hg_eq u hu.1 hu.2
  have hF_inj : ∀ u ∈ A_col, Function.Injective (fderiv ℝ F (emb0 u)) := fun u hu => by
    let z := emb0 u
    have hzΩ : z ∈ Ω_col := hemb0_maps hu
    have hgu_eq : φ (whitneyInnerExt z) = g u := by
      rw [hg_eq u hu.1 hu.2]; exact congrArg φ (whitneyInnerExt_core u)
    let e := chartAt Euc4 (g u)
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u)
    have hsrc : g u ∈ e.source := mem_chart_source Euc4 (g u)
    have hφw_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ ∘ whitneyInnerExt) z :=
      (hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hzΩ)).comp z
        contDiff_whitneyInnerExt.contMDiff.contMDiffAt
    have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (g u)) := contMDiffAt_iff_contDiffAt.mp
      ((T.contMDiff_Φ _).comp (e (g u))
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc))))
    have hmem_src : (φ ∘ whitneyInnerExt) z ∈ e.source := by
      change φ (whitneyInnerExt z) ∈ e.source; rw [hgu_eq]; exact hsrc
    have heφw_cd : ContDiffAt ℝ ∞ (e ∘ φ ∘ whitneyInnerExt) z := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds hmem_src)).comp z hφw_at)
    have hev : F =ᶠ[𝓝 z] (T.Φ ∘ e.symm) ∘ (e ∘ φ ∘ whitneyInnerExt) := by
      filter_upwards [hφw_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hmem_src)] with w hw
      have hw' : φ (whitneyInnerExt w) ∈ e.source := hw
      change T.Φ (φ (whitneyInnerExt w)) = T.Φ (e.symm (e (φ (whitneyInnerExt w))))
      rw [e.left_inv hw']
    have hcomp1 : fderiv ℝ F z =
        (fderiv ℝ (T.Φ ∘ e.symm) (e (g u))).comp (fderiv ℝ (e ∘ φ ∘ whitneyInnerExt) z) := by
      rw [hev.fderiv_eq]
      have h0 : (e ∘ φ ∘ whitneyInnerExt) z = e (g u) := congrArg e hgu_eq
      have hΦe_fd : HasFDerivAt (T.Φ ∘ e.symm) (fderiv ℝ (T.Φ ∘ e.symm) (e (g u))) ((e ∘ φ ∘ whitneyInnerExt) z) := by
        rw [h0]; exact (hΦe_cd.differentiableAt (by simp)).hasFDerivAt
      exact (hΦe_fd.comp z (heφw_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hφ_cd : ContDiffAt ℝ ∞ (e ∘ φ) (whitneyInnerExt z) := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds hmem_src)).comp (whitneyInnerExt z)
        (hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hzΩ)))
    have hcomp2 : fderiv ℝ (e ∘ φ ∘ whitneyInnerExt) z =
        (fderiv ℝ (e ∘ φ) (whitneyInnerExt z)).comp (fderiv ℝ whitneyInnerExt z) :=
      ((hφ_cd.differentiableAt (by simp)).hasFDerivAt.comp z
        (contDiff_whitneyInnerExt.differentiable (by simp) z).hasFDerivAt).fderiv
    have hφ_inj : Function.Injective (fderiv ℝ (e ∘ φ) (whitneyInnerExt z)) := by
      have hbij := hφ_bij (whitneyInnerExt z) hzΩ
      rw [hgu_eq] at hbij; exact hbij.1
    rw [hcomp1, hcomp2]
    exact (T.immersion_Φ (g u) (hg_U₀ u hu.1 hu.2) e he hsrc).comp
      (hφ_inj.comp (bijective_fderiv_whitneyInnerExt z).1)
  have hfd_g_eq : ∀ u ∈ A_col, ∀ h : Euc 2,
      fderiv ℝ (T.Φ ∘ g) u h = fderiv ℝ F (emb0 u) (emb0 h) := fun u hu h => by
    have hev : (T.Φ ∘ g) =ᶠ[𝓝 u] F ∘ emb0 := by
      filter_upwards [hA_open.mem_nhds hu] with x hx
      change T.Φ (g x) = T.Φ (φ (whitneyInnerExt (euc2ProdToEuc4 (x, 0))))
      rw [hg_eq x hx.1 hx.2, whitneyInnerExt_core x]
    rw [hev.fderiv_eq]
    have hF_d : DifferentiableAt ℝ F (emb0 u) :=
      (hF_sm.contDiffAt (hΩ_open.mem_nhds (hemb0_maps hu))).differentiableAt (by simp)
    have hcomp := (hF_d.hasFDerivAt.comp u emb0.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply]
  have himm_A : ∀ u ∈ A_col, IsManifoldImmersionAt 2 4 g u := fun u hu => by
    let e := chartAt Euc4 (g u)
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u)
    have hsrc : g u ∈ e.source := mem_chart_source Euc4 (g u)
    have hgu_at := hg_sm_A.contMDiffAt (hA_open.mem_nhds hu)
    rw [isManifoldImmersionAt_iff_chart hgu_at he hsrc]
    intro h₁ h₂ hEq
    have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (g u)) := contMDiffAt_iff_contDiffAt.mp
      ((T.contMDiff_Φ _).comp (e (g u))
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc))))
    have heg_cd : ContDiffAt ℝ ∞ (e ∘ g) u := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp u hgu_at)
    have hev : (T.Φ ∘ g) =ᶠ[𝓝 u] (T.Φ ∘ e.symm) ∘ (e ∘ g) := by
      filter_upwards [hgu_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with z hz
      change T.Φ (g z) = T.Φ (e.symm (e (g z))); rw [e.left_inv hz]
    have hfd_eq : fderiv ℝ (T.Φ ∘ g) u =
        (fderiv ℝ (T.Φ ∘ e.symm) (e (g u))).comp (fderiv ℝ (e ∘ g) u) := by
      rw [hev.fderiv_eq]
      exact ((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp u
        (heg_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hF_eq : fderiv ℝ F (emb0 u) (emb0 h₁) = fderiv ℝ F (emb0 u) (emb0 h₂) := by
      rw [← hfd_g_eq u hu h₁, ← hfd_g_eq u hu h₂, hfd_eq,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hEq]
    have hemb_eq := hF_inj u hu hF_eq
    ext i; fin_cases i
    · exact congrArg (fun z : Euc4 => z 0) hemb_eq
    · exact congrArg (fun z : Euc4 => z 1) hemb_eq
  have hPw : ∀ u ∈ A_col,
      T.P_tan (g u) (collarDerivW0 T φ u) = collarDerivW0 T φ u ∧
      T.P_tan (g u) (collarDerivW1 T φ u) = collarDerivW1 T φ u := fun u hu => by
    have hφw_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ ∘ whitneyInnerExt) (emb0 u) :=
      (hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds (hemb0_maps hu))).comp (emb0 u)
        contDiff_whitneyInnerExt.contMDiff.contMDiffAt
    have hgu_eq : (φ ∘ whitneyInnerExt) (emb0 u) = g u := by
      change φ (whitneyInnerExt (euc2ProdToEuc4 (u, 0))) = g u
      rw [whitneyInnerExt_core u, hg_eq u hu.1 hu.2]
    have h0 := tube_P_tan_fderiv_comp T hφw_at (hgu_eq.symm ▸ hg_U₀ u hu.1 hu.2) (EuclideanSpace.single 2 1)
    have h1 := tube_P_tan_fderiv_comp T hφw_at (hgu_eq.symm ▸ hg_U₀ u hu.1 hu.2) (EuclideanSpace.single 3 1)
    rw [hgu_eq] at h0 h1
    exact ⟨h0, h1⟩
  -- Linear independence of `(p0, p1)` in the normal fiber!
  have hp_li : ∀ u ∈ A_col, ∀ c₀ c₁ : ℝ,
      c₀ • manNormalProj T g u (collarDerivW0 T φ u) +
      c₁ • manNormalProj T g u (collarDerivW1 T φ u) = 0 → c₀ = 0 ∧ c₁ = 0 := by
    intro u hu c₀ c₁ hlin
    have hgu_at := hg_sm_A.contMDiffAt (hA_open.mem_nhds hu)
    let w := c₀ • collarDerivW0 T φ u + c₁ • collarDerivW1 T φ u
    have hP_lin : manNormalProj T g u w = 0 := by
      have hadd : manNormalProj T g u w =
          c₀ • manNormalProj T g u (collarDerivW0 T φ u) +
          c₁ • manNormalProj T g u (collarDerivW1 T φ u) := by
        dsimp [manNormalProj, w]; simp only [map_add, map_smul, inner_add_right, inner_smul_right]; module
      rw [hadd, hlin]
    -- `manNormalProj T g u w = 0` with `T.P_tan (g u) w = w` implies `w ∈ range (fderiv (T.Φ ∘ g) u)`!
    have hPw_eq : T.P_tan (g u) w = w := by
      dsimp [w]; rw [map_add, map_smul, map_smul, (hPw u hu).1, (hPw u hu).2]
    have hw_in_tan : ∃ h : Euc 2, w = fderiv ℝ (T.Φ ∘ g) u h := by
      have hP_unfold : w - ⟪manTan0 (T.Φ ∘ g) u, w⟫ • manTan0 (T.Φ ∘ g) u -
          ⟪manTan1 (T.Φ ∘ g) u, w⟫ • manTan1 (T.Φ ∘ g) u = 0 := by
        simpa only [manNormalProj, hPw_eq] using hP_lin
      have hw_eq : w = ⟪manTan0 (T.Φ ∘ g) u, w⟫ • manTan0 (T.Φ ∘ g) u +
          ⟪manTan1 (T.Φ ∘ g) u, w⟫ • manTan1 (T.Φ ∘ g) u := by
        rw [sub_eq_zero, sub_eq_iff_eq_add] at hP_unfold
        exact hP_unfold.trans (add_comm _ _)
      let d0 := fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1)
      let d1 := fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1)
      have ht0_eq : manTan0 (T.Φ ∘ g) u = fderiv ℝ (T.Φ ∘ g) u (‖d0‖⁻¹ • EuclideanSpace.single 0 1) := by
        rw [map_smul]; rfl
      have ht1_eq : manTan1 (T.Φ ∘ g) u =
          fderiv ℝ (T.Φ ∘ g) u (‖manTanW1 (T.Φ ∘ g) u‖⁻¹ •
            (EuclideanSpace.single 1 1 - (⟪manTan0 (T.Φ ∘ g) u, d1⟫ * ‖d0‖⁻¹) • EuclideanSpace.single 0 1)) := by
        rw [map_smul, map_sub, map_smul, mul_smul]; rfl
      refine ⟨⟪manTan0 (T.Φ ∘ g) u, w⟫ • (‖d0‖⁻¹ • EuclideanSpace.single 0 1) +
        ⟪manTan1 (T.Φ ∘ g) u, w⟫ • (‖manTanW1 (T.Φ ∘ g) u‖⁻¹ •
          (EuclideanSpace.single 1 1 - (⟪manTan0 (T.Φ ∘ g) u, d1⟫ * ‖d0‖⁻¹) • EuclideanSpace.single 0 1)), ?_⟩
      rw [map_add, map_smul, ← ht0_eq, map_smul, ← ht1_eq, ← hw_eq]
    rcases hw_in_tan with ⟨h, hh⟩
    have hF_eq : fderiv ℝ F (emb0 u) (c₀ • EuclideanSpace.single 2 1 + c₁ • EuclideanSpace.single 3 1) =
        fderiv ℝ F (emb0 u) (emb0 h) := by
      rw [map_add, map_smul, map_smul, ← hfd_g_eq u hu h]; exact hh
    have heq4 := hF_inj u hu hF_eq
    have hc0 : c₀ = 0 := by
      have := congrArg (fun z : Euc4 => z 2) heq4
      simp [emb0, euc2ProdToEuc4] at this; exact this
    have hc1 : c₁ = 0 := by
      have := congrArg (fun z : Euc4 => z 3) heq4
      simp [emb0, euc2ProdToEuc4] at this; exact this
    exact ⟨hc0, hc1⟩
  have hp0_ne : ∀ u ∈ A_col, manNormalProj T g u (collarDerivW0 T φ u) ≠ 0 := fun u hu h0 =>
    one_ne_zero (hp_li u hu 1 0 (by rw [h0]; simp)).1
  have hq1_ne : ∀ u ∈ A_col,
      manNormalProj T g u (collarDerivW1 T φ u) -
        ⟪collarGSNormal0 T g φ u, manNormalProj T g u (collarDerivW1 T φ u)⟫ •
          collarGSNormal0 T g φ u ≠ 0 := fun u hu h0 => by
    dsimp [collarGSNormal0] at h0
    set p0 := manNormalProj T g u (collarDerivW0 T φ u)
    set p1 := manNormalProj T g u (collarDerivW1 T φ u)
    have hlin : (-(⟪‖p0‖⁻¹ • p0, p1⟫ * ‖p0‖⁻¹)) • p0 + (1 : ℝ) • p1 = 0 := by
      rw [one_smul, neg_smul, mul_smul]; rw [sub_eq_zero] at h0; rw [← h0]; abel
    exact one_ne_zero (hp_li u hu _ 1 hlin).2
  have hp0_sm : ContDiffOn ℝ ∞ (fun u => manNormalProj T g u (collarDerivW0 T φ u)) A_col :=
    contDiffOn_manNormalProj T hA_open hg_sm_A (fun u hu => hg_U₀ u hu.1 hu.2) himm_A hw0_sm
  have hp1_sm : ContDiffOn ℝ ∞ (fun u => manNormalProj T g u (collarDerivW1 T φ u)) A_col :=
    contDiffOn_manNormalProj T hA_open hg_sm_A (fun u hu => hg_U₀ u hu.1 hu.2) himm_A hw1_sm
  have hnorm_sm : ∀ (w : Euc 2 → Euc T.N), ContDiffOn ℝ ∞ w A_col → (∀ u ∈ A_col, w u ≠ 0) →
      ContDiffOn ℝ ∞ (fun u => ‖w u‖⁻¹ • w u) A_col := fun w hw hne => by
    have hsq : ContDiffOn ℝ ∞ (fun u => ⟪w u, w u⟫) A_col := hw.inner ℝ hw
    have hinv : ContDiffOn ℝ ∞ (fun u => (Real.sqrt ⟪w u, w u⟫)⁻¹) A_col :=
      (hsq.sqrt fun u hu => by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne u hu))).inv
        fun u hu => ne_of_gt (Real.sqrt_pos.mpr (by
          rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hne u hu))))
    have hEq : (fun u => ‖w u‖⁻¹ • w u) = fun u => (Real.sqrt ⟪w u, w u⟫)⁻¹ • w u := by
      funext u; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hEq]; exact hinv.smul hw
  have hμ0_sm : ContDiffOn ℝ ∞ (collarGSNormal0 T g φ) A_col := hnorm_sm _ hp0_sm hp0_ne
  have hq1_sm : ContDiffOn ℝ ∞ (fun u =>
      manNormalProj T g u (collarDerivW1 T φ u) -
        ⟪collarGSNormal0 T g φ u, manNormalProj T g u (collarDerivW1 T φ u)⟫ •
          collarGSNormal0 T g φ u) A_col :=
    hp1_sm.sub ((hμ0_sm.inner ℝ hp1_sm).smul hμ0_sm)
  have hμ1_sm : ContDiffOn ℝ ∞ (collarGSNormal1 T g φ) A_col := hnorm_sm _ hq1_sm hq1_ne
  refine ⟨hw0_sm, hw1_sm, hμ0_sm, hμ1_sm, fun u hu => ?_⟩
  have hgu_at := hg_sm_A.contMDiffAt (hA_open.mem_nhds hu)
  have hspec0 := manNormalProj_specs T hgu_at (hg_U₀ u hu.1 hu.2) (himm_A u hu) (collarDerivW0 T φ u)
  have hspec1 := manNormalProj_specs T hgu_at (hg_U₀ u hu.1 hu.2) (himm_A u hu) (collarDerivW1 T φ u)
  have hμ0_n : ‖collarGSNormal0 T g φ u‖ = 1 := by
    dsimp [collarGSNormal0]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (hp0_ne u hu)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp0_ne u hu))]
  have hμ1_n : ‖collarGSNormal1 T g φ u‖ = 1 := by
    dsimp [collarGSNormal1]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (hq1_ne u hu)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hq1_ne u hu))]
  have hμ01 : ⟪collarGSNormal0 T g φ u, collarGSNormal1 T g φ u⟫ = 0 := by
    dsimp [collarGSNormal1]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hμ0_n]
    ring
  have hPμ0 : T.P_tan (g u) (collarGSNormal0 T g φ u) = collarGSNormal0 T g φ u := by
    dsimp [collarGSNormal0]; rw [map_smul, hspec0.1]
  have hPμ1 : T.P_tan (g u) (collarGSNormal1 T g φ u) = collarGSNormal1 T g φ u := by
    dsimp [collarGSNormal1]; rw [map_smul, map_sub, map_smul, hspec1.1, hPμ0]
  refine ⟨himm_A u hu, (hPw u hu).1, (hPw u hu).2,
    norm_pos_iff.mpr (hp0_ne u hu), norm_pos_iff.mpr (hq1_ne u hu),
    hμ0_n, hμ1_n, hμ01, hPμ0, hPμ1, fun h => ⟨?_, ?_⟩⟩
  · dsimp [collarGSNormal0]; rw [inner_smul_right, hspec0.2.1 h, mul_zero]
  · dsimp [collarGSNormal1]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hspec1.2.1 h]
    have h0 : ⟪fderiv ℝ (T.Φ ∘ g) u h, collarGSNormal0 T g φ u⟫ = 0 := by
      dsimp [collarGSNormal0]; rw [inner_smul_right, hspec0.2.1 h, mul_zero]
    rw [h0]; ring

private def euc4ProdCLE_d5d : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun a b =>
       Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun c a =>
       Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

/-- Helper: `L : Euc4 →L[ℝ] Euc4` is bijective iff `LinearMap.det L.toLinearMap ≠ 0`,
and `{L | Function.Bijective L}` is open in `Euc4 →L[ℝ] Euc4`. -/
private lemma isOpen_bijective_clm4_d5d :
    IsOpen {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L} := by
  have hcont : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
    have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
        fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap) := by
      funext L; exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
    rw [hEq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hentry : (fun L : Euc4 →L[ℝ] Euc4 =>
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap i j) =
        fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i := by
      funext L; simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    rw [hentry]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuous
  have hset : {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L} =
      (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) ⁻¹' {t : ℝ | t ≠ 0} := by
    ext L; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
    exact (Module.End.isUnit_iff L.toLinearMap).symm
  rw [hset]
  exact isOpen_ne.preimage hcont

/-- Helper: Bijectivity of `fderiv ℝ (e ∘ E) z` transfers to `chartAt Euc4 (E z)` for any
maximal-atlas chart `e` containing `E z`. -/
private lemma bijective_fderiv_chartAt_of_chart_d5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {E : Euc4 → M} {z : Euc4} (hE : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E z)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hEz : E z ∈ e.source) (hbij : Function.Bijective (fderiv ℝ (e ∘ E) z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
  let c := chartAt Euc4 (E z)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E z)
  have hcz : E z ∈ c.source := mem_chart_source Euc4 (E z)
  have hce_at : ContDiffAt ℝ ∞ (c ∘ e.symm) (e (E z)) := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
      (by rw [e.left_inv hEz]; exact c.open_source.mem_nhds hcz)).comp (e (E z))
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hEz))))
  have hec_at : ContDiffAt ℝ ∞ (e ∘ c.symm) (c (E z)) := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (by rw [c.left_inv hcz]; exact e.open_source.mem_nhds hEz)).comp (c (E z))
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds (c.map_source hcz))))
  have heE_at : ContDiffAt ℝ ∞ (e ∘ E) z := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hEz)).comp z hE)
  have htr_inv : (fderiv ℝ (e ∘ c.symm) (c (E z))).comp (fderiv ℝ (c ∘ e.symm) (e (E z))) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hev : ((e ∘ c.symm) ∘ (c ∘ e.symm)) =ᶠ[𝓝 (e (E z))] id := by
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' (e.source ∩ c.source)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (e.open_source.inter c.open_source)
      filter_upwards [hO.mem_nhds ⟨e.map_source hEz, by show e.symm (e (E z)) ∈ e.source ∩ c.source; rw [e.left_inv hEz]; exact ⟨hEz, hcz⟩⟩] with w hw
      change e (c.symm (c (e.symm w))) = w
      rw [c.left_inv hw.2.2, e.right_inv hw.1]
    have h0 : (c ∘ e.symm) (e (E z)) = c (E z) := by change c (e.symm (e (E z))) = c (E z); rw [e.left_inv hEz]
    have hfd := (h0.symm ▸ (hec_at.differentiableAt (by simp)).hasFDerivAt).comp (e (E z))
      (hce_at.differentiableAt (by simp)).hasFDerivAt
    have hfd' := (hfd.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (e (E z)))
    rwa [h0] at hfd'
  have hce_bij : Function.Bijective (fderiv ℝ (c ∘ e.symm) (e (E z))) := by
    have hinj : Function.Injective (fderiv ℝ (c ∘ e.symm) (e (E z))) := fun a b h => by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) htr_inv
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) htr_inv
      have h1 : (fderiv ℝ (e ∘ c.symm) (c (E z))) ((fderiv ℝ (c ∘ e.symm) (e (E z))) a) = a :=
        congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) htr_inv
      have h2 : (fderiv ℝ (e ∘ c.symm) (c (E z))) ((fderiv ℝ (c ∘ e.symm) (e (E z))) b) = b :=
        congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) htr_inv
      rw [← h1, ← h2, h]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hev : (c ∘ E) =ᶠ[𝓝 z] (c ∘ e.symm) ∘ (e ∘ E) := by
    filter_upwards [hE.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hEz)] with w hw
    change c (E w) = c (e.symm (e (E w))); rw [e.left_inv hw]
  rw [hev.fderiv_eq,
    ((hce_at.differentiableAt (by simp)).hasFDerivAt.comp z
      (heE_at.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact hce_bij.comp hbij

set_option maxHeartbeats 800000 in
/-- **Zero-Winding Framed Inner Whitney Disc Builder (`cinfFramedDisc_of_zero_winding_4d`)**:
Given a `C^∞` immersion `g` agreeing with `φ ∘ whitneyInnerCoreEuc4` on `{63/64 ≤ ‖u‖ ≤ R_ext}`
(`1 < R_ext ≤ 33/32`), a `CompactSubmanifoldTube T` containing `g '' closedBall 0 R_ext`, and a
global orthonormal normal 2-frame `(ν₀, ν₁)` on `ball 0 R_ext` oriented to match
`(collarGSNormal0, collarGSNormal1)` with **zero relative winding** on `‖u‖ = 127/128`, constructs
a **GENUINE `CInfFramedDisc b`** via:
1. Smooth zero-winding angular rotation `ν → μ` on `[1010/1024, 1012/1024]`,
2. Upper-triangular positive-diagonal vector splice `μ → w` on `[1012/1024, 1014/1024]`,
3. Exact 1-jet convex map splice `T.π ∘ exp → φ ∘ whitneyInnerExt` on `[1014/1024, 1016/1024]`,
4. Smooth radial fiber ramp `ε₀ → 1` on `[1018/1024, 1020/1024]`! -/
theorem cinfFramedDisc_of_zero_winding_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_det : ControlRadius}
    {K_W K_tot : Set M} (hKtot_closed : IsClosed K_tot) (hKW_sub : K_W ⊆ K_tot)
    {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen)
    (hφ_bij : ∀ z ∈ whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (φ z) ∘ φ) z))
    (hφ_small : HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (φ '' whitneyModelOuterThickOpen))
    (b : FramedDiskBoundary M K_W)
    (hb_eq : ∀ q : attachingRegion, b.map q = φ (whitneyInnerParam q.1))
    (hφ_int_disj_KW : ∀ u v : Euc 2, 1016 / 1024 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
      φ (whitneyInnerExt (euc2ProdToEuc4 (u, v))) ∉ K_W)
    {g : Euc 2 → M} {U₁ : Set (Euc 2)} {R_ext : ℝ}
    (hU₁_open : IsOpen U₁) (hR_gt1 : 1 < R_ext) (hR_le : R_ext ≤ 33 / 32)
    (hcbR_U₁ : Metric.closedBall (0 : Euc 2) R_ext ⊆ U₁)
    (hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U₁)
    (hg_imm : ∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g u)
    (hg_eq : ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g u = φ (whitneyInnerCoreEuc4 u))
    (hg_avoid : ∀ u : Euc 2, ‖u‖ ≤ 1018 / 1024 → g u ∉ K_tot)
    (hg_small : HasControlDiameter r (chainControlRadius δ_det 2 (by omega)) (g '' ClosedD2))
    {K_tube : Set M} (T : CompactSubmanifoldTube 4 M K_tube)
    (hg_in_U₁ : ∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g u ∈ T.U₁)
    {ν₀ ν₁ : Euc 2 → Euc T.N}
    (hν₀_sm : ContDiffOn ℝ ∞ ν₀ (Metric.ball (0 : Euc 2) R_ext))
    (hν₁_sm : ContDiffOn ℝ ∞ ν₁ (Metric.ball (0 : Euc 2) R_ext))
    (hν_props : ∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
      ‖ν₀ u‖ = 1 ∧ ‖ν₁ u‖ = 1 ∧ ⟪ν₀ u, ν₁ u⟫ = 0 ∧
      T.P_tan (g u) (ν₀ u) = ν₀ u ∧ T.P_tan (g u) (ν₁ u) = ν₁ u ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₀ u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₁ u⟫ = 0)
    (hdet_pos : ∀ u : Euc 2, 63 / 64 < ‖u‖ → ‖u‖ < R_ext →
      ⟪ν₀ u, collarGSNormal0 T g φ u⟫ * ⟪ν₁ u, collarGSNormal1 T g φ u⟫ -
      ⟪ν₁ u, collarGSNormal0 T g φ u⟫ * ⟪ν₀ u, collarGSNormal1 T g φ u⟫ = 1)
    (hwind0 : windingInt (fun t =>
      WithLp.toLp 2 ![⟪ν₀ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                      ⟪ν₁ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫]) = 0) :
    ∃ D : CInfFramedDisc b,
      (∀ u : ClosedD2, D.core u = g u.1) ∧
      (∃ R_c > (1 : ℝ), ∀ u : Euc 2, ‖u‖ ≤ R_c → discCoreMap4D D u = g u) ∧
      HasControlDiameter r δ_det (Set.range D.framing) ∧
      (∀ q : StandardHandle,
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 q)) ∘ D.extMap) (handleToEuc4 q))) ∧
      (∀ q : StandardHandle, ‖(q.1 : Euc 2)‖ ≤ 1017 / 1024 → D.framing q ∉ K_tot) ∧
      (∀ q : StandardHandle, 1017 / 1024 ≤ ‖(q.1 : Euc 2)‖ →
        ∃ ρ_q : ℝ, 0 < ρ_q ∧ ρ_q ≤ 1 ∧
          D.framing q = φ (whitneyInnerExt (euc2ProdToEuc4 (q.1.1, ρ_q • q.2.1)))) ∧
      (∀ q : StandardHandle, 1020 / 1024 ≤ ‖(q.1 : Euc 2)‖ →
        D.framing q = φ (whitneyInnerParam q)) := by
  classical
  let A_col : Set (Euc 2) := {u | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext}
  have hA_open : IsOpen A_col :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hcol := collarGSNormal_props T hφ_sm hφ_bij hR_gt1 hR_le
    (fun u h1 h2 => T.U₁_subset_U₀ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr h2.le)))
    (fun u h1 h2 => hg_eq u h1.le h2.le)
  rcases hcol with ⟨hw0_sm, hw1_sm, hμ0_sm, hμ1_sm, hcol_pt⟩
  let μ₀ := collarGSNormal0 T g φ
  let μ₁ := collarGSNormal1 T g φ
  let w₀ := collarDerivW0 T φ
  let w₁ := collarDerivW1 T φ
  -- Step 1: Smooth zero-winding angle lift `θ` on `A_col`, extended to `ball 0 R_ext` by `radialStep2D (1010/1024) (1012/1024)`.
  let Q : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![⟪ν₀ u, μ₀ u⟫, ⟪ν₁ u, μ₀ u⟫]
  have hQ_sm : ContDiffOn ℝ ∞ Q A_col := by
    have hA_ball : A_col ⊆ Metric.ball (0 : Euc 2) R_ext := fun u hu => mem_ball_zero_iff.mpr hu.2
    have h0 : ContDiffOn ℝ ∞ (fun u => ⟪ν₀ u, μ₀ u⟫) A_col := (hν₀_sm.mono hA_ball).inner ℝ hμ0_sm
    have h1 : ContDiffOn ℝ ∞ (fun u => ⟪ν₁ u, μ₀ u⟫) A_col := (hν₁_sm.mono hA_ball).inner ℝ hμ0_sm
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => by fin_cases i; exact h0; exact h1)
  have hQ_unit : ∀ u ∈ A_col, Q u 0 ^ 2 + Q u 1 ^ 2 = 1 := fun u hu => by
    have hgu_at := hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (mem_closedBall_zero_iff.mpr hu.2.le)))
    have hfu : g u ∈ T.U₀ := T.U₁_subset_U₀ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr hu.2.le))
    have hc := hcol_pt u hu
    have htr := normalFrame_transition_algebra T hgu_at hfu hc.1
      (hν_props u (mem_ball_zero_iff.mpr hu.2))
      ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
       hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2⟩
    exact htr.1
  obtain ⟨θ, hθ_sm, hθ_eq⟩ := exists_smooth_angle_of_winding_zero
    (r_lo := 63 / 64) (r_hi := R_ext) (r_mid := 127 / 128)
    (by norm_num) (by norm_num) (by linarith) hQ_sm (fun u h1 h2 => hQ_unit u ⟨h1, h2⟩) hwind0
  let χ₁ : Euc 2 → ℝ := radialStep2D (1010 / 1024) (1012 / 1024)
  let θ_glob : Euc 2 → ℝ := fun u => if 63 / 64 < ‖u‖ then χ₁ u * θ u else 0
  have hθg_sm : ContDiffOn ℝ ∞ θ_glob (Metric.ball (0 : Euc 2) R_ext) := by
    intro u hu
    by_cases hgt : 1009 / 1024 < ‖u‖
    · have hO : IsOpen {x : Euc 2 | 1009 / 1024 < ‖x‖ ∧ ‖x‖ < R_ext} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have huO : u ∈ {x : Euc 2 | 1009 / 1024 < ‖x‖ ∧ ‖x‖ < R_ext} := ⟨hgt, mem_ball_zero_iff.mp hu⟩
      have hO_A : {x : Euc 2 | 1009 / 1024 < ‖x‖ ∧ ‖x‖ < R_ext} ⊆ A_col := fun x hx =>
        ⟨by linarith [hx.1], hx.2⟩
      have hev : θ_glob =ᶠ[𝓝 u] fun x => χ₁ x * θ x := by
        filter_upwards [hO.mem_nhds huO] with x hx
        have hgt' : 63 / 64 < ‖x‖ := by linarith [hx.1]
        simp only [θ_glob, hgt', ↓reduceIte]
      exact (((contDiff_radialStep2D _ _).contDiffOn.mul (hθ_sm.mono hO_A)).contDiffAt
        (hO.mem_nhds huO)).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · push Not at hgt
      have hO : IsOpen {x : Euc 2 | ‖x‖ < 1010 / 1024} := isOpen_lt continuous_norm continuous_const
      have huO : ‖u‖ < 1010 / 1024 := by linarith
      have hev : θ_glob =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [hO.mem_nhds huO] with x hx
        dsimp only [θ_glob, χ₁]
        split_ifs
        · rw [radialStep2D_eq_zero (by norm_num) (by norm_num) (le_of_lt hx), zero_mul]
        · rfl
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  let rot := rotateManifoldNormalFrame θ_glob ν₀ ν₁
  obtain ⟨hν₀'_sm, hν₁'_sm, hν'_props⟩ :=
    rotateManifoldNormalFrame_spec T hθg_sm hν₀_sm hν₁_sm hν_props
  have hν'_eq_μ : ∀ u ∈ A_col, 1012 / 1024 ≤ ‖u‖ → rot.1 u = μ₀ u ∧ rot.2 u = μ₁ u := fun u hu hge => by
    have hθg : θ_glob u = θ u := by
      dsimp only [θ_glob, χ₁]; simp only [hu.1, ↓reduceIte]
      rw [radialStep2D_eq_one (by norm_num) (by norm_num) hge, one_mul]
    have hgu_at := hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (mem_closedBall_zero_iff.mpr hu.2.le)))
    have hfu : g u ∈ T.U₀ := T.U₁_subset_U₀ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr hu.2.le))
    have hc := hcol_pt u hu
    have htr := (normalFrame_transition_algebra T hgu_at hfu hc.1
      (hν_props u (mem_ball_zero_iff.mpr hu.2))
      ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
       hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2⟩).2.2.2.2 (hdet_pos u hu.1 hu.2)
    have hcos : Real.cos (θ_glob u) = ⟪ν₀ u, μ₀ u⟫ := by
      rw [hθg]; exact congrArg (fun z : Euc 2 => z 0) (hθ_eq u hu.1 hu.2)
    have hsin : Real.sin (θ_glob u) = ⟪ν₁ u, μ₀ u⟫ := by
      rw [hθg]; exact congrArg (fun z : Euc 2 => z 1) (hθ_eq u hu.1 hu.2)
    exact ⟨by dsimp [rot, rotateManifoldNormalFrame]; rw [hcos, hsin, ← htr.2.2.1],
           by dsimp [rot, rotateManifoldNormalFrame]; rw [hcos, hsin, ← htr.2.2.2]⟩
  -- Step 2: Upper-triangular positive-diagonal vector splice `(V₀, V₁)` on `[1012/1024, 1014/1024]`!
  let χ₂ : Euc 2 → ℝ := radialStep2D (1012 / 1024) (1014 / 1024)
  let V₀ : Euc 2 → Euc T.N := fun u =>
    if 63 / 64 < ‖u‖ then (1 - χ₂ u) • rot.1 u + χ₂ u • w₀ u else rot.1 u
  let V₁ : Euc 2 → Euc T.N := fun u =>
    if 63 / 64 < ‖u‖ then (1 - χ₂ u) • rot.2 u + χ₂ u • w₁ u else rot.2 u
  have hV_sm : ContDiffOn ℝ ∞ V₀ (Metric.ball (0 : Euc 2) R_ext) ∧
      ContDiffOn ℝ ∞ V₁ (Metric.ball (0 : Euc 2) R_ext) := by
    have hmk : ∀ (a b : Euc 2 → Euc T.N), ContDiffOn ℝ ∞ a (Metric.ball (0 : Euc 2) R_ext) →
        ContDiffOn ℝ ∞ b A_col →
        ContDiffOn ℝ ∞ (fun u => if 63 / 64 < ‖u‖ then (1 - χ₂ u) • a u + χ₂ u • b u else a u)
          (Metric.ball (0 : Euc 2) R_ext) := fun a b ha hb u hu => by
      by_cases hgt : 1011 / 1024 < ‖u‖
      · have hO : IsOpen {x : Euc 2 | 1011 / 1024 < ‖x‖ ∧ ‖x‖ < R_ext} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        have huO : u ∈ {x : Euc 2 | 1011 / 1024 < ‖x‖ ∧ ‖x‖ < R_ext} := ⟨hgt, mem_ball_zero_iff.mp hu⟩
        have hO_A : {x : Euc 2 | 1011 / 1024 < ‖x‖ ∧ ‖x‖ < R_ext} ⊆ A_col := fun x hx =>
          ⟨by linarith [hx.1], hx.2⟩
        have hO_B : {x : Euc 2 | 1011 / 1024 < ‖x‖ ∧ ‖x‖ < R_ext} ⊆ Metric.ball (0 : Euc 2) R_ext :=
          fun x hx => mem_ball_zero_iff.mpr hx.2
        have hev : (fun x => if 63 / 64 < ‖x‖ then (1 - χ₂ x) • a x + χ₂ x • b x else a x) =ᶠ[𝓝 u]
            fun x => (1 - χ₂ x) • a x + χ₂ x • b x := by
          filter_upwards [hO.mem_nhds huO] with x hx
          have hgt' : 63 / 64 < ‖x‖ := by linarith [hx.1]
          simp only [hgt', ↓reduceIte]
        exact ((((contDiffOn_const.sub (contDiff_radialStep2D _ _).contDiffOn).smul (ha.mono hO_B)).add
          ((contDiff_radialStep2D _ _).contDiffOn.smul (hb.mono hO_A))).contDiffAt
          (hO.mem_nhds huO)).congr_of_eventuallyEq hev |>.contDiffWithinAt
      · push Not at hgt
        have hO : IsOpen {x : Euc 2 | ‖x‖ < 1012 / 1024} := isOpen_lt continuous_norm continuous_const
        have huO : ‖u‖ < 1012 / 1024 := by linarith
        have hev : (fun x => if 63 / 64 < ‖x‖ then (1 - χ₂ x) • a x + χ₂ x • b x else a x) =ᶠ[𝓝 u] a := by
          filter_upwards [hO.mem_nhds huO] with x hx
          dsimp only [χ₂]
          split_ifs
          · rw [radialStep2D_eq_zero (by norm_num) (by norm_num) (le_of_lt hx)]; simp
          · rfl
        exact ((ha.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).congr_of_eventuallyEq hev).contDiffWithinAt
    exact ⟨hmk rot.1 w₀ hν₀'_sm hw0_sm, hmk rot.2 w₁ hν₁'_sm hw1_sm⟩
  have hV_tan : ∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
      T.P_tan (g u) (V₀ u) = V₀ u ∧ T.P_tan (g u) (V₁ u) = V₁ u := fun u hu => by
    dsimp only [V₀, V₁]; split_ifs with hgt
    · have huA : u ∈ A_col := ⟨hgt, mem_ball_zero_iff.mp hu⟩
      have hr := hν'_props u hu
      have hc := hcol_pt u huA
      exact ⟨by rw [map_add, map_smul, map_smul, hr.2.2.2.1, hc.2.1],
             by rw [map_add, map_smul, map_smul, hr.2.2.2.2.1, hc.2.2.1]⟩
    · exact ⟨(hν'_props u hu).2.2.2.1, (hν'_props u hu).2.2.2.2.1⟩
  have hV_eq_w : ∀ u ∈ A_col, 1014 / 1024 ≤ ‖u‖ → V₀ u = w₀ u ∧ V₁ u = w₁ u := fun u hu hge => by
    have hχ : χ₂ u = 1 := radialStep2D_eq_one (by norm_num) (by norm_num) hge
    exact ⟨by dsimp [V₀]; simp only [hu.1, ↓reduceIte, hχ]; simp,
           by dsimp [V₁]; simp only [hu.1, ↓reduceIte, hχ]; simp⟩
  -- Key upper-triangular linear independence of `(D(T.Φ ∘ g) u e₀, D(T.Φ ∘ g) u e₁, V₀ u, V₁ u)`!
  have hV_li : ∀ u ∈ Metric.ball (0 : Euc 2) R_ext, ∀ (h : Euc 2) (c₀ c₁ : ℝ),
      fderiv ℝ (T.Φ ∘ g) u h + c₀ • V₀ u + c₁ • V₁ u = 0 → h = 0 ∧ c₀ = 0 ∧ c₁ = 0 := by
    intro u hu h c₀ c₁ hsum
    have hgu_at := hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall hu)))
    have hfu : g u ∈ T.U₀ := T.U₁_subset_U₀ (hg_in_U₁ u (Metric.ball_subset_closedBall hu))
    have himm_u := hg_imm u (hcbR_U₁ (Metric.ball_subset_closedBall hu))
    have hP_proj : c₀ • manNormalProj T g u (V₀ u) + c₁ • manNormalProj T g u (V₁ u) = 0 := by
      have h0 : manNormalProj T g u (fderiv ℝ (T.Φ ∘ g) u h + c₀ • V₀ u + c₁ • V₁ u) = 0 := by
        rw [hsum]; dsimp [manNormalProj]; simp
      have hlin : manNormalProj T g u (fderiv ℝ (T.Φ ∘ g) u h + c₀ • V₀ u + c₁ • V₁ u) =
          manNormalProj T g u (fderiv ℝ (T.Φ ∘ g) u h) +
          c₀ • manNormalProj T g u (V₀ u) + c₁ • manNormalProj T g u (V₁ u) := by
        dsimp [manNormalProj]; simp only [map_add, map_smul, inner_add_right, inner_smul_right]; module
      rw [hlin, (manNormalProj_specs T hgu_at hfu himm_u 0).2.2.2.1 h, zero_add] at h0
      exact h0
    have hc01 : c₀ = 0 ∧ c₁ = 0 := by
      by_cases hge : 1012 / 1024 ≤ ‖u‖
      · have huA : u ∈ A_col := ⟨by linarith, mem_ball_zero_iff.mp hu⟩
        have hrot := hν'_eq_μ u huA hge
        have hc := hcol_pt u huA
        set t := χ₂ u
        have ht0 : 0 ≤ t := (radialStep2D_mem_Icc _ _ u).1
        have ht1 : t ≤ 1 := (radialStep2D_mem_Icc _ _ u).2
        set p0 := manNormalProj T g u (w₀ u)
        set p1 := manNormalProj T g u (w₁ u)
        have hp0_eq : p0 = ‖p0‖ • μ₀ u := by
          dsimp [μ₀, collarGSNormal0, p0]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc.2.2.2.1), one_smul]
        set q1 := p1 - ⟪μ₀ u, p1⟫ • μ₀ u
        have hp1_eq : p1 = ⟪μ₀ u, p1⟫ • μ₀ u + ‖q1‖ • μ₁ u := by
          have hq : q1 = ‖q1‖ • μ₁ u := by
            dsimp [μ₁, collarGSNormal1, q1, p1, μ₀]
            rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc.2.2.2.2.1), one_smul]
          dsimp [q1] at hq; rw [← hq]; abel
        have hPV0 : manNormalProj T g u (V₀ u) = ((1 - t) + t * ‖p0‖) • μ₀ u := by
          have hV0_eq : V₀ u = (1 - t) • μ₀ u + t • w₀ u := by
            dsimp [V₀, t]; simp only [huA.1, ↓reduceIte, hrot.1]
          rw [hV0_eq]
          have hlin : manNormalProj T g u ((1 - t) • μ₀ u + t • w₀ u) =
              (1 - t) • manNormalProj T g u (μ₀ u) + t • p0 := by
            dsimp [manNormalProj, p0]; simp only [map_add, map_smul, inner_add_right, inner_smul_right]; module
          rw [hlin, (manNormalProj_specs T hgu_at hfu himm_u (μ₀ u)).2.2.1
            hc.2.2.2.2.2.2.2.2.1 (fun z => (hc.2.2.2.2.2.2.2.2.2.2 z).1)]
          conv_lhs => rw [hp0_eq]
          module
        have hPV1 : manNormalProj T g u (V₁ u) = (t * ⟪μ₀ u, p1⟫) • μ₀ u + ((1 - t) + t * ‖q1‖) • μ₁ u := by
          have hV1_eq : V₁ u = (1 - t) • μ₁ u + t • w₁ u := by
            dsimp [V₁, t]; simp only [huA.1, ↓reduceIte, hrot.2]
          rw [hV1_eq]
          have hlin : manNormalProj T g u ((1 - t) • μ₁ u + t • w₁ u) =
              (1 - t) • manNormalProj T g u (μ₁ u) + t • p1 := by
            dsimp [manNormalProj, p1]; simp only [map_add, map_smul, inner_add_right, inner_smul_right]; module
          rw [hlin, (manNormalProj_specs T hgu_at hfu himm_u (μ₁ u)).2.2.1
            hc.2.2.2.2.2.2.2.2.2.1 (fun z => (hc.2.2.2.2.2.2.2.2.2.2 z).2)]
          conv_lhs => rw [hp1_eq]
          module
        rw [hPV0, hPV1] at hP_proj
        have hq1_pos : 0 < ‖q1‖ := hc.2.2.2.2.1
        have hp0_pos : 0 < ‖p0‖ := hc.2.2.2.1
        have hdiag1 : 0 < (1 - t) + t * ‖q1‖ := by
          by_cases ht_eq : t = 0
          · rw [ht_eq]; norm_num
          · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
            nlinarith [ht1, mul_pos ht_pos hq1_pos]
        have hdiag0 : 0 < (1 - t) + t * ‖p0‖ := by
          by_cases ht_eq : t = 0
          · rw [ht_eq]; norm_num
          · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
            nlinarith [ht1, mul_pos ht_pos hp0_pos]
        have hμ0_n : ‖μ₀ u‖ = 1 := hc.2.2.2.2.2.1
        have hμ1_n : ‖μ₁ u‖ = 1 := hc.2.2.2.2.2.2.1
        have hμ01 : ⟪μ₀ u, μ₁ u⟫ = 0 := hc.2.2.2.2.2.2.2.1
        have h1_zero : c₁ * ((1 - t) + t * ‖q1‖) = 0 := by
          have hi := congrArg (fun z => ⟪z, μ₁ u⟫) hP_proj
          simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
            hμ01, real_inner_self_eq_norm_sq, hμ1_n] at hi
          linarith
        have hc1_0 : c₁ = 0 := (mul_eq_zero.mp h1_zero).resolve_right hdiag1.ne'
        rw [hc1_0, zero_smul, add_zero] at hP_proj
        have h0_zero : c₀ * ((1 - t) + t * ‖p0‖) = 0 := by
          have hi := congrArg (fun z => ⟪z, μ₀ u⟫) hP_proj
          simp only [inner_smul_left, RCLike.conj_to_real, inner_zero_left,
            real_inner_self_eq_norm_sq, hμ0_n] at hi
          linarith
        exact ⟨(mul_eq_zero.mp h0_zero).resolve_right hdiag0.ne', hc1_0⟩
      · push Not at hge
        have hV0_eq : V₀ u = rot.1 u := by
          dsimp [V₀, χ₂]; split_ifs
          · rw [radialStep2D_eq_zero (by norm_num) (by norm_num) hge.le]; simp
          · rfl
        have hV1_eq : V₁ u = rot.2 u := by
          dsimp [V₁, χ₂]; split_ifs
          · rw [radialStep2D_eq_zero (by norm_num) (by norm_num) hge.le]; simp
          · rfl
        have hr := hν'_props u hu
        have hr0_n : ‖rot.1 u‖ = 1 := hr.1
        have hr1_n : ‖rot.2 u‖ = 1 := hr.2.1
        have hr01 : ⟪rot.1 u, rot.2 u⟫ = 0 := hr.2.2.1
        rw [hV0_eq, hV1_eq,
          (manNormalProj_specs T hgu_at hfu himm_u (rot.1 u)).2.2.1 hr.2.2.2.1 (fun z => (hr.2.2.2.2.2 z).1),
          (manNormalProj_specs T hgu_at hfu himm_u (rot.2 u)).2.2.1 hr.2.2.2.2.1 (fun z => (hr.2.2.2.2.2 z).2)] at hP_proj
        have hc0 : c₀ = 0 := by
          have hi := congrArg (fun z => ⟪z, rot.1 u⟫) hP_proj
          simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
            real_inner_self_eq_norm_sq, hr0_n] at hi
          rw [real_inner_comm (rot.1 u) (rot.2 u), hr01] at hi
          linarith
        have hc1 : c₁ = 0 := by
          have hi := congrArg (fun z => ⟪z, rot.2 u⟫) hP_proj
          simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
            real_inner_self_eq_norm_sq, hr1_n, hr01] at hi
          linarith
        exact ⟨hc0, hc1⟩
    rw [hc01.1, hc01.2, zero_smul, zero_smul, add_zero, add_zero] at hsum
    -- Injectivity of `fderiv (T.Φ ∘ g) u` gives `h = 0`!
    let e := chartAt Euc4 (g u)
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u)
    have hsrc : g u ∈ e.source := mem_chart_source Euc4 (g u)
    have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (g u)) := contMDiffAt_iff_contDiffAt.mp
      ((T.contMDiff_Φ _).comp (e (g u))
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc))))
    have heg_cd : ContDiffAt ℝ ∞ (e ∘ g) u := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp u hgu_at)
    have hev : (T.Φ ∘ g) =ᶠ[𝓝 u] (T.Φ ∘ e.symm) ∘ (e ∘ g) := by
      filter_upwards [hgu_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with z hz
      change T.Φ (g z) = T.Φ (e.symm (e (g z))); rw [e.left_inv hz]
    have hfd_eq : fderiv ℝ (T.Φ ∘ g) u =
        (fderiv ℝ (T.Φ ∘ e.symm) (e (g u))).comp (fderiv ℝ (e ∘ g) u) := by
      rw [hev.fderiv_eq]
      exact ((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp u
        (heg_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hfd_inj : Function.Injective (fderiv ℝ (T.Φ ∘ g) u) := by
      rw [hfd_eq]
      exact (T.immersion_Φ (g u) hfu e he hsrc).comp
        ((isManifoldImmersionAt_iff_chart hgu_at he hsrc).mp himm_u)
    exact ⟨hfd_inj (hsum.trans (map_zero _).symm), hc01.1, hc01.2⟩
  -- Step 3: Exact 1-jet convex map splice `Ψ_amb` on `[1014/1024, 1016/1024]` and compact choice of `ε₀ > 0`!
  let χ₃ : Euc 2 → ℝ := radialStep2D (1014 / 1024) (1016 / 1024)
  let R₁ : ℝ := (1 + R_ext) / 2
  have hR₁_gt1 : 1 < R₁ := by dsimp [R₁]; linarith
  have hR₁_ltR : R₁ < R_ext := by dsimp [R₁]; linarith
  let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
  let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
  have hpL_mk : ∀ u v : Euc 2, pL (euc2ProdToEuc4 (u, v)) = u := fun u v => by
    ext i; fin_cases i <;> rfl
  have hpR_mk : ∀ u v : Euc 2, pR (euc2ProdToEuc4 (u, v)) = v := fun u v => by
    ext i; fin_cases i <;> rfl
  have hpLR_eta : ∀ η : Euc4, euc2ProdToEuc4 (pL η, pR η) = η := fun η => by
    ext i; fin_cases i <;> rfl
  let Ψ_amb : Euc4 → Euc T.N := fun z =>
    let u := pL z; let v := pR z
    if 63 / 64 < ‖u‖ then
      (1 - χ₃ u) • (T.Φ (g u) + v 0 • V₀ u + v 1 • V₁ u) +
        χ₃ u • T.Φ (φ (whitneyInnerExt z))
    else T.Φ (g u) + v 0 • V₀ u + v 1 • V₁ u
  let Ω₄ : Set Euc4 := {z : Euc4 | ‖pL z‖ < R_ext ∧ ‖pR z‖ < 1 + 1 / 64}
  have hΩ₄_open : IsOpen Ω₄ :=
    (isOpen_lt (continuous_norm.comp pL.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp pR.continuous) continuous_const)
  have hΨ_sm : ContDiffOn ℝ ∞ Ψ_amb Ω₄ := by
    intro z hz
    have hu_ball : pL z ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr hz.1
    have hΦg_sm : ContDiffOn ℝ ∞ (fun w : Euc4 => T.Φ (g (pL w))) Ω₄ :=
      (contMDiffOn_iff_contDiffOn.mp (T.contMDiff_Φ.comp_contMDiffOn
        (hg_sm.mono (Metric.ball_subset_closedBall.trans hcbR_U₁)))).comp pL.contDiff.contDiffOn
        (fun w hw => mem_ball_zero_iff.mpr hw.1)
    have hV0_4 : ContDiffOn ℝ ∞ (fun w : Euc4 => V₀ (pL w)) Ω₄ :=
      hV_sm.1.comp pL.contDiff.contDiffOn (fun w hw => mem_ball_zero_iff.mpr hw.1)
    have hV1_4 : ContDiffOn ℝ ∞ (fun w : Euc4 => V₁ (pL w)) Ω₄ :=
      hV_sm.2.comp pL.contDiff.contDiffOn (fun w hw => mem_ball_zero_iff.mpr hw.1)
    have hlin_sm : ContDiffOn ℝ ∞
        (fun w : Euc4 => T.Φ (g (pL w)) + (pR w 0) • V₀ (pL w) + (pR w 1) • V₁ (pL w)) Ω₄ :=
      (hΦg_sm.add ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pR).contDiff.contDiffOn).smul hV0_4)).add
        ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pR).contDiff.contDiffOn).smul hV1_4)
    by_cases hgt : 1013 / 1024 < ‖pL z‖
    · let O : Set Euc4 := {w : Euc4 | 1013 / 1024 < ‖pL w‖ ∧ ‖pL w‖ < R_ext ∧ ‖pR w‖ < 1 + 1 / 64}
      have hO_open : IsOpen O :=
        (isOpen_lt continuous_const (continuous_norm.comp pL.continuous)).inter hΩ₄_open
      have hzO : z ∈ O := ⟨hgt, hz.1, hz.2⟩
      have hO_sub : O ⊆ Ω₄ := fun _ hw => ⟨hw.2.1, hw.2.2⟩
      have hΦφ_sm : ContDiffOn ℝ ∞ (fun w : Euc4 => T.Φ (φ (whitneyInnerExt w))) O := by
        refine contMDiffOn_iff_contDiffOn.mp (T.contMDiff_Φ.comp_contMDiffOn
          (hφ_sm.comp contDiff_whitneyInnerExt.contMDiff.contMDiffOn fun w hw => ?_))
        have hw_eq : w = euc2ProdToEuc4 (pL w, pR w) := by
          ext i; fin_cases i <;> rfl
        rw [hw_eq]
        exact whitneyInnerExt_mem_outerThickOpen_wide (by linarith [hw.1]) (by linarith [hw.2.1]) hw.2.2
      have hev : Ψ_amb =ᶠ[𝓝 z] fun w =>
          (1 - χ₃ (pL w)) • (T.Φ (g (pL w)) + (pR w 0) • V₀ (pL w) + (pR w 1) • V₁ (pL w)) +
            χ₃ (pL w) • T.Φ (φ (whitneyInnerExt w)) := by
        filter_upwards [hO_open.mem_nhds hzO] with w hw
        have hgt' : 63 / 64 < ‖pL w‖ := by linarith [hw.1]
        simp only [Ψ_amb, hgt', ↓reduceIte]
      have hχ3_4 : ContDiffOn ℝ ∞ (fun w : Euc4 => χ₃ (pL w)) O :=
        ((contDiff_radialStep2D _ _).comp pL.contDiff).contDiffOn
      exact ((((contDiffOn_const.sub hχ3_4).smul (hlin_sm.mono hO_sub)).add
        (hχ3_4.smul hΦφ_sm)).contDiffAt (hO_open.mem_nhds hzO)).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · push Not at hgt
      let O : Set Euc4 := {w : Euc4 | ‖pL w‖ < 1014 / 1024 ∧ ‖pR w‖ < 1 + 1 / 64}
      have hO_open : IsOpen O :=
        (isOpen_lt (continuous_norm.comp pL.continuous) continuous_const).inter
          (isOpen_lt (continuous_norm.comp pR.continuous) continuous_const)
      have hzO : z ∈ O := ⟨by linarith, hz.2⟩
      have hev : Ψ_amb =ᶠ[𝓝 z] fun w =>
          T.Φ (g (pL w)) + (pR w 0) • V₀ (pL w) + (pR w 1) • V₁ (pL w) := by
        filter_upwards [hO_open.mem_nhds hzO] with w hw
        dsimp only [Ψ_amb, χ₃]; split_ifs
        · rw [radialStep2D_eq_zero (by norm_num) (by norm_num) (le_of_lt hw.1)]; simp
        · rfl
      exact ((hlin_sm.contDiffAt (hΩ₄_open.mem_nhds hz)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hΨ_zero : ∀ u ∈ Metric.ball (0 : Euc 2) R_ext, Ψ_amb (euc2ProdToEuc4 (u, 0)) = T.Φ (g u) := fun u hu => by
    have hpL : pL (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by ext i; fin_cases i <;> rfl
    have hpR : pR (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by ext i; fin_cases i <;> rfl
    dsimp only [Ψ_amb]; rw [hpL, hpR]; split_ifs with hgt
    · rw [whitneyInnerExt_core u, ← hg_eq u hgt.le (mem_ball_zero_iff.mp hu).le]
      simp only [PiLp.zero_apply, zero_smul, add_zero]
      module
    · simp
  -- Exact 1-jet derivative of `Ψ_amb` at `(u, 0)`!
  have hΨ_fderiv_zero : ∀ u ∈ Metric.ball (0 : Euc 2) R_ext, ∀ ξ : Euc4,
      fderiv ℝ Ψ_amb (euc2ProdToEuc4 (u, 0)) ξ =
        fderiv ℝ (T.Φ ∘ g) u (pL ξ) + (pR ξ 0) • V₀ u + (pR ξ 1) • V₁ u := by
    intro u hu ξ
    let z0 := euc2ProdToEuc4 (u, (0 : Euc 2))
    have hpL0 : pL z0 = u := hpL_mk u 0
    have hpR0 : pR z0 = 0 := hpR_mk u 0
    have hz0_Ω : z0 ∈ Ω₄ := by
      refine ⟨?_, ?_⟩
      · show ‖pL z0‖ < R_ext; rw [hpL0]; exact mem_ball_zero_iff.mp hu
      · show ‖pR z0‖ < 1 + 1 / 64; rw [hpR0]; simp; norm_num
    let L_lin : Euc4 →L[ℝ] Euc T.N :=
      (fderiv ℝ (T.Φ ∘ g) u).comp pL +
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pR).smulRight (V₀ u) +
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pR).smulRight (V₁ u)
    have hΦg_at : ContDiffAt ℝ ∞ (T.Φ ∘ g) u := contMDiffAt_iff_contDiffAt.mp
      ((T.contMDiff_Φ _).comp u (hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall hu)))))
    let A_fun : Euc4 → Euc T.N := fun w => T.Φ (g (pL w)) + (pR w 0) • V₀ (pL w) + (pR w 1) • V₁ (pL w)
    have hA_fd : HasFDerivAt A_fun L_lin z0 := by
      have h1_raw := (hpL0.symm ▸ (hΦg_at.differentiableAt (by simp)).hasFDerivAt).comp z0 pL.hasFDerivAt
      have h1 : HasFDerivAt (fun w : Euc4 => T.Φ (g (pL w))) ((fderiv ℝ (T.Φ ∘ g) u).comp pL) z0 := by
        rwa [hpL0] at h1_raw
      have hV0_d : DifferentiableAt ℝ (fun w : Euc4 => V₀ (pL w)) z0 :=
        ((hV_sm.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hpL0 ▸ hu))).comp z0 pL.contDiff.contDiffAt).differentiableAt (by simp)
      have hV1_d : DifferentiableAt ℝ (fun w : Euc4 => V₁ (pL w)) z0 :=
        ((hV_sm.2.contDiffAt (Metric.isOpen_ball.mem_nhds (hpL0 ▸ hu))).comp z0 pL.contDiff.contDiffAt).differentiableAt (by simp)
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pR).hasFDerivAt (x := z0) |>.smul hV0_d.hasFDerivAt
      have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pR).hasFDerivAt (x := z0) |>.smul hV1_d.hasFDerivAt
      have hpR0_0 : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pR) z0 = 0 := by
        change pR z0 0 = 0; rw [hpR0]; rfl
      have hpR0_1 : ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pR) z0 = 0 := by
        change pR z0 1 = 0; rw [hpR0]; rfl
      rw [hpR0_0, zero_smul, zero_add, hpL0] at h2
      rw [hpR0_1, zero_smul, zero_add, hpL0] at h3
      exact (h1.add h2).add h3
    by_cases hgt : 1014 / 1024 < ‖u‖
    · -- On `1014/1024 < ‖u‖`: BOTH `A_fun` AND `T.Φ ∘ φ ∘ whitneyInnerExt` have identical value AND derivative `L_lin` at `z0`!
      have huA : u ∈ A_col := ⟨by linarith, mem_ball_zero_iff.mp hu⟩
      have hV_w := hV_eq_w u huA hgt.le
      let B_fun : Euc4 → Euc T.N := fun w => T.Φ (φ (whitneyInnerExt w))
      have hB_sm : ContDiffAt ℝ ∞ B_fun z0 := contMDiffAt_iff_contDiffAt.mp
        ((T.contMDiff_Φ _).comp z0
          ((hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds
            (whitneyInnerExt_mem_outerThickOpen (by linarith) (by linarith [mem_ball_zero_iff.mp hu]) (by simp)))).comp z0
            contDiff_whitneyInnerExt.contMDiff.contMDiffAt))
      have hB_fd_eq : fderiv ℝ B_fun z0 = L_lin := by
        apply ContinuousLinearMap.ext; intro η
        have hη : η = euc2ProdToEuc4 (pL η, 0) + (pR η 0) • EuclideanSpace.single 2 (1 : ℝ) +
            (pR η 1) • EuclideanSpace.single 3 (1 : ℝ) := by
          conv_lhs => rw [← hpLR_eta η]
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        conv_lhs => rw [hη]
        rw [map_add, map_add, map_smul, map_smul]
        have h1 : fderiv ℝ B_fun z0 (euc2ProdToEuc4 (pL η, 0)) = fderiv ℝ (T.Φ ∘ g) u (pL η) := by
          let emb0 : Euc 2 →L[ℝ] Euc4 :=
            ({ toFun := fun x => euc2ProdToEuc4 (x, (0 : Euc 2))
               map_add' := fun a b => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
               map_smul' := fun c a => by ext i; fin_cases i <;> simp [euc2ProdToEuc4] } :
              Euc 2 →ₗ[ℝ] Euc4).toContinuousLinearMap
          have hev : (T.Φ ∘ g) =ᶠ[𝓝 u] B_fun ∘ emb0 := by
            filter_upwards [hA_open.mem_nhds huA] with x hx
            change T.Φ (g x) = T.Φ (φ (whitneyInnerExt (euc2ProdToEuc4 (x, 0))))
            rw [hg_eq x hx.1.le hx.2.le, whitneyInnerExt_core x]
          rw [hev.fderiv_eq, ((hB_sm.differentiableAt (by simp)).hasFDerivAt.comp u emb0.hasFDerivAt).fderiv]
          rfl
        have hw0_def : fderiv ℝ B_fun z0 (EuclideanSpace.single 2 1) = w₀ u := rfl
        have hw1_def : fderiv ℝ B_fun z0 (EuclideanSpace.single 3 1) = w₁ u := rfl
        rw [h1, hw0_def, hw1_def, ← hV_w.1, ← hV_w.2]
        rfl
      have hB_fd : HasFDerivAt B_fun L_lin z0 := hB_fd_eq ▸ (hB_sm.differentiableAt (by simp)).hasFDerivAt
      have hAB0 : A_fun z0 = B_fun z0 := by
        dsimp [A_fun, B_fun]; rw [hpL0, hpR0]
        simp only [PiLp.zero_apply, zero_smul, add_zero]
        rw [whitneyInnerExt_core u, hg_eq u huA.1.le huA.2.le]
      have hχ_d : DifferentiableAt ℝ (fun w : Euc4 => χ₃ (pL w)) z0 :=
        (((contDiff_radialStep2D _ _).comp pL.contDiff).differentiable (by simp) z0)
      have h1mχ_d : HasFDerivAt (fun w : Euc4 => 1 - χ₃ (pL w)) (-fderiv ℝ (fun w => χ₃ (pL w)) z0) z0 :=
        (hasFDerivAt_const (1 : ℝ) z0).sub hχ_d.hasFDerivAt |>.congr_fderiv (by ext; simp)
      have hcomb : HasFDerivAt (fun w : Euc4 => (1 - χ₃ (pL w)) • A_fun w + χ₃ (pL w) • B_fun w) L_lin z0 := by
        have h1 := h1mχ_d.smul hA_fd
        have h2 := hχ_d.hasFDerivAt.smul hB_fd
        refine (h1.add h2).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro η
        change ((1 - χ₃ (pL z0)) • L_lin η + (-(fderiv ℝ (fun w => χ₃ (pL w)) z0 η)) • A_fun z0) +
          (χ₃ (pL z0) • L_lin η + (fderiv ℝ (fun w => χ₃ (pL w)) z0 η) • B_fun z0) = L_lin η
        rw [hAB0]; module
      have hev : Ψ_amb =ᶠ[𝓝 z0] fun w => (1 - χ₃ (pL w)) • A_fun w + χ₃ (pL w) • B_fun w := by
        have hO : IsOpen {w : Euc4 | 63 / 64 < ‖pL w‖} :=
          isOpen_lt continuous_const (continuous_norm.comp pL.continuous)
        have hz0_O : 63 / 64 < ‖pL z0‖ := by rw [hpL0]; linarith
        filter_upwards [hO.mem_nhds hz0_O] with w hw
        have hgt' : 63 / 64 < ‖pL w‖ := hw
        simp only [Ψ_amb, A_fun, B_fun, hgt', ↓reduceIte]
      rw [(hcomb.congr_of_eventuallyEq hev).fderiv]; rfl
    · push Not at hgt
      -- On `‖u‖ ≤ 1014/1024`: `χ₃ (pL w) = 0` on a neighborhood of `z0` if `‖u‖ < 1014/1024`,
      -- OR at `‖u‖ = 1014/1024` BOTH `A_fun` and `B_fun` STILL match at `z0`!
      by_cases hlt : ‖u‖ < 1014 / 1024
      · have hO : IsOpen {w : Euc4 | ‖pL w‖ < 1014 / 1024} :=
          isOpen_lt (continuous_norm.comp pL.continuous) continuous_const
        have hz0_O : ‖pL z0‖ < 1014 / 1024 := by rw [hpL0]; exact hlt
        have hev : Ψ_amb =ᶠ[𝓝 z0] A_fun := by
          filter_upwards [hO.mem_nhds hz0_O] with w hw
          dsimp only [Ψ_amb, A_fun, χ₃]; split_ifs
          · rw [radialStep2D_eq_zero (by norm_num) (by norm_num) (le_of_lt hw)]; simp
          · rfl
        rw [(hA_fd.congr_of_eventuallyEq hev).fderiv]; rfl
      · have heq : ‖u‖ = 1014 / 1024 := le_antisymm hgt (not_lt.mp hlt)
        have huA : u ∈ A_col := ⟨by linarith, mem_ball_zero_iff.mp hu⟩
        have hV_w := hV_eq_w u huA (le_of_eq heq.symm)
        let B_fun : Euc4 → Euc T.N := fun w => T.Φ (φ (whitneyInnerExt w))
        have hB_sm : ContDiffAt ℝ ∞ B_fun z0 := contMDiffAt_iff_contDiffAt.mp
          ((T.contMDiff_Φ _).comp z0
            ((hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds
              (whitneyInnerExt_mem_outerThickOpen (by linarith) (by linarith [mem_ball_zero_iff.mp hu]) (by simp)))).comp z0
              contDiff_whitneyInnerExt.contMDiff.contMDiffAt))
        have hB_fd_eq : fderiv ℝ B_fun z0 = L_lin := by
          apply ContinuousLinearMap.ext; intro η
          have hη : η = euc2ProdToEuc4 (pL η, 0) + (pR η 0) • EuclideanSpace.single 2 (1 : ℝ) +
              (pR η 1) • EuclideanSpace.single 3 (1 : ℝ) := by
            conv_lhs => rw [← hpLR_eta η]
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          conv_lhs => rw [hη]
          rw [map_add, map_add, map_smul, map_smul]
          have h1 : fderiv ℝ B_fun z0 (euc2ProdToEuc4 (pL η, 0)) = fderiv ℝ (T.Φ ∘ g) u (pL η) := by
            let emb0 : Euc 2 →L[ℝ] Euc4 :=
              ({ toFun := fun x => euc2ProdToEuc4 (x, (0 : Euc 2))
                 map_add' := fun a b => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
                 map_smul' := fun c a => by ext i; fin_cases i <;> simp [euc2ProdToEuc4] } :
                Euc 2 →ₗ[ℝ] Euc4).toContinuousLinearMap
            have hev : (T.Φ ∘ g) =ᶠ[𝓝 u] B_fun ∘ emb0 := by
              filter_upwards [hA_open.mem_nhds huA] with x hx
              change T.Φ (g x) = T.Φ (φ (whitneyInnerExt (euc2ProdToEuc4 (x, 0))))
              rw [hg_eq x hx.1.le hx.2.le, whitneyInnerExt_core x]
            rw [hev.fderiv_eq, ((hB_sm.differentiableAt (by simp)).hasFDerivAt.comp u emb0.hasFDerivAt).fderiv]
            rfl
          have hw0_def : fderiv ℝ B_fun z0 (EuclideanSpace.single 2 1) = w₀ u := rfl
          have hw1_def : fderiv ℝ B_fun z0 (EuclideanSpace.single 3 1) = w₁ u := rfl
          rw [h1, hw0_def, hw1_def, ← hV_w.1, ← hV_w.2]
          rfl
        have hB_fd : HasFDerivAt B_fun L_lin z0 := hB_fd_eq ▸ (hB_sm.differentiableAt (by simp)).hasFDerivAt
        have hAB0 : A_fun z0 = B_fun z0 := by
          dsimp [A_fun, B_fun]; rw [hpL0, hpR0]
          simp only [PiLp.zero_apply, zero_smul, add_zero]
          rw [whitneyInnerExt_core u, hg_eq u huA.1.le huA.2.le]
        have hχ_d : DifferentiableAt ℝ (fun w : Euc4 => χ₃ (pL w)) z0 :=
          (((contDiff_radialStep2D _ _).comp pL.contDiff).differentiable (by simp) z0)
        have h1mχ_d : HasFDerivAt (fun w : Euc4 => 1 - χ₃ (pL w)) (-fderiv ℝ (fun w => χ₃ (pL w)) z0) z0 :=
          (hasFDerivAt_const (1 : ℝ) z0).sub hχ_d.hasFDerivAt |>.congr_fderiv (by ext; simp)
        have hcomb : HasFDerivAt (fun w : Euc4 => (1 - χ₃ (pL w)) • A_fun w + χ₃ (pL w) • B_fun w) L_lin z0 := by
          have h1 := h1mχ_d.smul hA_fd
          have h2 := hχ_d.hasFDerivAt.smul hB_fd
          refine (h1.add h2).congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro η
          change ((1 - χ₃ (pL z0)) • L_lin η + (-(fderiv ℝ (fun w => χ₃ (pL w)) z0 η)) • A_fun z0) +
            (χ₃ (pL z0) • L_lin η + (fderiv ℝ (fun w => χ₃ (pL w)) z0 η) • B_fun z0) = L_lin η
          rw [hAB0]; module
        have hev : Ψ_amb =ᶠ[𝓝 z0] fun w => (1 - χ₃ (pL w)) • A_fun w + χ₃ (pL w) • B_fun w := by
          have hO : IsOpen {w : Euc4 | 63 / 64 < ‖pL w‖} :=
            isOpen_lt continuous_const (continuous_norm.comp pL.continuous)
          have hz0_O : 63 / 64 < ‖pL z0‖ := by rw [hpL0]; linarith
          filter_upwards [hO.mem_nhds hz0_O] with w hw
          have hgt' : 63 / 64 < ‖pL w‖ := hw
          simp only [Ψ_amb, A_fun, B_fun, hgt', ↓reduceIte]
        rw [(hcomb.congr_of_eventuallyEq hev).fderiv]; rfl
  -- Compact uniform fiber thickness `ε₀ ∈ (0, 1/4]` on `closedBall 0 (1018/1024)`!
  -- First, compute positive `C^0` margin `ε_c0 > 0` keeping `g '' closedBall 0 (1018/1024)` disjoint from `K_tot`
  -- AND preserving `HasControlDiameter r (chainControlRadius δ_det 2)` around `g '' ClosedD2`!
  let δ_half : ControlRadius := chainControlRadius δ_det 2 (by omega)
  have hεc0_ex : ∃ ε_c0 > 0,
      (∀ u : Euc 2, ‖u‖ ≤ 1018 / 1024 → Metric.ball (g u) ε_c0 ⊆ K_totᶜ) ∧
      (∀ y : M, (∃ u ∈ ClosedD2, dist y (g u) < ε_c0) →
        ∀ z : M, (∃ v ∈ ClosedD2, dist z (g v) < ε_c0) → dist (r y) (r z) < δ_half (r y)) := by
    have hcpt1 : IsCompact (g '' Metric.closedBall (0 : Euc 2) (1018 / 1024)) :=
      (isCompact_closedBall (0 : Euc 2) (1018 / 1024)).image_of_continuousOn
        (hg_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbR_U₁))
    obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := lebesgue_number_lemma_of_metric hcpt1
      (ι := Unit) (c := fun _ => K_totᶜ) (fun _ => hKtot_closed.isOpen_compl)
      (fun y ⟨u, hu, hEq⟩ => mem_iUnion.mpr ⟨(), hEq ▸ hg_avoid u (mem_closedBall_zero_iff.mp hu)⟩)
    -- Control diameter margin on `g '' ClosedD2` for `δ_half`
    have hg_c : ContinuousOn g ClosedD2 :=
      hg_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall hR_gt1.le).trans hcbR_U₁)
    let φm : ClosedD2 × ClosedD2 → ℝ := fun q => δ_half (r (g q.1.1)) - dist (r (g q.1.1)) (r (g q.2.1))
    have hφm_cont : Continuous φm :=
      (δ_half.continuous_toFun.comp (hr.comp (hg_c.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => q.1.2))).sub
        ((hr.comp (hg_c.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => q.1.2)).dist
          (hr.comp (hg_c.comp_continuous (continuous_subtype_val.comp continuous_snd) fun q => q.2.2)))
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    obtain ⟨q₀, _, hq₀_min⟩ := isCompact_univ.exists_isMinOn
      ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial⟩ hφm_cont.continuousOn
    set m : ℝ := φm q₀
    have hm_pos : 0 < m := sub_pos.mpr (hg_small _ ⟨q₀.1.1, q₀.1.2, rfl⟩ _ ⟨q₀.2.1, q₀.2.2, rfl⟩)
    have hW_open : ∀ y : M, ∃ ρ > 0, (y ∈ g '' ClosedD2 → ∀ w, dist w y < ρ →
        dist (r w) (r y) < m / 6 ∧ |δ_half (r w) - δ_half (r y)| < m / 6) := fun y => by
      by_cases hy : y ∈ g '' ClosedD2
      · have h1 : IsOpen {w : M | dist (r w) (r y) < m / 6} := isOpen_lt (hr.dist continuous_const) continuous_const
        have h2 : IsOpen {w : M | |δ_half (r w) - δ_half (r y)| < m / 6} :=
          isOpen_lt (continuous_abs.comp ((δ_half.continuous_toFun.comp hr).sub continuous_const)) continuous_const
        obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp (h1.inter h2) y
          ⟨by change dist (r y) (r y) < m / 6; rw [dist_self]; positivity,
           by change |δ_half (r y) - δ_half (r y)| < m / 6; rw [sub_self, abs_zero]; positivity⟩
        exact ⟨ρ, hρ_pos, fun _ w hw => hρ_sub hw⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
    choose rad hrad_pos hrad_spec using hW_open
    have hg_cpt : IsCompact (g '' ClosedD2) := (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn hg_c
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hg_cpt.elim_finite_subcover_image
      (fun y _ => Metric.isOpen_ball (x := y) (ε := rad y / 2))
      (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (half_pos (hrad_pos y))⟩)
    have hs_ne : hs_fin.toFinset.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov ⟨0, mem_closedBall_self zero_le_one, rfl⟩) with ⟨c, hcs, _⟩
      exact ⟨c, hs_fin.mem_toFinset.mpr hcs⟩
    let ε₂ : ℝ := hs_fin.toFinset.inf' hs_ne fun c => rad c / 2
    have hε₂_pos : 0 < ε₂ := (Finset.lt_inf'_iff hs_ne).mpr fun c _ => half_pos (hrad_pos c)
    refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun u hu w hw => ?_, fun y ⟨u, hu, hy⟩ z ⟨v, hv, hz⟩ => ?_⟩
    · obtain ⟨_, hsub⟩ := hε₁_sub (g u) ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩
      exact hsub (Metric.ball_subset_ball (min_le_left _ _) hw)
    · have hpt : ∀ (a : M) (x : Euc 2), x ∈ ClosedD2 → dist a (g x) < ε₂ →
          dist (r a) (r (g x)) < m / 3 ∧ |δ_half (r a) - δ_half (r (g x))| < m / 3 := fun a x hx ha => by
        rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨c, hcs, hgx⟩
        have hε₂_le : ε₂ ≤ rad c / 2 := Finset.inf'_le (fun c => rad c / 2) (hs_fin.mem_toFinset.mpr hcs)
        have ha_c : dist a c < rad c := by
          have := dist_triangle a (g x) c; have h2 := Metric.mem_ball.mp hgx; linarith
        have hsp := hrad_spec c (hs_sub hcs)
        have h1 := hsp (g x) (lt_trans (Metric.mem_ball.mp hgx) (half_lt_self (hrad_pos c)))
        have h2 := hsp a ha_c
        refine ⟨?_, ?_⟩
        · have htr := dist_triangle (r a) (r c) (r (g x))
          rw [dist_comm (r c) (r (g x))] at htr; linarith [h1.1, h2.1]
        · have htr := abs_add_le (δ_half (r a) - δ_half (r c)) (δ_half (r c) - δ_half (r (g x)))
          rw [sub_add_sub_cancel, abs_sub_comm (δ_half (r c))] at htr; linarith [h1.2, h2.2]
      obtain ⟨hdy, hδy⟩ := hpt y u hu (lt_of_lt_of_le hy (min_le_right _ _))
      obtain ⟨hdz, _⟩ := hpt z v hv (lt_of_lt_of_le hz (min_le_right _ _))
      have hm_le : m ≤ φm (⟨u, hu⟩, ⟨v, hv⟩) := hq₀_min trivial
      have htr1 : dist (r y) (r z) ≤ dist (r y) (r (g u)) + dist (r (g u)) (r (g v)) + dist (r (g v)) (r z) := by
        have h1 := dist_triangle (r y) (r (g u)) (r z)
        have h2 := dist_triangle (r (g u)) (r (g v)) (r z)
        linarith
      rw [dist_comm (r (g v)) (r z)] at htr1
      have hδ_lo : δ_half (r (g u)) - m / 3 < δ_half (r y) := by linarith [(abs_lt.mp hδy).1]
      dsimp only [φm] at hm_le; linarith
  obtain ⟨ε_c0, hεc0_pos, hεc0_avoid, hεc0_ctrl⟩ := hεc0_ex
  -- Now choose uniform `ε₀ ∈ (0, 1/4]` by compactness of `closedBall 0 (1018/1024)` so that for ALL
  -- `‖u‖ ≤ 1018/1024` and `‖v‖ < 2 * ε₀`:
  -- (a) `Ψ_amb (u, v) ∈ T.W`,
  -- (b) `dist (T.π (Ψ_amb (u, v))) (g u) < ε_c0`,
  -- (c) `T.π ∘ Ψ_amb` has BIJECTIVE chart differential at `(u, v)`,
  -- (d) for `1015/1024 ≤ ‖u‖ ≤ 1018/1024`, `φ (whitneyInnerExt (u, v)) ∈ T.U₁`!
  have hε0_ex : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
      ∀ (u v : Euc 2), ‖u‖ ≤ 1018 / 1024 → ‖v‖ < 2 * ε₀ →
        let z := euc2ProdToEuc4 (u, v)
        Ψ_amb z ∈ T.W ∧
        dist (T.π (Ψ_amb z)) (g u) < ε_c0 ∧
        Function.Bijective (fderiv ℝ (chartAt Euc4 (T.π (Ψ_amb z)) ∘ (T.π ∘ Ψ_amb)) z) ∧
        (1015 / 1024 ≤ ‖u‖ → φ (whitneyInnerExt z) ∈ T.U₁) := by
    have hpt : ∀ u : Euc 2, ∃ ρ > 0, (‖u‖ ≤ 1018 / 1024 →
        ∀ u' ∈ Metric.ball u ρ, ∀ v : Euc 2, ‖v‖ < ρ →
          let z := euc2ProdToEuc4 (u', v)
          Ψ_amb z ∈ T.W ∧
          dist (T.π (Ψ_amb z)) (g u') < ε_c0 ∧
          Function.Bijective (fderiv ℝ (chartAt Euc4 (T.π (Ψ_amb z)) ∘ (T.π ∘ Ψ_amb)) z) ∧
          (1015 / 1024 ≤ ‖u'‖ → φ (whitneyInnerExt z) ∈ T.U₁)) := by
      intro u; by_cases hu : ‖u‖ ≤ 1018 / 1024
      · have hu_ball : u ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr (by linarith)
        let z0 := euc2ProdToEuc4 (u, (0 : Euc 2))
        have hz0_Ω : z0 ∈ Ω₄ := ⟨by show ‖pL z0‖ < R_ext; rw [hpL_mk]; linarith,
          by show ‖pR z0‖ < 1 + 1 / 64; rw [hpR_mk]; simp; norm_num⟩
        let eu := chartAt Euc4 (g u)
        have heu := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u)
        have hsrc : g u ∈ eu.source := mem_chart_source Euc4 (g u)
        -- `T.π ∘ Ψ_amb` is smooth near `z0` with bijective derivative at `z0`!
        let O_W : Set Euc4 := Ω₄ ∩ Ψ_amb ⁻¹' (T.W ∩ T.π ⁻¹' eu.source)
        have hOW_open : IsOpen O_W :=
          hΨ_sm.continuousOn.isOpen_inter_preimage hΩ₄_open
            (T.contMDiffOn_π.continuousOn.isOpen_inter_preimage T.isOpen_W eu.open_source)
        have hz0_OW : z0 ∈ O_W := ⟨hz0_Ω, by
          show Ψ_amb z0 ∈ T.W ∧ T.π (Ψ_amb z0) ∈ eu.source
          dsimp only [z0]; rw [hΨ_zero u hu_ball]
          exact ⟨T.Φ_U₁_subset_W ⟨g u, hg_in_U₁ u (mem_closedBall_zero_iff.mpr (by linarith)), rfl⟩,
            by rw [T.π_comp_Φ _ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr (by linarith)))]; exact hsrc⟩⟩
        have hcomp_sm : ContDiffOn ℝ ∞ (eu ∘ T.π ∘ Ψ_amb) O_W := contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas heu).comp
            (T.contMDiffOn_π.comp (hΨ_sm.mono Set.inter_subset_left).contMDiffOn (fun _ hw => hw.2.1))
            (fun _ hw => hw.2.2))
        have hbij0 : Function.Bijective (fderiv ℝ (eu ∘ T.π ∘ Ψ_amb) z0) := by
          -- Show `fderiv (T.Φ ∘ T.π ∘ Ψ_amb) z0` is injective (since `T.P_tan (g u)` fixes `D(T.Φ ∘ g), V₀, V₁`!)
          have hΦ_comp : fderiv ℝ (T.Φ ∘ T.π ∘ Ψ_amb) z0 =
              (T.P_tan (g u)).comp (fderiv ℝ Ψ_amb z0) := by
            have hΦπ_at : ContDiffAt ℝ ∞ (T.Φ ∘ T.π) (Ψ_amb z0) := contMDiffAt_iff_contDiffAt.mp
              ((T.contMDiff_Φ _).comp (Ψ_amb z0)
                (T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds hz0_OW.2.1)))
            have hc := ((hΦπ_at.differentiableAt (by simp)).hasFDerivAt.comp z0
              ((hΨ_sm.contDiffAt (hΩ₄_open.mem_nhds hz0_Ω)).differentiableAt (by simp)).hasFDerivAt).fderiv
            change fderiv ℝ ((T.Φ ∘ T.π) ∘ Ψ_amb) z0 = _
            rw [hc, hΨ_zero u hu_ball, fderiv_tube_Phi_pi T (hg_in_U₁ u (mem_closedBall_zero_iff.mpr (by linarith)))]
          have hinj_Φ : Function.Injective (fderiv ℝ (T.Φ ∘ T.π ∘ Ψ_amb) z0) := by
            rw [hΦ_comp]
            intro ξ₁ ξ₂ hEq
            have h0 : T.P_tan (g u) (fderiv ℝ Ψ_amb z0 (ξ₁ - ξ₂)) = 0 := by
              rw [map_sub, map_sub]; exact sub_eq_zero.mpr hEq
            rw [hΨ_fderiv_zero u hu_ball (ξ₁ - ξ₂), map_add, map_add, map_smul, map_smul,
              tube_P_tan_fderiv_comp T (hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (mem_closedBall_zero_iff.mpr (by linarith)))))
                (T.U₁_subset_U₀ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr (by linarith)))),
              (hV_tan u hu_ball).1, (hV_tan u hu_ball).2] at h0
            obtain ⟨hpL0, hpR0, hpR1⟩ := hV_li u hu_ball _ _ _ h0
            have hdiff0 : ξ₁ - ξ₂ = 0 := by
              ext i; fin_cases i
              · exact congrArg (fun x : Euc 2 => x 0) hpL0
              · exact congrArg (fun x : Euc 2 => x 1) hpL0
              · exact hpR0
              · exact hpR1
            exact sub_eq_zero.mp hdiff0
          -- Compare `fderiv (T.Φ ∘ T.π ∘ Ψ_amb) z0 = fderiv (T.Φ ∘ eu.symm) (eu (g u)) ∘ fderiv (eu ∘ T.π ∘ Ψ_amb) z0`!
          have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ eu.symm) (eu (g u)) := contMDiffAt_iff_contDiffAt.mp
            ((T.contMDiff_Φ _).comp (eu (g u))
              ((contMDiffOn_symm_of_mem_maximalAtlas heu).contMDiffAt
                (eu.open_target.mem_nhds (eu.map_source hsrc))))
          have hev : (T.Φ ∘ T.π ∘ Ψ_amb) =ᶠ[𝓝 z0] (T.Φ ∘ eu.symm) ∘ (eu ∘ T.π ∘ Ψ_amb) := by
            filter_upwards [hOW_open.mem_nhds hz0_OW] with w hw
            change T.Φ (T.π (Ψ_amb w)) = T.Φ (eu.symm (eu (T.π (Ψ_amb w))))
            rw [eu.left_inv hw.2.2]
          have h0_eq : (eu ∘ T.π ∘ Ψ_amb) z0 = eu (g u) := by
            change eu (T.π (Ψ_amb z0)) = eu (g u)
            rw [hΨ_zero u hu_ball, T.π_comp_Φ _ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr (by linarith)))]
          have hcomp_eq : fderiv ℝ (T.Φ ∘ T.π ∘ Ψ_amb) z0 =
              (fderiv ℝ (T.Φ ∘ eu.symm) (eu (g u))).comp (fderiv ℝ (eu ∘ T.π ∘ Ψ_amb) z0) := by
            rw [hev.fderiv_eq]
            have hc := ((h0_eq.symm ▸ (hΦe_cd.differentiableAt (by simp)).hasFDerivAt).comp z0
              ((hcomp_sm.contDiffAt (hOW_open.mem_nhds hz0_OW)).differentiableAt (by simp)).hasFDerivAt).fderiv
            rwa [h0_eq] at hc
          have hinj_e : Function.Injective (fderiv ℝ (eu ∘ T.π ∘ Ψ_amb) z0) := fun a b h => by
            apply hinj_Φ; rw [hcomp_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]
          exact ⟨hinj_e, LinearMap.injective_iff_surjective.mp hinj_e⟩
        -- Openness of bijectivity + `dist < ε_c0` + `φ (whitneyInnerExt z) ∈ T.U₁` around `z0`!
        have hfd_cont : ContinuousOn (fderiv ℝ (eu ∘ T.π ∘ Ψ_amb)) O_W :=
          (hcomp_sm.fderiv_of_isOpen hOW_open (m := 0) (by simp)).continuousOn
        have hopen_bij : IsOpen (O_W ∩ fderiv ℝ (eu ∘ T.π ∘ Ψ_amb) ⁻¹' {L | Function.Bijective L}) :=
          hfd_cont.isOpen_inter_preimage hOW_open isOpen_bijective_clm4_d5d
        have hcont_dist : ContinuousOn (fun w : Euc4 => dist (T.π (Ψ_amb w)) (g (pL w))) O_W :=
          continuous_dist.comp_continuousOn
            ((T.contMDiffOn_π.continuousOn.comp (hΨ_sm.continuousOn.mono Set.inter_subset_left) (fun _ hw => (by exact hw.2.1))).prodMk
              ((hg_sm.continuousOn.mono (Metric.ball_subset_closedBall.trans hcbR_U₁)).comp
                pL.continuous.continuousOn (fun _ hw => mem_ball_zero_iff.mpr hw.1.1)))
        have hopen_dist : IsOpen (O_W ∩ (fun w : Euc4 => dist (T.π (Ψ_amb w)) (g (pL w))) ⁻¹' Iio ε_c0) :=
          hcont_dist.isOpen_inter_preimage hOW_open isOpen_Iio
        have hopen_U1 : IsOpen {w : Euc4 | 1015 / 1024 ≤ ‖pL w‖ →
            w ∈ Ω₄ ∧ φ (whitneyInnerExt w) ∈ T.U₁} := by
          by_cases hge : 1014 / 1024 < ‖u‖
          · -- Work directly with an open neighborhood around `z0`!
            have h1 : IsOpen {w : Euc4 | ‖pL w‖ < 1015 / 1024} :=
              isOpen_lt (continuous_norm.comp pL.continuous) continuous_const
            have h2 : IsOpen {w : Euc4 | 1014 / 1024 < ‖pL w‖ ∧ ‖pL w‖ < R_ext ∧ ‖pR w‖ < 1 + 1 / 64 ∧
                φ (whitneyInnerExt w) ∈ T.U₁} := by
              let O2 : Set Euc4 := {w | 1014 / 1024 < ‖pL w‖ ∧ ‖pL w‖ < R_ext ∧ ‖pR w‖ < 1 + 1 / 64}
              have hO2_open : IsOpen O2 :=
                (isOpen_lt continuous_const (continuous_norm.comp pL.continuous)).inter hΩ₄_open
              have hc : ContinuousOn (fun w => φ (whitneyInnerExt w)) O2 :=
                hφ_sm.continuousOn.comp contDiff_whitneyInnerExt.continuous.continuousOn fun w hw => by
                  have hw_eq : w = euc2ProdToEuc4 (pL w, pR w) := by ext i; fin_cases i <;> rfl
                  rw [hw_eq]
                  exact whitneyInnerExt_mem_outerThickOpen_wide (by linarith [hw.1]) (by linarith [hw.2.1]) hw.2.2
              convert hc.isOpen_inter_preimage hO2_open T.isOpen_U₁ using 1
              ext w; simp [O2, and_assoc]
            exact isOpen_iff_mem_nhds.mpr fun w hw => by
              by_cases hwlt : ‖pL w‖ < 1015 / 1024
              · exact Filter.mem_of_superset (h1.mem_nhds hwlt) fun y hy hge' => False.elim (not_lt.mpr hge' hy)
              · push Not at hwlt
                have hw2 : w ∈ {y : Euc4 | 1014 / 1024 < ‖pL y‖ ∧ ‖pL y‖ < R_ext ∧ ‖pR y‖ < 1 + 1 / 64 ∧
                    φ (whitneyInnerExt y) ∈ T.U₁} :=
                  ⟨by linarith, (hw hwlt).1.1, (hw hwlt).1.2, (hw hwlt).2⟩
                exact Filter.mem_of_superset (h2.mem_nhds hw2) fun y hy _ => ⟨⟨hy.2.1, hy.2.2.1⟩, hy.2.2.2⟩
          · have h1 : IsOpen {w : Euc4 | ‖pL w‖ < 1015 / 1024} :=
              isOpen_lt (continuous_norm.comp pL.continuous) continuous_const
            have h2 : IsOpen {w : Euc4 | 1014 / 1024 < ‖pL w‖ ∧ ‖pL w‖ < R_ext ∧ ‖pR w‖ < 1 + 1 / 64 ∧
                φ (whitneyInnerExt w) ∈ T.U₁} := by
              let O2 : Set Euc4 := {w | 1014 / 1024 < ‖pL w‖ ∧ ‖pL w‖ < R_ext ∧ ‖pR w‖ < 1 + 1 / 64}
              have hO2_open : IsOpen O2 :=
                (isOpen_lt continuous_const (continuous_norm.comp pL.continuous)).inter hΩ₄_open
              have hc : ContinuousOn (fun w => φ (whitneyInnerExt w)) O2 :=
                hφ_sm.continuousOn.comp contDiff_whitneyInnerExt.continuous.continuousOn fun w hw => by
                  have hw_eq : w = euc2ProdToEuc4 (pL w, pR w) := by ext i; fin_cases i <;> rfl
                  rw [hw_eq]
                  exact whitneyInnerExt_mem_outerThickOpen_wide (by linarith [hw.1]) (by linarith [hw.2.1]) hw.2.2
              convert hc.isOpen_inter_preimage hO2_open T.isOpen_U₁ using 1
              ext w; simp [O2, and_assoc]
            exact isOpen_iff_mem_nhds.mpr fun w hw => by
              by_cases hwlt : ‖pL w‖ < 1015 / 1024
              · exact Filter.mem_of_superset (h1.mem_nhds hwlt) fun y hy hge' => False.elim (not_lt.mpr hge' hy)
              · push Not at hwlt
                have hw2 : w ∈ {y : Euc4 | 1014 / 1024 < ‖pL y‖ ∧ ‖pL y‖ < R_ext ∧ ‖pR y‖ < 1 + 1 / 64 ∧
                    φ (whitneyInnerExt y) ∈ T.U₁} :=
                  ⟨by linarith, (hw hwlt).1.1, (hw hwlt).1.2, (hw hwlt).2⟩
                exact Filter.mem_of_superset (h2.mem_nhds hw2) fun y hy _ => ⟨⟨hy.2.1, hy.2.2.1⟩, hy.2.2.2⟩
        have hz0_all : z0 ∈ (O_W ∩ fderiv ℝ (eu ∘ T.π ∘ Ψ_amb) ⁻¹' {L | Function.Bijective L}) ∩
            ((O_W ∩ (fun w : Euc4 => dist (T.π (Ψ_amb w)) (g (pL w))) ⁻¹' Iio ε_c0) ∩
              {w : Euc4 | 1015 / 1024 ≤ ‖pL w‖ → w ∈ Ω₄ ∧ φ (whitneyInnerExt w) ∈ T.U₁}) := by
          refine ⟨⟨hz0_OW, hbij0⟩, ⟨hz0_OW, ?_⟩, fun hge => ⟨hz0_Ω, ?_⟩⟩
          · change dist (T.π (Ψ_amb z0)) (g (pL z0)) < ε_c0
            have hpL0 : pL z0 = u := by ext i; fin_cases i <;> rfl
            rw [hpL0, hΨ_zero u hu_ball, T.π_comp_Φ _ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr (by linarith))), dist_self]
            exact hεc0_pos
          · have hpL0 : pL z0 = u := by ext i; fin_cases i <;> rfl
            rw [hpL0] at hge
            have hEq : φ (whitneyInnerExt z0) = g u := by
              rw [whitneyInnerExt_core u, hg_eq u (by linarith) (by linarith)]
            rw [hEq]; exact hg_in_U₁ u (mem_closedBall_zero_iff.mpr (by linarith))
        obtain ⟨ρ4, hρ4_pos, hρ4_sub⟩ := Metric.isOpen_iff.mp
          (hopen_bij.inter (hopen_dist.inter hopen_U1)) z0 hz0_all
        refine ⟨ρ4 / 2, half_pos hρ4_pos, fun _ u' hu' v hv => ?_⟩
        let z := euc2ProdToEuc4 (u', v)
        have hz_ball : z ∈ Metric.ball z0 ρ4 := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsq : ‖z - z0‖ ^ 2 = ‖u' - u‖ ^ 2 + ‖v‖ ^ 2 := by
            have hz_i : z 0 = u' 0 ∧ z 1 = u' 1 ∧ z 2 = v 0 ∧ z 3 = v 1 := ⟨rfl, rfl, rfl, rfl⟩
            have hz0_i : z0 0 = u 0 ∧ z0 1 = u 1 ∧ z0 2 = 0 ∧ z0 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
              Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
              hz_i.1, hz_i.2.1, hz_i.2.2.1, hz_i.2.2.2,
              hz0_i.1, hz0_i.2.1, hz0_i.2.2.1, hz0_i.2.2.2, sub_zero]
            ring
          have h1 : ‖u' - u‖ < ρ4 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu'
          have h2 : ‖v‖ < ρ4 / 2 := hv
          have hlt : ‖z - z0‖ ^ 2 < ρ4 ^ 2 := by nlinarith [norm_nonneg (u' - u), norm_nonneg v]
          nlinarith [norm_nonneg (z - z0)]
        have hmem := hρ4_sub hz_ball
        have hpLz : pL z = u' := by ext i; fin_cases i <;> rfl
        have hTπΨ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T.π ∘ Ψ_amb) z :=
          (T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds hmem.1.1.2.1)).comp z
            (hΨ_sm.contDiffAt (hΩ₄_open.mem_nhds hmem.1.1.1)).contMDiffAt
        refine ⟨hmem.1.1.2.1, ?_,
          bijective_fderiv_chartAt_of_chart_d5d hTπΨ_at heu hmem.1.1.2.2 hmem.1.2,
          fun hge => (hmem.2.2 (by rwa [hpLz])).2⟩
        have hd := hmem.2.1.2; change dist (T.π (Ψ_amb z)) (g (pL z)) < ε_c0 at hd; rwa [hpLz] at hd
      · exact ⟨1, zero_lt_one, fun h => False.elim (hu h)⟩
    choose rad hrad_pos hrad_spec using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : Euc 2) (1018 / 1024)).elim_finite_subcover_image
      (fun u _ => Metric.isOpen_ball (x := u) (ε := rad u))
      (fun u hu => mem_iUnion₂.mpr ⟨u, hu, Metric.mem_ball_self (hrad_pos u)⟩)
    have hs_ne : hs_fin.toFinset.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov (Metric.mem_closedBall_self (by norm_num))) with ⟨c, hcs, _⟩
      exact ⟨c, hs_fin.mem_toFinset.mpr hcs⟩
    let ρ_min : ℝ := hs_fin.toFinset.inf' hs_ne rad
    have hρmin_pos : 0 < ρ_min := (Finset.lt_inf'_iff hs_ne).mpr fun c _ => hrad_pos c
    refine ⟨min (ρ_min / 2) (1 / 4), lt_min (half_pos hρmin_pos) (by norm_num), min_le_right _ _,
      fun u v hu hv => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov (mem_closedBall_zero_iff.mpr hu)) with ⟨c, hcs, huc⟩
    have hle : ρ_min ≤ rad c := Finset.inf'_le rad (hs_fin.mem_toFinset.mpr hcs)
    have hv_lt : ‖v‖ < rad c := by
      have : 2 * min (ρ_min / 2) (1 / 4) ≤ ρ_min := by linarith [min_le_left (ρ_min / 2) (1 / 4)]
      linarith
    exact hrad_spec c (mem_closedBall_zero_iff.mp (hs_sub hcs)) u huc v hv_lt
  obtain ⟨ε₀, hε0_pos, hε0_le, hε0_spec⟩ := hε0_ex
  -- Step 4: Smooth radial fiber ramp `ρ_fib` on `[1018/1024, 1020/1024]` and global `E_final : Euc4 → M`!
  let χ₄ : Euc 2 → ℝ := radialStep2D (1018 / 1024) (1020 / 1024)
  let ρ_fib : Euc 2 → ℝ := fun u => ε₀ + (1 - ε₀) * χ₄ u
  have hρfib_sm : ContDiff ℝ ∞ ρ_fib :=
    contDiff_const.add (contDiff_const.mul (contDiff_radialStep2D _ _))
  have hρfib_bounds : ∀ u : Euc 2, ε₀ ≤ ρ_fib u ∧ ρ_fib u ≤ 1 := fun u => by
    have hc := radialStep2D_mem_Icc (1018 / 1024) (1020 / 1024) u
    dsimp [ρ_fib, χ₄]; constructor <;> nlinarith
  have hρfib_lo : ∀ u : Euc 2, ‖u‖ ≤ 1018 / 1024 → ρ_fib u = ε₀ := fun u hu => by
    dsimp [ρ_fib, χ₄]; rw [radialStep2D_eq_zero (by norm_num) (by norm_num) hu]; ring
  have hρfib_hi : ∀ u : Euc 2, 1020 / 1024 ≤ ‖u‖ → ρ_fib u = 1 := fun u hu => by
    dsimp [ρ_fib, χ₄]; rw [radialStep2D_eq_one (by norm_num) (by norm_num) hu]; ring
  let qL : Euc4 → Euc 2 := fun z => radialBallSquash R₁ R_ext (pL z)
  let qR : Euc4 → Euc 2 := fun z => radialBallSquash (1 + 1 / 1024) (1 + 1 / 128) (pR z)
  have hqL_sm : ContDiff ℝ ∞ qL := (contDiff_radialBallSquash (by linarith) hR₁_ltR).comp pL.contDiff
  have hqR_sm : ContDiff ℝ ∞ qR :=
    (contDiff_radialBallSquash (by norm_num : (0 : ℝ) < 1 + 1 / 1024) (by norm_num)).comp pR.contDiff
  have hqL_lt : ∀ z : Euc4, ‖qL z‖ < R_ext := fun z =>
    mem_ball_zero_iff.mp (radialBallSquash_mem_ball (by linarith) hR₁_ltR (pL z))
  have hqR_lt : ∀ z : Euc4, ‖qR z‖ < 1 + 1 / 128 := fun z =>
    mem_ball_zero_iff.mp (radialBallSquash_mem_ball (by norm_num) (by norm_num) (pR z))
  let E_in : Euc4 → M := fun z => T.π (Ψ_amb (euc2ProdToEuc4 (qL z, ε₀ • qR z)))
  let E_out : Euc4 → M := fun z => φ (whitneyInnerExt (euc2ProdToEuc4 (qL z, ρ_fib (qL z) • qR z)))
  let E_final : Euc4 → M := fun z => if ‖qL z‖ < 1017 / 1024 then E_in z else E_out z
  -- Overlap agreement on `1016/1024 ≤ ‖qL z‖ ≤ 1018/1024`!
  have hoverlap : ∀ z : Euc4, 1016 / 1024 ≤ ‖qL z‖ → ‖qL z‖ ≤ 1018 / 1024 → E_in z = E_out z := fun z hlo hhi => by
    have hεqR : ‖ε₀ • qR z‖ < 2 * ε₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0_pos]
      have := hqR_lt z; nlinarith
    have hsp := hε0_spec (qL z) (ε₀ • qR z) hhi hεqR
    have hχ3 : χ₃ (qL z) = 1 := radialStep2D_eq_one (by norm_num) (by norm_num) hlo
    have hΨeq : Ψ_amb (euc2ProdToEuc4 (qL z, ε₀ • qR z)) =
        T.Φ (φ (whitneyInnerExt (euc2ProdToEuc4 (qL z, ε₀ • qR z)))) := by
      have hpL : pL (euc2ProdToEuc4 (qL z, ε₀ • qR z)) = qL z := by ext i; fin_cases i <;> rfl
      have hgt' : 63 / 64 < ‖qL z‖ := by linarith
      dsimp only [Ψ_amb]; rw [hpL]; simp only [hgt', ↓reduceIte, hχ3]; simp
    dsimp only [E_in, E_out]
    rw [hΨeq, T.π_comp_Φ _ (hsp.2.2.2 (by linarith)), hρfib_lo (qL z) hhi]
  have hE_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_final := by
    intro z
    by_cases hlt : ‖qL z‖ < 1018 / 1024
    · have hO : IsOpen {w : Euc4 | ‖qL w‖ < 1018 / 1024} :=
        isOpen_lt (continuous_norm.comp hqL_sm.continuous) continuous_const
      have hev : E_final =ᶠ[𝓝 z] E_in := by
        filter_upwards [hO.mem_nhds hlt] with w hw
        dsimp only [E_final]; split_ifs with h1
        · rfl
        · push Not at h1; exact (hoverlap w (by linarith) (le_of_lt hw)).symm
      have harg_sm : ContDiff ℝ ∞ (fun w : Euc4 => euc2ProdToEuc4 (qL w, ε₀ • qR w)) :=
        euc4ProdCLE_d5d.symm.contDiff.comp (hqL_sm.prodMk ((contDiff_const (c := ε₀)).smul hqR_sm))
      have harg_in_Ω : euc2ProdToEuc4 (qL z, ε₀ • qR z) ∈ Ω₄ := by
        refine ⟨?_, ?_⟩
        · show ‖pL _‖ < R_ext; rw [hpL_mk]; exact hqL_lt z
        · show ‖pR _‖ < 1 + 1 / 64; rw [hpR_mk]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0_pos]; nlinarith [hqR_lt z, norm_nonneg (qR z)]
      have hεqR : ‖ε₀ • qR z‖ < 2 * ε₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0_pos]; nlinarith [hqR_lt z]
      have hW := (hε0_spec (qL z) (ε₀ • qR z) (le_of_lt hlt) hεqR).1
      have hEin_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_in z :=
        (T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds hW)).comp z
          ((hΨ_sm.contDiffAt (hΩ₄_open.mem_nhds harg_in_Ω)).comp z harg_sm.contDiffAt).contMDiffAt
      exact hEin_at.congr_of_eventuallyEq hev
    · push Not at hlt
      have hO : IsOpen {w : Euc4 | 1017 / 1024 < ‖qL w‖} :=
        isOpen_lt continuous_const (continuous_norm.comp hqL_sm.continuous)
      have hzO : 1017 / 1024 < ‖qL z‖ := by linarith
      have hev : E_final =ᶠ[𝓝 z] E_out := by
        filter_upwards [hO.mem_nhds hzO] with w hw
        have hnot : ¬ (‖qL w‖ < 1017 / 1024) := not_lt.mpr (le_of_lt hw)
        simp only [E_final, hnot, ↓reduceIte]
      have harg_sm : ContDiff ℝ ∞ (fun w : Euc4 => whitneyInnerExt (euc2ProdToEuc4 (qL w, ρ_fib (qL w) • qR w))) :=
        contDiff_whitneyInnerExt.comp
          (euc4ProdCLE_d5d.symm.contDiff.comp (hqL_sm.prodMk ((hρfib_sm.comp hqL_sm).smul hqR_sm)))
      have hmem : whitneyInnerExt (euc2ProdToEuc4 (qL z, ρ_fib (qL z) • qR z)) ∈ whitneyModelOuterThickOpen := by
        refine whitneyInnerExt_mem_outerThickOpen_wide (by linarith) (by linarith [hqL_lt z]) ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hε0_pos (hρfib_bounds (qL z)).1)]
        have h1 := (hρfib_bounds (qL z)).2; have h2 := hqR_lt z; nlinarith [norm_nonneg (qR z)]
      have hEout_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_out z :=
        (hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hmem)).comp z
          harg_sm.contDiffAt.contMDiffAt
      exact hEout_at.congr_of_eventuallyEq hev
  -- Identity of `qL, qR` on an open neighborhood of `StandardHandle` (`‖pL z‖ < R₁ ∧ ‖pR z‖ < 1 + 1/1024`)!
  let O_std : Set Euc4 := {z : Euc4 | ‖pL z‖ < R₁ ∧ ‖pR z‖ < 1 + 1 / 1024}
  have hOstd_open : IsOpen O_std :=
    (isOpen_lt (continuous_norm.comp pL.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp pR.continuous) continuous_const)
  have hqL_id : ∀ z ∈ O_std, qL z = pL z := fun z hz =>
    radialBallSquash_eq_self (by linarith) hR₁_ltR (mem_closedBall_zero_iff.mpr hz.1.le)
  have hqR_id : ∀ z ∈ O_std, qR z = pR z := fun z hz =>
    radialBallSquash_eq_self (by norm_num) (by norm_num) (mem_closedBall_zero_iff.mpr hz.2.le)
  have hhandle_Ostd : ∀ q : StandardHandle, handleToEuc4 q ∈ O_std := fun q => by
    refine ⟨?_, ?_⟩
    · show ‖pL (handleToEuc4 q)‖ < R₁
      rw [show pL (handleToEuc4 q) = q.1.1 from hpL_mk q.1.1 q.2.1]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp q.1.2) hR₁_gt1
    · show ‖pR (handleToEuc4 q)‖ < 1 + 1 / 1024
      rw [show pR (handleToEuc4 q) = q.2.1 from hpR_mk q.1.1 q.2.1]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp q.2.2) (by norm_num)
  -- Bijective `fderiv` of `chartAt ∘ E_final` at EVERY `q : StandardHandle`!
  have hE_bij : ∀ q : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (E_final (handleToEuc4 q)) ∘ E_final) (handleToEuc4 q)) := by
    intro q
    set z := handleToEuc4 q
    have hzO : z ∈ O_std := hhandle_Ostd q
    have hpLz : pL z = q.1.1 := by ext i; fin_cases i <;> rfl
    have hpRz : pR z = q.2.1 := by ext i; fin_cases i <;> rfl
    by_cases hlt : ‖q.1.1‖ < 1018 / 1024
    · -- In the inner region `‖pL w‖ < 1018/1024`: `E_final w = (T.π ∘ Ψ_amb) (S_ε w)` near `z`!
      let S_ε : Euc4 →L[ℝ] Euc4 :=
        euc4ProdCLE_d5d.symm.toContinuousLinearMap.comp (pL.prod (ε₀ • pR))
      have hSε_bij : Function.Bijective S_ε := by
        let Sinv : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (pL w, ε₀⁻¹ • pR w)
        refine ⟨Function.LeftInverse.injective (g := Sinv) fun w => ?_,
          Function.RightInverse.surjective (g := Sinv) fun w => ?_⟩
        · change euc2ProdToEuc4 (pL (euc2ProdToEuc4 (pL w, ε₀ • pR w)),
            ε₀⁻¹ • pR (euc2ProdToEuc4 (pL w, ε₀ • pR w))) = w
          rw [hpL_mk, hpR_mk, smul_smul, inv_mul_cancel₀ hε0_pos.ne', one_smul, hpLR_eta]
        · change euc2ProdToEuc4 (pL (euc2ProdToEuc4 (pL w, ε₀⁻¹ • pR w)),
            ε₀ • pR (euc2ProdToEuc4 (pL w, ε₀⁻¹ • pR w))) = w
          rw [hpL_mk, hpR_mk, smul_smul, mul_inv_cancel₀ hε0_pos.ne', one_smul, hpLR_eta]
      let O_loc : Set Euc4 := O_std ∩ {w | ‖pL w‖ < 1018 / 1024}
      have hOloc_open : IsOpen O_loc := hOstd_open.inter (isOpen_lt (continuous_norm.comp pL.continuous) continuous_const)
      have hz_loc : z ∈ O_loc := ⟨hzO, by show ‖pL z‖ < 1018 / 1024; rwa [hpLz]⟩
      have hev : E_final =ᶠ[𝓝 z] fun w => (T.π ∘ Ψ_amb) (S_ε w) := by
        filter_upwards [hOloc_open.mem_nhds hz_loc] with w hw
        have h1 : qL w = pL w := hqL_id w hw.1
        have h2 : qR w = pR w := hqR_id w hw.1
        have hltw : ‖qL w‖ < 1018 / 1024 := by rw [h1]; exact hw.2
        have hEq : E_final w = E_in w := by
          dsimp only [E_final]; split_ifs with h
          · rfl
          · push Not at h; exact (hoverlap w (by linarith) (le_of_lt hltw)).symm
        rw [hEq]; dsimp only [E_in, S_ε]; rw [h1, h2]; rfl
      have hval_eq : E_final z = (T.π ∘ Ψ_amb) (S_ε z) := hev.self_of_nhds
      have hεv : ‖ε₀ • q.2.1‖ < 2 * ε₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0_pos]
        have := mem_closedBall_zero_iff.mp q.2.2; nlinarith
      have hsp := hε0_spec q.1.1 (ε₀ • q.2.1) (le_of_lt hlt) hεv
      have hSz_eq : S_ε z = euc2ProdToEuc4 (q.1.1, ε₀ • q.2.1) := by
        change euc2ProdToEuc4 (pL z, ε₀ • pR z) = _
        rw [hpLz, hpRz]
      have hT_at : ContDiffAt ℝ ∞ (chartAt Euc4 (E_final z) ∘ (T.π ∘ Ψ_amb)) (S_ε z) := by
        rw [hval_eq]
        have hSz_Ω : S_ε z ∈ Ω₄ := by
          rw [hSz_eq]
          have hL0 : pL (euc2ProdToEuc4 (q.1.1, ε₀ • q.2.1)) = q.1.1 := by ext i; fin_cases i <;> rfl
          have hR0 : pR (euc2ProdToEuc4 (q.1.1, ε₀ • q.2.1)) = ε₀ • q.2.1 := by ext i; fin_cases i <;> rfl
          refine ⟨?_, ?_⟩
          · show ‖pL _‖ < R_ext; rw [hL0]; linarith
          · show ‖pR _‖ < 1 + 1 / 64; rw [hR0]; linarith
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T.π ∘ Ψ_amb) (S_ε z) :=
          (T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds (hSz_eq.symm ▸ hsp.1))).comp (S_ε z)
            (hΨ_sm.contDiffAt (hΩ₄_open.mem_nhds hSz_Ω)).contMDiffAt
        exact contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (S_ε z) hmd)
      have hev_ch : (chartAt Euc4 (E_final z) ∘ E_final) =ᶠ[𝓝 z]
          (chartAt Euc4 (E_final z) ∘ (T.π ∘ Ψ_amb)) ∘ S_ε :=
        hev.mono fun w hw => congrArg (chartAt Euc4 (E_final z)) hw
      rw [hev_ch.fderiv_eq,
        ((hT_at.differentiableAt (by simp)).hasFDerivAt.comp z S_ε.hasFDerivAt).fderiv]
      have hbij_T : Function.Bijective (fderiv ℝ (chartAt Euc4 (E_final z) ∘ (T.π ∘ Ψ_amb)) (S_ε z)) := by
        rw [hval_eq, hSz_eq]; exact hsp.2.2.1
      exact hbij_T.comp hSε_bij
    · -- In the outer region `1018/1024 ≤ ‖q.1.1‖`: `E_final w = φ (whitneyInnerExt (Ramp w))` near `z`!
      push Not at hlt
      let Ramp : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (pL w, ρ_fib (pL w) • pR w)
      have hRamp_sm : ContDiff ℝ ∞ Ramp :=
        euc4ProdCLE_d5d.symm.contDiff.comp (pL.contDiff.prodMk ((hρfib_sm.comp pL.contDiff).smul pR.contDiff))
      have hRamp_bij : Function.Bijective (fderiv ℝ Ramp z) := by
        -- Compute explicit block lower-triangular derivative of `Ramp` at `z`!
        let L_ramp : Euc4 →L[ℝ] Euc4 :=
          euc4ProdCLE_d5d.symm.toContinuousLinearMap.comp
            (pL.prod ((fderiv ℝ (fun w : Euc4 => ρ_fib (pL w)) z).smulRight (pR z) +
              (ρ_fib (pL z)) • pR))
        have hfd : HasFDerivAt Ramp L_ramp z := by
          have h1 : HasFDerivAt (fun w : Euc4 => ρ_fib (pL w) • pR w)
              ((fderiv ℝ (fun w : Euc4 => ρ_fib (pL w)) z).smulRight (pR z) + (ρ_fib (pL z)) • pR) z := by
            have hsm := ((hρfib_sm.comp pL.contDiff).differentiable (by simp) z).hasFDerivAt.smul (pR.hasFDerivAt (x := z))
            exact hsm.congr_fderiv (by
              apply ContinuousLinearMap.ext; intro η
              change ρ_fib (pL z) • pR η + (fderiv ℝ (fun w : Euc4 => ρ_fib (pL w)) z η) • pR z =
                (fderiv ℝ (fun w : Euc4 => ρ_fib (pL w)) z η) • pR z + ρ_fib (pL z) • pR η
              exact add_comm _ _)
          exact euc4ProdCLE_d5d.symm.hasFDerivAt.comp z (pL.hasFDerivAt.prodMk h1)
        rw [hfd.fderiv]
        have hinj : Function.Injective L_ramp := by
          intro a b hEq
          have h0 : L_ramp (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hEq
          have hp := congrArg euc4ProdCLE_d5d h0
          simp only [L_ramp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply, map_zero, ContinuousLinearMap.prod_apply,
            Prod.mk_eq_zero] at hp
          have haL : pL (a - b) = 0 := hp.1
          -- `fderiv (ρ_fib ∘ pL) z (a - b) = fderiv ρ_fib (pL z) (pL (a - b)) = 0`!
          have hdf_zero : fderiv ℝ (fun w : Euc4 => ρ_fib (pL w)) z (a - b) = 0 := by
            change fderiv ℝ (ρ_fib ∘ pL) z (a - b) = 0
            rw [((hρfib_sm.differentiable (by simp) (pL z)).hasFDerivAt.comp z pL.hasFDerivAt).fderiv,
              ContinuousLinearMap.comp_apply, haL, map_zero]
          have hp2 := hp.2
          change (fderiv ℝ (fun w : Euc4 => ρ_fib (pL w)) z (a - b)) • pR z + ρ_fib (pL z) • pR (a - b) = 0 at hp2
          rw [hdf_zero, zero_smul, zero_add] at hp2
          have hρ_pos : 0 < ρ_fib (pL z) := lt_of_lt_of_le hε0_pos (hρfib_bounds (pL z)).1
          have haR : pR (a - b) = 0 := (smul_eq_zero.mp hp2).resolve_left hρ_pos.ne'
          exact sub_eq_zero.mp (by
            ext i; fin_cases i
            · exact congrArg (fun x : Euc 2 => x 0) haL
            · exact congrArg (fun x : Euc 2 => x 1) haL
            · exact congrArg (fun x : Euc 2 => x 0) haR
            · exact congrArg (fun x : Euc 2 => x 1) haR)
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let O_loc : Set Euc4 := O_std ∩ {w | 1017 / 1024 < ‖pL w‖}
      have hOloc_open : IsOpen O_loc := hOstd_open.inter (isOpen_lt continuous_const (continuous_norm.comp pL.continuous))
      have hz_loc : z ∈ O_loc := ⟨hzO, by show 1017 / 1024 < ‖pL z‖; rw [hpLz]; linarith⟩
      have hev : E_final =ᶠ[𝓝 z] fun w => φ (whitneyInnerExt (Ramp w)) := by
        filter_upwards [hOloc_open.mem_nhds hz_loc] with w hw
        have h1 : qL w = pL w := hqL_id w hw.1
        have h2 : qR w = pR w := hqR_id w hw.1
        have hnot : ¬ (‖pL w‖ < 1017 / 1024) := not_lt.mpr (le_of_lt hw.2)
        dsimp only [E_final, E_out, Ramp]
        rw [h1, h2]; simp only [hnot, ↓reduceIte]
      have hval_eq : E_final z = φ (whitneyInnerExt (Ramp z)) := hev.self_of_nhds
      have hmem_thick : whitneyInnerExt (Ramp z) ∈ whitneyModelOuterThickOpen := by
        dsimp only [Ramp]; rw [hpLz, hpRz]
        refine whitneyInnerExt_mem_outerThickOpen (by linarith) (by linarith [mem_closedBall_zero_iff.mp q.1.2]) ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hε0_pos (hρfib_bounds q.1.1).1)]
        have h1 := (hρfib_bounds q.1.1).2; have h2 := mem_closedBall_zero_iff.mp q.2.2; nlinarith [norm_nonneg q.2.1]
      have hφ_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (E_final z) ∘ φ) (whitneyInnerExt (Ramp z)) := by
        rw [hval_eq]
        exact contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hmem_thick)))
      have hev_ch : (chartAt Euc4 (E_final z) ∘ E_final) =ᶠ[𝓝 z]
          (chartAt Euc4 (E_final z) ∘ φ) ∘ (whitneyInnerExt ∘ Ramp) :=
        hev.mono fun w hw => congrArg (chartAt Euc4 (E_final z)) hw
      have hcomp1 : HasFDerivAt (whitneyInnerExt ∘ Ramp)
          ((fderiv ℝ whitneyInnerExt (Ramp z)).comp (fderiv ℝ Ramp z)) z :=
        (contDiff_whitneyInnerExt.differentiable (by simp) (Ramp z)).hasFDerivAt.comp z
          (hRamp_sm.differentiable (by simp) z).hasFDerivAt
      have hcomp2 : HasFDerivAt ((chartAt Euc4 (E_final z) ∘ φ) ∘ (whitneyInnerExt ∘ Ramp))
          ((fderiv ℝ (chartAt Euc4 (E_final z) ∘ φ) (whitneyInnerExt (Ramp z))).comp
            ((fderiv ℝ whitneyInnerExt (Ramp z)).comp (fderiv ℝ Ramp z))) z :=
        (hφ_cd.differentiableAt (by simp)).hasFDerivAt.comp z hcomp1
      rw [hev_ch.fderiv_eq, hcomp2.fderiv]
      have hφ_bij_z : Function.Bijective (fderiv ℝ (chartAt Euc4 (E_final z) ∘ φ) (whitneyInnerExt (Ramp z))) := by
        rw [hval_eq]; exact hφ_bij (whitneyInnerExt (Ramp z)) hmem_thick
      exact hφ_bij_z.comp ((bijective_fderiv_whitneyInnerExt (Ramp z)).comp hRamp_bij)
  -- Boundary agreement, core agreement, obstacle avoidance, and control diameter!
  have hE_core : ∀ u : Euc 2, ‖u‖ ≤ R₁ → E_final (euc2ProdToEuc4 (u, 0)) = g u := fun u hu => by
    have hqL : qL (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
      dsimp only [qL]; rw [hpL_mk]
      exact radialBallSquash_eq_self (by linarith) hR₁_ltR (mem_closedBall_zero_iff.mpr hu)
    have hqR : qR (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by
      dsimp only [qR]; rw [hpR_mk]
      exact radialBallSquash_eq_self (r₁ := 1 + 1 / 1024) (r₂ := 1 + 1 / 128) (by norm_num) (by norm_num)
        (by simp; norm_num)
    dsimp only [E_final, E_in, E_out]; rw [hqL, hqR, smul_zero, smul_zero]
    split_ifs with hlt
    · rw [hΨ_zero u (mem_ball_zero_iff.mpr (by linarith)),
        T.π_comp_Φ _ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr (by linarith)))]
    · push Not at hlt
      rw [whitneyInnerExt_core u, hg_eq u (by linarith) (by linarith)]
  have hE_outer : ∀ q : StandardHandle, 1017 / 1024 ≤ ‖(q.1 : Euc 2)‖ →
      E_final (handleToEuc4 q) = φ (whitneyInnerExt (euc2ProdToEuc4 (q.1.1, ρ_fib q.1.1 • q.2.1))) := fun q hge => by
    have h1 : qL (handleToEuc4 q) = q.1.1 := (hqL_id _ (hhandle_Ostd q)).trans (hpL_mk q.1.1 q.2.1)
    have h2 : qR (handleToEuc4 q) = q.2.1 := (hqR_id _ (hhandle_Ostd q)).trans (hpR_mk q.1.1 q.2.1)
    have hnot : ¬ (‖(q.1 : Euc 2)‖ < 1017 / 1024) := not_lt.mpr hge
    dsimp only [E_final, E_out]; rw [h1, h2]; simp only [hnot, ↓reduceIte]
  have hE_inner_avoid : ∀ q : StandardHandle, ‖(q.1 : Euc 2)‖ ≤ 1017 / 1024 →
      E_final (handleToEuc4 q) ∉ K_tot ∧ dist (E_final (handleToEuc4 q)) (g q.1.1) < ε_c0 := fun q hle => by
    have h1 : qL (handleToEuc4 q) = q.1.1 := (hqL_id _ (hhandle_Ostd q)).trans (hpL_mk q.1.1 q.2.1)
    have h2 : qR (handleToEuc4 q) = q.2.1 := (hqR_id _ (hhandle_Ostd q)).trans (hpR_mk q.1.1 q.2.1)
    have hEq : E_final (handleToEuc4 q) = T.π (Ψ_amb (euc2ProdToEuc4 (q.1.1, ε₀ • q.2.1))) := by
      by_cases hlt : ‖q.1.1‖ < 1017 / 1024
      · dsimp only [E_final, E_in]; rw [h1, h2]; simp only [hlt, ↓reduceIte]
      · push Not at hlt
        have heq1 := hoverlap (handleToEuc4 q) (by rw [h1]; linarith) (by rw [h1]; linarith)
        have hnot : ¬ (‖qL (handleToEuc4 q)‖ < 1017 / 1024) := by rw [h1]; exact not_lt.mpr hlt
        dsimp only [E_final]; simp only [hnot, ↓reduceIte]; rw [← heq1]
        dsimp only [E_in]; rw [h1, h2]
    rw [hEq]
    have hεv : ‖ε₀ • q.2.1‖ < 2 * ε₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0_pos]
      have := mem_closedBall_zero_iff.mp q.2.2; nlinarith
    have hd := (hε0_spec q.1.1 (ε₀ • q.2.1) (by linarith) hεv).2.1
    exact ⟨hεc0_avoid q.1.1 (by linarith) hd, hd⟩
  have hE_bdy : ∀ q : attachingRegion, E_final (handleToEuc4 q.1) = b.map q := fun q => by
    have hnorm1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hE_outer q.1 (by linarith), hρfib_hi q.1.1 (by linarith), one_smul, hb_eq q]
    exact congrArg φ (whitneyInnerExt_handle q.1)
  have hE_disjK : Disjoint (E_final '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K_W := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨q, _, rfl⟩, rfl⟩ hK
    by_cases hle : ‖(q.1 : Euc 2)‖ ≤ 1017 / 1024
    · exact (hE_inner_avoid q hle).1 (hKW_sub hK)
    · push Not at hle
      by_cases h1 : ‖(q.1 : Euc 2)‖ = 1
      · have hq_att : q ∈ attachingRegion := mem_sphere_zero_iff_norm.mpr h1
        have hb := hE_bdy ⟨q, hq_att⟩
        rw [hb] at hK
        exact Set.disjoint_left.mp b.disjoint_obstacle ⟨⟨q, hq_att⟩, rfl⟩ hK
      · have hlt1 : ‖(q.1 : Euc 2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.2) h1
        rw [hE_outer q hle.le] at hK
        refine hφ_int_disj_KW q.1.1 (ρ_fib q.1.1 • q.2.1) (by linarith) hlt1 ?_ hK
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hε0_pos (hρfib_bounds q.1.1).1)]
        have h1' := (hρfib_bounds q.1.1).2; have h2' := mem_closedBall_zero_iff.mp q.2.2; nlinarith [norm_nonneg q.2.1]
  -- Package genuine `CInfFramedDisc b` via `cinfFramedDisc_of_bijective_normalExp_manifold`!
  let D : CInfFramedDisc b :=
    cinfFramedDisc_of_bijective_normalExp_manifold b (R := 2) (by norm_num) (by norm_num)
      E_final hE_md.contMDiffOn hE_bdy hE_disjK fun q =>
        ⟨chartAt Euc4 (E_final (handleToEuc4 q)),
         IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _,
         mem_chart_source Euc4 _, hE_bij q⟩
  -- Control diameter `< δ_det` (2-step chain: inner `< δ_half`, outer `< chainControlRadius δ_det 4 ≤ δ_half`, sharing `g (1017/1024, 0)`)!
  have hD_small : HasControlDiameter r δ_det (Set.range D.framing) := by
    let u_star : Euc 2 := WithLp.toLp 2 ![1017 / 1024, 0]
    have hu_star_norm : ‖u_star‖ = 1017 / 1024 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [u_star]
      rw [Real.sqrt_sq (by norm_num)]
    let p_star : M := g u_star
    have hp_in : ∃ u ∈ ClosedD2, dist p_star (g u) < ε_c0 :=
      ⟨u_star, mem_closedBall_zero_iff.mpr (by rw [hu_star_norm]; norm_num), by rw [dist_self]; exact hεc0_pos⟩
    have hp_out : p_star ∈ φ '' whitneyModelOuterThickOpen := by
      refine ⟨whitneyInnerCoreEuc4 u_star,
        whitneyInnerCoreEuc4_mem_outerThickOpen (by rw [hu_star_norm]; norm_num) (by rw [hu_star_norm]; norm_num),
        (hg_eq u_star (by rw [hu_star_norm]; norm_num) (by rw [hu_star_norm]; linarith)).symm⟩
    have h4_le_2 : ∀ x : HalfLine, chainControlRadius δ_det 4 (by omega) x ≤ δ_half x := fun x =>
      chainControlRadius_antitone_N δ_det (N₁ := 2) (N₂ := 4) (by omega) (by omega) (by omega) x
    have hhalf_lt : ∀ x : HalfLine, δ_half x < δ_det x := fun x => by
      have h1 := chainControlRadius_le δ_det (N := 2) (by omega) x
      have hpos := δ_det.pos x; dsimp only [δ_half]; linarith
    have htwo : ∀ {x z y : HalfLine}, dist x z < δ_half x → dist z y < δ_half z → dist x y < δ_det x := by
      intro x z y hxz hzy
      have hnear : δ_half z ≤ (3 / 2 : ℝ) * δ_half x :=
        chainControlRadius_near_le δ_det (N := 2) (by omega)
          (by dsimp only [δ_half] at hxz ⊢; have hpos0 := (chainControlRadius δ_det 2 (by omega)).pos x; push_cast; linarith)
      have hmul : (2 * (2 : ℝ)) * δ_half x < δ_det x := chainControlRadius_mul_lt δ_det (N := 2) (by omega) x
      have hpos := δ_half.pos x
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ < δ_half x + δ_half z := add_lt_add hxz hzy
        _ ≤ δ_half x + (3 / 2 : ℝ) * δ_half x := by linarith
        _ < δ_det x := by linarith
    have hmem_out : ∀ q : StandardHandle, 1017 / 1024 ≤ ‖(q.1 : Euc 2)‖ →
        E_final (handleToEuc4 q) ∈ φ '' whitneyModelOuterThickOpen := fun q hge => by
      rw [hE_outer q hge]
      refine ⟨whitneyInnerExt (euc2ProdToEuc4 (q.1.1, ρ_fib q.1.1 • q.2.1)), ?_, rfl⟩
      refine whitneyInnerExt_mem_outerThickOpen (by linarith) (by linarith [mem_closedBall_zero_iff.mp q.1.2]) ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hε0_pos (hρfib_bounds q.1.1).1)]
      have h1 := (hρfib_bounds q.1.1).2; have h2 := mem_closedBall_zero_iff.mp q.2.2; nlinarith [norm_nonneg q.2.1]
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩
    change dist (r (E_final (handleToEuc4 q₁))) (r (E_final (handleToEuc4 q₂))) < δ_det (r (E_final (handleToEuc4 q₁)))
    by_cases h1 : ‖(q₁.1 : Euc 2)‖ ≤ 1017 / 1024
    · have hm1 : ∃ u ∈ ClosedD2, dist (E_final (handleToEuc4 q₁)) (g u) < ε_c0 :=
        ⟨q₁.1.1, q₁.1.2, (hE_inner_avoid q₁ h1).2⟩
      by_cases h2 : ‖(q₂.1 : Euc 2)‖ ≤ 1017 / 1024
      · exact lt_trans (hεc0_ctrl _ hm1 _ ⟨q₂.1.1, q₂.1.2, (hE_inner_avoid q₂ h2).2⟩) (hhalf_lt _)
      · push Not at h2
        exact htwo (hεc0_ctrl _ hm1 _ hp_in)
          (lt_of_lt_of_le (hφ_small _ hp_out _ (hmem_out q₂ h2.le)) (h4_le_2 _))
    · push Not at h1
      have hm1 := hmem_out q₁ h1.le
      by_cases h2 : ‖(q₂.1 : Euc 2)‖ ≤ 1017 / 1024
      · exact htwo (lt_of_lt_of_le (hφ_small _ hm1 _ hp_out) (h4_le_2 _))
          (hεc0_ctrl _ hp_in _ ⟨q₂.1.1, q₂.1.2, (hE_inner_avoid q₂ h2).2⟩)
      · push Not at h2
        exact lt_trans (lt_of_lt_of_le (hφ_small _ hm1 _ (hmem_out q₂ h2.le)) (h4_le_2 _)) (hhalf_lt _)
  -- Note `D.extMap = E_final ∘ radialHandleSquash 2`, which agrees with `E_final` on `‖z‖² ≤ 2`
  -- Wait: at `‖u‖ = 1, ‖v‖ = 1`, `‖handleToEuc4 q‖² = 2` is on the boundary of `{‖z‖² ≤ 2}`!
  -- So instead of `radialHandleSquash 2`, construct `D` DIRECTLY with `extMap := E_final`!!
  let D_direct : CInfFramedDisc b :=
    { framing := D.framing
      agrees_boundary := D.agrees_boundary
      disjoint_K := D.disjoint_K
      locally_injective := D.locally_injective
      extMap := E_final
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  refine ⟨D_direct, fun u => hE_core u.1 (le_trans (mem_closedBall_zero_iff.mp u.2) hR₁_gt1.le),
    ⟨R₁, hR₁_gt1, fun u hu => hE_core u hu⟩, hD_small, hE_bij,
    fun q hle => (hE_inner_avoid q hle).1,
    fun q hge => ⟨ρ_fib q.1.1, lt_of_lt_of_le hε0_pos (hρfib_bounds q.1.1).1,
      (hρfib_bounds q.1.1).2, hE_outer q hge⟩,
    fun q hge => by
      change E_final (handleToEuc4 q) = φ (whitneyInnerParam q)
      rw [hE_outer q (by linarith), hρfib_hi q.1.1 hge, one_smul]
      exact congrArg φ (whitneyInnerExt_handle q)⟩

end Part2EFramedInnerWhitneyDisc

end Poincare4DModern.Outer
