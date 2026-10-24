import NegativeNativeMain
import NegativeCorner
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # CL-RESUME-C3-SMOOTH-CREASE: frozen target

This is an explicit smoothing of the already proved ORIGINAL negative C3 producer. It is derived here, not quoted from
Freedman 1982 (finite-stage context, printed pp. 385 and 388).

1. **`smoothCrease ε q = q · smoothTransition ((q + ε)/(2ε))`.**
   - It is `C^∞`.
   - It equals `0` for `q ≤ -ε` and `q` for `ε ≤ q`, hence `max q 0` whenever `ε ≤ |q|`.
   - It satisfies `|smoothCrease| ≤ |q|` and `|q - smoothCrease| ≤ |q|`.
   - It is witnessed on both sides at `ε = 1/1024`.
   - No monotonicity or derivative bound is claimed; it may be negative for negative `q`.
2. **`creaseMap β`.**
   - With `β = max · 0` it equals root's ORIGINAL `negativePhysical` at EVERY `x`.
   - With `β = smoothCrease ε` it equals it wherever `ε ≤ |x.2 - 1/8|`, and it is `C^∞` as a real map `ℝ × ℝ → ℂ × ℂ`.

NOT claimed: preservation of time ends, seams or the global C3; ambient isotopy; a full immersion; Whitney/DET; the
original theorem. Root owns the injective derivative and the port containment. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3SmoothCrease
open Set Metric Topology
open scoped ContDiff
open ActualC3NegativeNativeReadout (negativePhysical)

/-- The explicit smooth crease. -/
def smoothCrease (eps q : ℝ) : ℝ := q * Real.smoothTransition ((q + eps) / (2 * eps))

/-- The crease map for an arbitrary radial profile `β`. -/
def creaseMap (β : ℝ → ℝ) (x : ℝ × ℝ) : ℂ × ℂ :=
  let a : ℝ := (1 - x.1) / 8
  let q := x.2 - 1/8
  let δ := q - β q
  let u : ℂ := Circle.exp (3 * Real.pi / 2 + δ)
  (a • u, (a + (1 + x.1) * β q) • u)

/-- **Frozen target (1): the smooth crease.** -/
def smoothCreaseTarget : Prop :=
  (∀ eps : ℝ, 0 < eps →
    ContDiff ℝ ∞ (smoothCrease eps) ∧
    (∀ q, q ≤ -eps → smoothCrease eps q = 0) ∧
    (∀ q, eps ≤ q → smoothCrease eps q = q) ∧
    (∀ q, eps ≤ |q| → smoothCrease eps q = max q 0) ∧
    (∀ q, |smoothCrease eps q| ≤ |q|) ∧
    (∀ q, |q - smoothCrease eps q| ≤ |q|)) ∧
  (0 : ℝ) < 1/1024 ∧ smoothCrease (1/1024) (-(1/512)) = 0 ∧ smoothCrease (1/1024) (1/512) = 1/512

/-- **Frozen target (2): agreement with the ORIGINAL negative readout, and smoothness.** -/
def creaseAgreementTarget : Prop :=
  (∀ x : ℝ × ℝ, creaseMap (fun q => max q 0) x = negativePhysical x) ∧
  (∀ eps : ℝ, 0 < eps → ∀ x : ℝ × ℝ, eps ≤ |x.2 - 1/8| → creaseMap (smoothCrease eps) x = negativePhysical x) ∧
  (∀ eps : ℝ, 0 < eps → ContDiff ℝ ∞ (creaseMap (smoothCrease eps)))

/-- **The frozen full target.** -/
def smoothCreaseFullTarget : Prop := smoothCreaseTarget ∧ creaseAgreementTarget

theorem smoothCreaseFullExactRaw (h : smoothCreaseFullTarget) : smoothCreaseFullTarget := h

end Poincare4D.ActualC3SmoothCrease
#print axioms Poincare4D.ActualC3SmoothCrease.smoothCreaseFullTarget
