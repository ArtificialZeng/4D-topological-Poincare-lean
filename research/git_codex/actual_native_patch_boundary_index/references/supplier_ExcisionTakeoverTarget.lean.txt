import RectangleRadialTarget
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Homeomorph.Lemmas
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.RectangleExcisionTakeover
open RectangleRadialExcision ActualIntegerFramingObstruction

def ScalarInput (τ : ℝ) : Prop :=
  (∀ z : Circle, 0 < gauge τ z) ∧ Continuous (radius τ) ∧
  (∀ (z : Circle) (s : ℝ), 0 ≤ s →
    (center τ+(s:ℂ)*(z:ℂ) ∈ rectangle ↔ s*gauge τ z ≤ 1))

def scalarToFullTarget : Prop :=
  (∀ τ : ℝ, 0<τ → τ<1 → ScalarInput τ) → rectangleRadialExcisionTarget

#print axioms scalarToFullTarget
end Poincare4D.RectangleExcisionTakeover
