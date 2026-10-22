import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Basic
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualFiniteRoundRoomTransport
abbrev Diff := ℂ ≃ₘ[ℝ] ℂ

def finiteRoundRoomTransportTarget : Prop :=
  ∀ (m : ℕ) (R amax : ℝ), 0 < R → 0 < amax →
  ∀ (p q : Fin m → ℂ), Function.Injective p → Function.Injective q →
  (∀ i, p i ∈ Metric.ball 0 R) → (∀ i, q i ∈ Metric.ball 0 R) →
  ∃ (a : ℝ) (f : ℂ ≃ₘ[ℝ] ℂ) (J : Set ℂ),
    0 < a ∧ a < amax ∧ IsCompact J ∧ J ⊆ Metric.ball 0 R ∧
    Set.EqOn f id Jᶜ ∧ Set.EqOn f.symm id Jᶜ ∧
    (∀ i u, ‖u‖ ≤ a → f (p i + u) = q i + u) ∧
    (∀ i, Metric.closedBall (p i) a ⊆ Metric.ball 0 R) ∧
    (∀ i, Metric.closedBall (q i) a ⊆ Metric.ball 0 R) ∧
    Pairwise (fun i j => Disjoint (Metric.closedBall (p i) a) (Metric.closedBall (p j) a)) ∧
    Pairwise (fun i j => Disjoint (Metric.closedBall (q i) a) (Metric.closedBall (q j) a))
end Poincare4D.ActualFiniteRoundRoomTransport
