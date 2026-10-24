import SupportedTranslationMain
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualCompactSupportedAvoidance
open Set Metric
open ActualSupportedTranslation

/-- Ordinary compact/closed geometry implies a uniform shell separation. -/
def compactShellTarget : Prop :=
  ∀ (V : Type u) [MetricSpace V] (A B U : Set V),
    IsCompact A → IsClosed B → IsOpen U → A ∩ B ⊆ U →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, x ∉ U → ∀ y ∈ B, δ ≤ dist x y

/-- No successful cutoff, homeomorphism, numerical separation or avoidance
premise. The original intersections must lie in the chosen OPEN core ball. -/
def compactAvoidanceTarget : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V], Module.finrank ℝ V = 4 →
    ∀ (ι κ : Type v) [Finite ι] [Finite κ]
      (a : ι → ℝ → V) (I : ι → Set ℝ) (b : κ → ℝ × ℝ → V) (J : κ → Set (ℝ × ℝ))
      (c : V) (r R ε : ℝ), 0 < r → r < R → 0 < ε →
      (∀ i, IsCompact (I i)) → (∀ j, IsCompact (J j)) →
      (∀ i, DifferentiableOn ℝ (a i) (I i)) → (∀ j, DifferentiableOn ℝ (b j) (J j)) →
      (⋃ i, a i '' I i) ∩ (⋃ j, b j '' J j) ⊆ ball c r →
      ∃ (ρ : V → ℝ) (v : V) (h : V ≃ₜ V),
        Cutoff ρ (closedBall c r) (ball c R) ∧ ‖v‖ < ε ∧
        Move ρ (closedBall c r) (ball c R) v h ∧
        ∀ i j, Disjoint ((fun s => h (a i s)) '' I i) (b j '' J j)
end Poincare4D.ActualCompactSupportedAvoidance
