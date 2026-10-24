import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualSupportedTranslation
open Set Metric Function
open scoped ContDiff

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ordinary cutoff data, not an inverse or avoidance hypothesis. -/
def Cutoff (ρ : V → ℝ) (K W : Set V) : Prop :=
  ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ x, ρ x ∈ Icc (0:ℝ) 1) ∧
  EqOn ρ (fun _ => 1) K ∧ tsupport ρ ⊆ W

def push (ρ : V → ℝ) (v : V) (x : V) : V := x + ρ x • v

/-- The actual map, its support and both displacement bounds. -/
def Move (ρ : V → ℝ) (K W : Set V) (v : V) (h : V ≃ₜ V) : Prop :=
  (∀ x, h x = push ρ v x) ∧ ContDiff ℝ ∞ (h : V → V) ∧
  EqOn h (fun x => x + v) K ∧ EqOn h id Wᶜ ∧
  HasCompactSupport (fun x => h x - x) ∧
  (∀ x, dist (h x) x ≤ ‖v‖) ∧ (∀ x, dist (h.symm x) x ≤ ‖v‖)

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def supportedTranslationTarget : Prop :=
  (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : V → ℝ) (K W : Set V), Cutoff ρ K W →
      ∃ η : ℝ, 0 < η ∧ ∀ v : V, ‖v‖ < η → ∃ h : V ≃ₜ V, Move ρ K W v h) ∧
  (∀ (c : E4) (r R : ℝ), 0 < r → r < R →
    ∃ ρ : E4 → ℝ, Cutoff ρ (closedBall c r) (ball c R) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ v : E4, ‖v‖ < η →
        ∃ h : E4 ≃ₜ E4, Move ρ (closedBall c r) (ball c R) v h)

/-- Genuine simultaneous supported avoidance; shell separation is a geometric
input that must later be supplied on the actual Stage. No successful move input. -/
def supportedAvoidanceTarget : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V],
    Module.finrank ℝ V = 4 → ∀ (ι κ : Type v) [Countable ι] [Countable κ]
      (a : ι → ℝ → V) (I : ι → Set ℝ) (b : κ → ℝ × ℝ → V) (J : κ → Set (ℝ × ℝ))
      (ρ : V → ℝ) (K W : Set V) (δ ε : ℝ),
      (∀ i, DifferentiableOn ℝ (a i) (I i)) → (∀ j, DifferentiableOn ℝ (b j) (J j)) →
      Cutoff ρ K W → 0 < δ → 0 < ε →
      (∀ i s, s ∈ I i → a i s ∉ K → ∀ j t, t ∈ J j → δ ≤ dist (a i s) (b j t)) →
      ∃ (v : V) (h : V ≃ₜ V), ‖v‖ < ε ∧ Move ρ K W v h ∧
        ∀ i j, Disjoint ((fun s => h (a i s)) '' I i) (b j '' J j)

end Poincare4D.ActualSupportedTranslation
