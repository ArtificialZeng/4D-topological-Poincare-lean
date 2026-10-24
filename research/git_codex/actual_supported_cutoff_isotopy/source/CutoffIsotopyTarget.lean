import CompactAvoidanceMain
import DifferentialGeometry.Topology.Diffeomorph.Perturbation
noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualSupportedCutoffIsotopy
open Set Metric
open ActualSupportedTranslation
open scoped ContDiff

/-- Actual all-time forward and inverse control, initial identity and terminal
stationarity; the common compact support is the original cutoff support. -/
def IsotopyControl {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : V → ℝ) (K W : Set V) (v : V) (h : ℝ → V ≃ₜ V) : Prop :=
  (∀ t, Move ρ K W (Real.smoothTransition t • v) (h t)) ∧
  (∀ t ≤ 0, h t = Homeomorph.refl V) ∧ (∀ t, 1 ≤ t → h t = h 1) ∧
  ContDiff ℝ ∞ (fun z : ℝ × V => h z.1 z.2) ∧
  ContDiff ℝ ∞ (fun z : ℝ × V => (h z.1).symm z.2) ∧
  (∀ t x, x ∉ tsupport ρ → h t x = x ∧ (h t).symm x = x)

def cutoffIsotopyTarget : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (ρ : V → ℝ) (K W : Set V), Cutoff ρ K W →
    ∃ η : ℝ, 0 < η ∧ ∀ v : V, ‖v‖ < η → ∃ h : ℝ → V ≃ₜ V, IsotopyControl ρ K W v h

/-- Genuine isotopy whose terminal map avoids all pieces. Compact geometry
supplies the cutoff and positive shell bound internally. -/
def compactIsotopyAvoidanceTarget : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V], Module.finrank ℝ V = 4 →
    ∀ (ι κ : Type v) [Finite ι] [Finite κ]
      (a : ι → ℝ → V) (I : ι → Set ℝ) (b : κ → ℝ × ℝ → V) (J : κ → Set (ℝ × ℝ))
      (c : V) (r R ε : ℝ), 0 < r → r < R → 0 < ε →
      (∀ i, IsCompact (I i)) → (∀ j, IsCompact (J j)) →
      (∀ i, DifferentiableOn ℝ (a i) (I i)) → (∀ j, DifferentiableOn ℝ (b j) (J j)) →
      (⋃ i, a i '' I i) ∩ (⋃ j, b j '' J j) ⊆ ball c r →
      ∃ (ρ : V → ℝ) (v : V) (h : ℝ → V ≃ₜ V),
        Cutoff ρ (closedBall c r) (ball c R) ∧ ‖v‖ < ε ∧
        IsotopyControl ρ (closedBall c r) (ball c R) v h ∧
        ∀ i j, Disjoint ((fun s => h 1 (a i s)) '' I i) (b j '' J j)
end Poincare4D.ActualSupportedCutoffIsotopy
