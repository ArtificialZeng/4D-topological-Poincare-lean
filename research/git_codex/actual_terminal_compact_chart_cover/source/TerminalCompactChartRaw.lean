import TerminalCompactChartTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalCompactChartCover
open Set Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology FiniteOrientationTransitions
theorem raw_terminalCompactChartTarget (h : terminalCompactChartTarget) :
  (∀ n : ℕ, Finite (ChartIndex n)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r:ℝ) → r < s → (s:ℝ) < 1 →
    ∃ (D : ChartIndex n → Set Parameters)
      (b : ∀ i : ChartIndex n, D i → sourceSet i),
      (⋃ i, D i) = univ ∧
      (∀ i, IsCompact (D i) ∧ Continuous (b i) ∧
        ∀ p : D i, chartMap sign i (b i p) = nativeBand sign k r s p)) := h
end Poincare4D.ActualTerminalCompactChartCover
