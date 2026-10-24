import TerminalShadowSmoothMain
import Poincare4D.FinitePhysicalInteriorCover
import Mathlib.Topology.ShrinkingLemma

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalCompactChartCover
open Set Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology
open FiniteOrientationTransitions

abbrev Parameters := loopCircle × I

/-- The literal original finite-block annular ray, with its original clock. -/
def nativeBand {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (p : Parameters) : FiniteKinkPlumbing.Space sign :=
  FiniteKinkRetraction.homotopyFun sign
    (unitInterval.symm (Icc.convexComb r s p.2),
      ExplicitFiniteGeneratorTubes.coreCircle sign k p.1)

def terminalCompactChartTarget : Prop :=
  (∀ n : ℕ, Finite (ChartIndex n)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r:ℝ) → r < s → (s:ℝ) < 1 →
    ∃ (D : ChartIndex n → Set Parameters)
      (b : ∀ i : ChartIndex n, D i → sourceSet i),
      (⋃ i, D i) = univ ∧
      (∀ i, IsCompact (D i) ∧ Continuous (b i) ∧
        ∀ p : D i, chartMap sign i (b i p) = nativeBand sign k r s p))

end Poincare4D.ActualTerminalCompactChartCover
