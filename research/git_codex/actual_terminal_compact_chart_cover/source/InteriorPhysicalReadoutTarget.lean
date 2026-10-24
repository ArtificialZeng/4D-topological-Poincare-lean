import TerminalCompactChartTarget
import ClosedReadoutTransitions

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualInteriorPhysicalReadouts
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
open FiniteOrientationTransitions
open ActualFiniteRegularBoundaryAtlas (PhysicalReadout)
open PlumbingOrientationTransitions (localChange)
open ActualClosedReadoutTransitionsNext (Index change)

abbrev ReadoutIndex (n : ℕ) := Bool × Index n

/-- The inverse affine chart readout, with the two actual seam halves explicit. -/
def encode {n : ℕ} (sign : Fin n → Bool) : ChartIndex n → Bool → Ambient → Ambient
  | .localPiece _, _ => id
  | .outside, _ => id
  | .seam a, false => localChange (sign a.1) a.2
  | .seam a, true => fun v => v - (FiniteKinkPorts.center a,0)

def readoutChange {n : ℕ} (sign : Fin n → Bool) (i : ChartIndex n)
    (j : ReadoutIndex n) : Ambient → Ambient :=
  encode sign i j.1 ∘ change sign j.2

def interiorPhysicalReadoutTarget : Prop :=
  (∀ n : ℕ, Finite (ReadoutIndex n)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (i : ChartIndex n) (j : ReadoutIndex n),
    ContDiff ℝ ∞ (readoutChange sign i j)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (i : ChartIndex n)
    (p : sourceSet i) (v : Ambient),
    PhysicalReadout sign (chartMap sign i p) v →
    ∃ j : ReadoutIndex n, (p : Ambient) = readoutChange sign i j v)

end Poincare4D.ActualInteriorPhysicalReadouts
