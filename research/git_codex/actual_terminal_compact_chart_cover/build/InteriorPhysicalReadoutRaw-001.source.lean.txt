import InteriorPhysicalReadoutTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualInteriorPhysicalReadouts
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
open FiniteOrientationTransitions ActualFiniteRegularBoundaryAtlas
theorem raw_interiorPhysicalReadoutTarget (h : interiorPhysicalReadoutTarget) :
  (∀ n : ℕ, Finite (ReadoutIndex n)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (i : ChartIndex n) (j : ReadoutIndex n),
    ContDiff ℝ ∞ (readoutChange sign i j)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (i : ChartIndex n)
    (p : sourceSet i) (v : Ambient),
    PhysicalReadout sign (chartMap sign i p) v →
    ∃ j : ReadoutIndex n, (p : Ambient) = readoutChange sign i j v) := h
end Poincare4D.ActualInteriorPhysicalReadouts
