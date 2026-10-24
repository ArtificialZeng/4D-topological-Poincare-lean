import ClosedReadoutTransitionsTarget

noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.ActualClosedReadoutTransitionsNext
open Set Topology Function
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open ActualFiniteRegularBoundaryAtlas (PhysicalReadout)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : closedReadoutTransitionsTarget.{u}) :
    -- (1) finitely many changes, each C∞ and injective with injective derivative everywhere, closed under inverse
    (∀ n : ℕ, Finite (Index n)) ∧
    (∀ (n : ℕ) (sign : Fin n → Bool) (i : Index n),
      ContDiff ℝ ∞ (change sign i) ∧ Injective (change sign i) ∧
      (∀ v : Ambient, Injective (fderiv ℝ (change sign i) v)) ∧
      flip (flip i) = i ∧
      (∀ v : Ambient, change sign (flip i) (change sign i v) = v) ∧
      (∀ v : Ambient, change sign i (change sign (flip i) v) = v)) ∧
    -- (2) ANY two actual readouts of the SAME original point (closed points and normal rim included)
    (∀ (n : ℕ) (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign) (v w : ℂ × ℂ),
      PhysicalReadout sign x v → PhysicalReadout sign x w → ∃ i : Index n, w = change sign i v) ∧
    -- (3) closed equality refinement over an ARBITRARY topological parameter space
    (∀ (n : ℕ) (sign : Fin n → Bool) (S : Type u) [TopologicalSpace S]
      (x : S → FiniteKinkPlumbing.Space sign) (f g : S → ℂ × ℂ),
      Continuous f → Continuous g →
      (∀ s, PhysicalReadout sign (x s) (f s)) → (∀ s, PhysicalReadout sign (x s) (g s)) →
      (∀ i : Index n, IsClosed {s | g s = change sign i (f s)}) ∧
      (⋃ i : Index n, {s | g s = change sign i (f s)}) = univ) := h

end Poincare4D.ActualClosedReadoutTransitionsNext

#print axioms Poincare4D.ActualClosedReadoutTransitionsNext.exactRaw
