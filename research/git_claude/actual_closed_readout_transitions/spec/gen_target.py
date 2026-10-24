"""Generate the FROZEN Target/Raw of CL-ACTUAL-CLOSED-READOUT-TRANSITIONS (integration b5f0bd04d).

The readouts are root's frozen `ActualFiniteRegularBoundaryAtlas.PhysicalReadout` (`RegularBoundaryTarget`, freeze
`b121dbdd4`): a literal local `closedRealization` or an original outside pair of the SAME quotient point. It is not an
assumed transition.

Finite index `Option (FiniteKinkPorts.Label n × Bool)`:
- `none` ↦ `id`;
- `some ((k,b),false)` ↦ my original `portTransition sign k b`;
- `some ((k,b),true)` ↦ my original `portTransitionInv sign k b` (`5c0cb5b04`).

The second Bool is the DIRECTION, separate from the port side `b`. `flip` is the explicit index involution. No new
space, radius or substitute transition is introduced."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.ActualClosedReadoutTransitionsNext
open Set Topology Function
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open ActualFiniteRegularBoundaryAtlas (PhysicalReadout)
'''
DEFS = '''/-- The finite transition index: `none`, or a port label with a direction. -/
abbrev Index (n : ℕ) := Option (FiniteKinkPorts.Label n × Bool)

/-- The finitely many global affine changes: the identity and my original closed-port transitions and inverses. -/
def change {n : ℕ} (sign : Fin n → Bool) : Index n → Ambient → Ambient
  | none => id
  | some ((k, b), false) => ActualClosedPortTransitionsNext.portTransition sign k b
  | some ((k, b), true) => ActualClosedPortTransitionsNext.portTransitionInv sign k b

/-- The explicit index involution: `none` fixed, direction flipped. -/
def flip {n : ℕ} : Index n → Index n
  | none => none
  | some (l, d) => some (l, !d)
'''
BODY = '''    -- (1) finitely many changes, each C∞ and injective with injective derivative everywhere, closed under inverse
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
      (⋃ i : Index n, {s | g s = change sign i (f s)}) = univ)'''
target = ('import RegularBoundaryTarget\nimport ClosedPortTransitionsTarget\n\n' + HDR + '\n' + DEFS + '''
/-- **UNPROVED specification (CL-ACTUAL-CLOSED-READOUT-TRANSITIONS).**
- The finitely many changes (`id`, my `portTransition`, my `portTransitionInv`) are C∞ and injective, with
  injective derivative everywhere, and closed under inverse via `flip`.
- ANY two actual `PhysicalReadout`s of the same original finite quotient point differ by one of them.
- Hence, for continuous readout families on any parameter space, the equality sets are closed and cover everything.

NOT claimed: global smoothness across seams, chart-overlap regularity (root's assembly), Stage PS, K4, DET. -/
def closedReadoutTransitionsTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualClosedReadoutTransitionsNext

#print axioms Poincare4D.ActualClosedReadoutTransitionsNext.closedReadoutTransitionsTarget
''')
open(os.path.join(out, 'ClosedReadoutTransitionsTarget.lean'), 'w').write(target)
raw = ('import ClosedReadoutTransitionsTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : closedReadoutTransitionsTarget.{u}) :
''' + BODY + ''' := h

end Poincare4D.ActualClosedReadoutTransitionsNext

#print axioms Poincare4D.ActualClosedReadoutTransitionsNext.exactRaw
''')
open(os.path.join(out, 'ClosedReadoutTransitionsRaw.lean'), 'w').write(raw)
print('ok')
