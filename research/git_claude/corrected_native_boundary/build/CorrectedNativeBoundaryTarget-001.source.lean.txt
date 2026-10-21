import Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps
import Poincare4D.FiniteKinkBoundaryDefs

/-!
# CL-CORRECTED-NATIVE-BOUNDARY, frozen target: the parent boundary law

Freedman (1982), pp. 393–395 with footnote 8. The physical boundary of a finite stage is the
literal boundary of the plumbed kinky handles, minus the open attaching regions of the next stage.

Here everything is the EXISTING corrected finite filling:
- `ArbitraryTree.block sign = finitePair sign ∘ parentIn sign` sends the WHOLE original unfilled
  parent `FiniteKinkPlumbing.Space sign` into the literal compact handle
  `CompactHandle n = closedBall 0 (outerRadius n) × closedBall 0 normalRadius`. This is not the
  localized `filledBlock`.
- `compactBoundary n` is the literal product boundary of that bidisk.
- `outgoingOpen sign` is the union of the open generator traces: the images, under the explicit
  zero-child attaching maps, of the outer-torus points with normal norm `< normalRadius`.
- `FiniteKinkBoundary.boundarySet sign` is the independent literal boundary of the unfilled parent.

The frozen statement holds for every `n` (`n = 0` included), every sign, and every original parent
point, with the normal centre, interior and rim all covered. It has no framing, atlas, matching or
boundary-correspondence hypothesis. Codex-desk `casson_next_consumer/REPORT.md` §4, dispatch
`1c5c9ffcc`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CorrectedNativeBoundary

open Set Metric
open GlobalSelfPlumbing (Plane normalRadius)
open CassonDesignRealization.ArbitraryFinite (CompactHandle)

/-- The literal product boundary of the compact handle. -/
def compactBoundary (n : ℕ) : Set (CompactHandle n) :=
  {x | ‖(x.1 : Plane)‖ = FiniteKinkPorts.outerRadius n ∨ ‖(x.2 : Plane)‖ = normalRadius}

/-- The open outgoing generator traces of the corrected (explicit) zero-child attachment. -/
def outgoingOpen {n : ℕ} (sign : Fin n → Bool) : Set (FiniteKinkPlumbing.Space sign) :=
  ⋃ k : Fin n,
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0) k ''
      {a : FiniteKinkPorts.OuterTorus 0 | ‖(a.2 : Plane)‖ < normalRadius}

/-- Frozen target: the parent boundary law for the whole original unfilled parent. -/
def parentBoundaryTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (p : FiniteKinkPlumbing.Space sign),
    CassonDesignRealization.ArbitraryTree.block sign p ∈ compactBoundary n ↔
      p ∈ FiniteKinkBoundary.boundarySet sign ∧ p ∉ outgoingOpen sign

end Poincare4D.CorrectedNativeBoundary

#print Poincare4D.CorrectedNativeBoundary.parentBoundaryTarget
#print Poincare4D.CorrectedNativeBoundary.compactBoundary
#print Poincare4D.CorrectedNativeBoundary.outgoingOpen
#print Poincare4D.CassonDesignRealization.ArbitraryTree.block
