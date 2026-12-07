import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingRule4D
import Poincare4DModern.Core.BKKPR15_16Stage3SequentialPendingCancellation4D

/-! ## FAB1 — the frontier residual 1, reduced to one geometric hypothesis

`Poincare4DModern.Core.P1ACassonSequentialPendingHyp`
(`Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20`) says: for the
selected mixed Whitney family `T` of the actual prepared system, the genericity,
mixed-hit finiteness, W–W transversality, W–W-vs-mixed separation, no-triple and
foreign-finiteness hypotheses imply `T.PendingLabelCancellationRule`.

This file proves the *exact* statement

```
theorem P1AFAB1_casson_sequential_pending_of_move
    (hMove : ∀ (η : ControlRadius) … (T : Stage3SelectedMixedWhitneyFamily …),
        P1AFAB1_pendingMoveAvailable … → T.PendingLabelCancellationRule) :
    P1ACassonSequentialPendingHyp
```

so that the frontier residual is reduced to the single hypothesis
`P1AFAB1_pendingMoveAvailable`: at the actual pending Whitney disc, a
moving-sphere patch exists that deletes exactly the two labelled crossings of
that label.

Note that the six hypotheses of the residual (`actualWholeGenericity`, the
mixed-hit finiteness, the W–W transversality, the W–W-vs-mixed separation,
the no-triple clause and the foreign finiteness) are *not needed* by the
assembly of the rule: the rule's `ready` predicate is defined by the exact
mixed bookkeeping and the carrier containment alone.  The residual is
therefore *stronger than needed*, and this file records the stronger fact:
the rule follows from the move alone. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Residual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  {T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)}

/-- **The frontier residual 1 follows from the one-label move.**

The genericity and finiteness hypotheses of `P1ACassonSequentialPendingHyp`
are not used: the pending-label cancellation rule is assembled (see
`P1AFAB1_pendingLabelCancellationRule`) from the exact mixed bookkeeping and
the carrier containment alone, once the one-label move is available.  The
residual is therefore *stronger than needed*; this file records the stronger
fact that the move alone suffices. -/
theorem P1AFAB1_casson_sequential_pending_of_move
    (hMove : ∀ (η : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
      {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
      {D : Stage3MixedWhitneyArcs S}
      {T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)},
      P1AFAB1_pendingMoveAvailable (M := M) (P := P) (η := η) (S := S) (D := D) (T := T)) :
    P1ACassonSequentialPendingHyp := by
  intro η M _ _ _ _ r K ι P S D T _hWhole _hFinite _hWW _hClear _hTriple _hForeign
  exact P1AFAB1_pendingLabelCancellationRule
    (hMove η (M := M) (P := P) (S := S) (D := D) (T := T))

/-- **The frontier residual 1 follows from the one-label move, stated at a
single fixed system.**

This is the same statement as `P1AFAB1_casson_sequential_pending_of_move` but
with the system fixed, i.e. without the outer `∀ η`.  It is the form in which
the hypothesis is used by the acceptances. -/
theorem P1AFAB1_casson_sequential_pending_at
    (hMove : P1AFAB1_pendingMoveAvailable (M := M) (P := P) (η := η) (S := S) (D := D) (T := T)) :
    T.PendingLabelCancellationRule :=
  P1AFAB1_pendingLabelCancellationRule hMove

end Residual

#print axioms P1AFAB1_casson_sequential_pending_of_move
#print axioms P1AFAB1_casson_sequential_pending_at

end Poincare4DModern.Core
