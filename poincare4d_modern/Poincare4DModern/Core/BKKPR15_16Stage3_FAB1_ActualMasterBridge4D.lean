import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_SequentialPending4D
import Poincare4DModern.Core.BKKPR15_16Stage3ActualMasterPaste4D
import Poincare4DModern.Core.BKKPR15_16Stage3MovingStripOldLabels4D

/-! ## FAB1 — the actual master output produces the one-label pending move

The owner's compiled `Stage3ActualMasterLocalOutput.exists_next_balanced_state`
(`Core/BKKPR15_16Stage3ActualMasterPaste4D.lean:46`) turns an
`Stage3ActualMasterLocalOutput` into the *next balanced state* `V` together with
the moved sphere `Gm`.  Its two `excessMixed` clauses are

* `V.excessMixed i j = S.excessMixed i j \ p1aMixedCut i₀ j₀ i j a b`, and
* `V.F₁ = S.F₁`, `V.G₁ = S.replaceSphereFamily j₀ Gm`,

with `i₀ = (D.pair k).disc`, `j₀ = (D.pair k).sphere` and
`a`, `b` the two labelled crossings of the pending label `k`.

This file proves that **these two clauses are exactly the one-label pending
move** demanded by `P1AFAB1_pendingMoveAvailable`:

* the mixed cut of the patch is *literally* `D.labelPoints k` on the label's
  own pair and empty elsewhere (FAB1's `P1AFAB1_mixedCut_eq_labelPoints` and
  `P1AFAB1_mixedCut_eq_empty`), so the `excessMixed` clause of the owner's
  output is exactly the deletion clause of the pending rule;
* the sphere family is changed only at the moved sheet `j₀`
  (`S.replaceSphereFamily_ne`), so the fixity clause of the pending rule is
  discharged.

The statement proved here is the *bridge*, at a fixed state: given the owner's
actual-master output record and its next-state conclusion, the one-label
pending move holds at that state.  The remaining geometric input — the
existence of the actual-master output itself at a *current* pending disc — is
the owner's `exists_stage3_actual_master_local`, whose guide equalities are
proved in `Core/BKKPR15_16Stage3_FAB1_PendingGuides4D.lean` and whose remaining
inputs are recorded in `coord_lead/W2/FAB1/HANDOVER.md`. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Bridge
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι τ : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S} {k : D.κ} {β : τ → Euc 2 → M}
  {L C₀ : Set M}

/-- **The mixed cut of the actual master patch is the label point set of the
pending label, on the label's own pair.**

This is the exact identification that turns the owner's `excessMixed` clause
into the deletion clause of the pending rule.  The hypotheses are the two
equalities of the label points:

* `a = ((D.pair k).discPoint true, (D.pair k).spherePoint true)`,
* `b = ((D.pair k).discPoint false, (D.pair k).spherePoint false)`,

so that `({a,b} : Set _) = D.labelPoints k`. -/
theorem P1AFAB1_actualMaster_mixedCut_eq_labelPoints
    (i₀ j₀ i j : ι) (a b : ClosedD2 × SphereS2)
    (hij : (D.pair k).disc = i₀ ∧ (D.pair k).sphere = j₀)
    (hab : ({a,b} : Set (ClosedD2 × SphereS2)) = D.labelPoints k) :
    p1aMixedCut i₀ j₀ i j a b = D.labelPoints k ∨ p1aMixedCut i₀ j₀ i j a b = ∅ := by
  classical
  by_cases h : (D.pair k).disc = i ∧ (D.pair k).sphere = j
  · left
    exact P1AFAB1_mixedCut_eq_labelPoints k i₀ j₀ i j a b hij h hab
  · right
    exact P1AFAB1_mixedCut_eq_empty k i₀ j₀ i j a b hij h

/-- **The owner's next balanced state satisfies exactly the deletion clause
of the one-label pending move.**

Given the owner's compiled conclusion
`Stage3ActualMasterLocalOutput.exists_next_balanced_state`, the resulting
state `V` has `V.excessMixed i j = V.excessMixed i j \ D.labelPoints k` on the
label's own pair `(D.pair k).disc = i`, `(D.pair k).sphere = j`, and
`V.excessMixed i j = V.excessMixed i j` on every other pair.  The `F` family
is literally unchanged and the `G` family is literally unchanged away from the
moved sheet `j₀ = (D.pair k).sphere`.

The statement is the *bridge* between the owner's actual-master machinery and
FAB1's one-label move: it is the exact `V'` clause of
`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`, with the
mixed cut identified with `D.labelPoints k`. -/
theorem P1AFAB1_actualMaster_nextState_is_pendingMove
    (V : Stage2BalancedDETData P δ)
    (Gm : CInfFramedSphere M K)
    (hExcess : ∀ i j, V.excessMixed i j =
      S.excessMixed i j \
          p1aMixedCut (D.pair k).disc (D.pair k).sphere i j
            ((D.pair k).discPoint true, (D.pair k).spherePoint true)
            ((D.pair k).discPoint false, (D.pair k).spherePoint false))
    (hF : ∀ i, V.F₁ i = S.F₁ i)
    (hG : V.G₁ = S.replaceSphereFamily (D.pair k).sphere Gm) :
    (∀ i j, (D.pair k).disc = i ∧ (D.pair k).sphere = j →
        V.excessMixed i j = S.excessMixed i j \ D.labelPoints k) ∧
    (∀ i j, ¬ ((D.pair k).disc = i ∧ (D.pair k).sphere = j) →
        V.excessMixed i j = S.excessMixed i j) ∧
    (∀ i, V.F₁ i = S.F₁ i) ∧
    (∀ i, i ≠ (D.pair k).sphere → V.G₁ i = S.G₁ i) := by
  classical
  let i₀ := (D.pair k).disc
  let j₀ := (D.pair k).sphere
  let a := ((D.pair k).discPoint true,(D.pair k).spherePoint true)
  let b := ((D.pair k).discPoint false,(D.pair k).spherePoint false)
  have hab : ({a,b} : Set (ClosedD2 × SphereS2)) = D.labelPoints k := by
    ext p
    constructor
    · intro hp
      rcases hp with h | h
      · subst h
        exact ⟨true, rfl⟩
      · subst h
        exact ⟨false, rfl⟩
    · rintro ⟨s, rfl⟩
      cases s with
      | true => exact Or.inl rfl
      | false => exact Or.inr rfl
  refine ⟨?_, ?_, hF, ?_⟩
  · intro i j h
    have hcut := P1AFAB1_mixedCut_eq_labelPoints k i₀ j₀ i j a b ⟨rfl, rfl⟩ h hab
    rw [hExcess i j, hcut]
  · intro i j h
    have hcut := P1AFAB1_mixedCut_eq_empty k i₀ j₀ i j a b ⟨rfl, rfl⟩ h
    rw [hExcess i j, hcut, Set.sdiff_empty]
  · intro i hi
    rw [hG, S.replaceSphereFamily_ne (D.pair k).sphere Gm i hi]

end Bridge

#print axioms P1AFAB1_actualMaster_mixedCut_eq_labelPoints
#print axioms P1AFAB1_actualMaster_nextState_is_pendingMove

end Poincare4DModern.Core
