import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_SequentialPending4D
import Poincare4DModern.Core.BKKPR15_16Stage3PreparedLocalCancellation4D
import Poincare4DModern.Core.BKKPR15_16Stage3PendingObstacles4D

/-! ## FAB1 — assembly of the pending-label cancellation rule

`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`
(`Core/BKKPR15_16Stage3PendingPairBookkeeping4D.lean:132`) demands three
things of a `ready` predicate on states and label sets:

* `ready S₀ Set.univ`, where `S₀` is the prepared initial state;
* `ready V L → ∀ i, Stage3InitialCarrier V i ⊆ E i`, where `E` is the fixed
  carrier envelope `stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier`;
* for every `k ∈ L` with `V.excessMixed i j = D.pendingMixed L i j`, a state
  `V'` with `ready V' (L \ {k})`, the exact deletion clause
  `V'.excessMixed i j = if (D.pair k).disc = i ∧ (D.pair k).sphere = j then
  V.excessMixed i j \ D.labelPoints k else V.excessMixed i j`, and the
  fixity clause `∀ i, Disjoint (T.carrier k) (E i) → V'.F₁ i = V.F₁ i ∧
  V'.G₁ i = V.G₁ i`.

This file assembles the rule from the *one-label move* already compiled in
`Core/BKKPR15_16Stage3_FAB1_SequentialPending4D.lean`
(`P1AFAB1_pendingLabelMove`, `P1AFAB1_pendingLabelMove_ready`).

The `ready` predicate is

```
ready V L := (∀ i j, V.excessMixed i j = D.pendingMixed L i j) ∧
             (∀ i, Stage3InitialCarrier V i ⊆ E i)
```

so that the *exactness* clause of the rule is exactly the first conjunct, and
the *carrier* clause of the rule is exactly the second conjunct.

The fixity clause is discharged as follows.  The move changes the G sheet
`j₀ = (D.pair k).sphere` only; for `i ≠ j₀` the G family is literally
unchanged, and the F family is literally unchanged for every `i`.  For
`i = j₀` the premise `Disjoint (T.carrier k) (E j₀)` is *false*, because
`T.carrier k ⊆ E (D.pair k).sphere` (the owner's compiled
`Stage3SelectedMixedWhitneyFamily.control_envelopes`) and `T.carrier k` is
nonempty (`D.image k ⊆ T.carrier k`, and `D.image k` contains the disc arc).

What this file does **not** claim: the *geometric existence* of the
moving-sphere patch at the actual pending Whitney disc.  That is the owner's
compiled `exists_stage3_actual_master_local` together with
`Stage3ActualMasterLocalOutput.exists_next_balanced_state`; here the
one-label move enters as a hypothesis, so this is a reduction, not a closure
of `Poincare4DModern.Core.P1ACassonSequentialPendingHyp`. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Assembly
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  {T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)}

/-- The fixed carrier envelope of the rule. -/
def P1AFAB1_pendingEnvelope : ι → Set M :=
  stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier

/-- The `ready` predicate of the FAB1 assembly. -/
def P1AFAB1_pendingReady (V : Stage2BalancedDETData P (p1aPreparedCassonRadius η))
    (L : Set D.κ) : Prop :=
  (∀ i j, V.excessMixed i j = D.pendingMixed L i j) ∧
  (∀ i, Stage3InitialCarrier V i ⊆ P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) i)

/-- **The one-label pending move, in the shape needed by the rule.**

This is the *only* geometric input of the assembly.  It is the hypothesis
that the actual moving-sphere patch at the pending Whitney disc `k` exists
and deletes exactly the two labelled crossings of `k`; its content is the
compiled `P1AFAB1_pendingLabelMove` of
`Core/BKKPR15_16Stage3_FAB1_SequentialPending4D.lean`, restated here at the
prepared Casson radius and in the two-clause form (no `ite`). -/
def P1AFAB1_pendingMoveAvailable : Prop :=
  ∀ (V : Stage2BalancedDETData P (p1aPreparedCassonRadius η)) (L : Set D.κ) (k : D.κ),
    k ∈ L →
    (∀ i j, V.excessMixed i j = D.pendingMixed L i j) →
    ∃ (V' : Stage2BalancedDETData P (p1aPreparedCassonRadius η)),
      (∀ i j, (D.pair k).disc = i ∧ (D.pair k).sphere = j →
        V'.excessMixed i j = V.excessMixed i j \ D.labelPoints k) ∧
      (∀ i j, ¬ ((D.pair k).disc = i ∧ (D.pair k).sphere = j) →
        V'.excessMixed i j = V.excessMixed i j) ∧
      (∀ i, V'.F₁ i = V.F₁ i) ∧
      (∀ i, i ≠ (D.pair k).sphere → V'.G₁ i = V.G₁ i) ∧
      (∀ i, Stage3InitialCarrier V' i ⊆ P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) i)

/-- **The carrier of a pending Whitney disc meets its own envelope slot.**

This is the owner's compiled `Stage3SelectedMixedWhitneyFamily.control_envelopes`,
applied at the prepared Casson radius: the fixed envelope `E` contains the
carrier of every pending Whitney disc at the sheet index of that disc's
sphere side. -/
theorem P1AFAB1_pendingCarrier_subset_envelope (k : D.κ) :
    T.carrier k ⊆ P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) (D.pair k).sphere := by
  obtain ⟨hE_cpt, hE_lf, _, _, hk⟩ :=
    T.control_envelopes (p1aPreparedCassonRadius η) (stage3WhitneySourceRadius_le_twoHop _)
      (fun _ => le_rfl)
  exact hk k

/-- **The carrier of a pending Whitney disc is nonempty.** -/
theorem P1AFAB1_pendingCarrier_nonempty (k : D.κ) :
    (T.carrier k).Nonempty := by
  refine ⟨(D.discArc k (Stage3MixedWhitneyArcs.endParam false)), ?_⟩
  exact T.image_subset_carrier k (Or.inl ⟨_,rfl⟩)

/-- **The pending mixed sets of the reduced label set.**

The two cases of the owner's `D.pendingMixed_remove`, obtained by splitting
the `ite` of that lemma at the decidability instance it carries. -/
lemma P1AFAB1_pendingMixed_remove_cases (L : Set D.κ) (k : D.κ) (i j : ι) :
    ((D.pair k).disc = i ∧ (D.pair k).sphere = j →
        D.pendingMixed (L \ {k}) i j = D.pendingMixed L i j \ D.labelPoints k) ∧
    (¬ ((D.pair k).disc = i ∧ (D.pair k).sphere = j) →
        D.pendingMixed (L \ {k}) i j = D.pendingMixed L i j) := by
  classical
  have hPR := D.pendingMixed_remove L k i j
  by_cases h : (D.pair k).disc = i ∧ (D.pair k).sphere = j
  · refine ⟨fun _ => ?_, fun h' => (h' h).elim⟩
    rw [hPR]
    simp [h]
  · refine ⟨fun h' => (h h').elim, fun _ => ?_⟩
    rw [hPR]
    simp [h]

/-- **The pending-label cancellation rule follows from the one-label move.**

This is the assembly of `Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`
from `P1AFAB1_pendingMoveAvailable`: the three clauses of the rule are
discharged respectively by the initial state, by the envelope containment of
the carrier clause, and by the one-label move together with the fixity
argument. -/
theorem P1AFAB1_pendingLabelCancellationRule
    (hMove : P1AFAB1_pendingMoveAvailable (η := η) (S := S) (D := D) (T := T)) :
    T.PendingLabelCancellationRule := by
  classical
  unfold Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule
  dsimp only
  let ready : Stage2BalancedDETData P (p1aPreparedCassonRadius η) → Set D.κ → Prop :=
    P1AFAB1_pendingReady (η := η) (S := S) (D := D) (T := T)
  refine ⟨ready, ?_, ?_, ?_⟩
  · -- `ready S₀ Set.univ`
    refine ⟨?_, ?_⟩
    · intro i j
      have hEq := S.excessMixed_weakenForCasson (p1aPreparedBalancedRadius_le_casson η) i j
      exact hEq.trans (D.pendingMixed_univ i j).symm
    · intro i
      exact Set.subset_union_left
  · -- the carrier clause
    intro V L hV i
    exact hV.2 i
  · -- the one-label move
    intro V L k hV hk hExact
    obtain ⟨V', hDel, hKeep, hF, hG, hCarrier⟩ := hMove V L k hk hExact
    have hV'exact : ∀ i j, V'.excessMixed i j = D.pendingMixed (L \ {k}) i j := by
      intro i j
      have hCases := P1AFAB1_pendingMixed_remove_cases L k i j
      by_cases h : (D.pair k).disc = i ∧ (D.pair k).sphere = j
      · rw [hDel i j h, hExact i j]
        exact (hCases.1 h).symm
      · rw [hKeep i j h, hExact i j]
        exact (hCases.2 h).symm
    have hV'ready : ready V' (L \ {k}) := ⟨hV'exact, hCarrier⟩
    refine ⟨V', hV'ready, ?_, ?_⟩
    · intro i j
      split
      · rename_i h
        exact hDel i j h
      · rename_i h
        exact hKeep i j h
    · intro i hdisj
      refine ⟨hF i, ?_⟩
      by_cases hi : i = (D.pair k).sphere
      · -- the moved sheet: the premise is false, because the carrier of the
        -- pending disc lies in the envelope slot of its own sphere sheet.
        subst i
        have hsub := P1AFAB1_pendingCarrier_subset_envelope (η := η) (S := S) (T := T) k
        have hne : (T.carrier k).Nonempty :=
          P1AFAB1_pendingCarrier_nonempty (η := η) (S := S) (T := T) k
        exact absurd (hsub hne.choose_spec) (Set.disjoint_left.mp hdisj hne.choose_spec)
      · exact hG i hi

end Assembly

#print axioms P1AFAB1_pendingCarrier_subset_envelope
#print axioms P1AFAB1_pendingCarrier_nonempty
#print axioms P1AFAB1_pendingMixed_remove_cases
#print axioms P1AFAB1_pendingLabelCancellationRule

end Poincare4DModern.Core
