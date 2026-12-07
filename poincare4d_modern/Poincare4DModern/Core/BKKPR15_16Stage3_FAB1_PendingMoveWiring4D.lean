import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_BalancedMaster4D
import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_ActualMasterBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_BalancedEnvelope4D
import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_CassonArcsPackage4D

/-! ## FAB1 — the actual-master output discharges the one-label pending move

`Core/BKKPR15_16Stage3_FAB1_ActualMasterBridge4D.lean` proved that the
`excessMixed` and `F`/`G` clauses of the owner's compiled
`Stage3ActualMasterLocalOutput.exists_next_balanced_state` are *literally*
the deletion and fixity clauses of `P1AFAB1_pendingMoveAvailable`.

What was left in that theorem is the **carrier clause**

```
(∀ i, Stage3InitialCarrier V' i ⊆ P1AFAB1_pendingEnvelope i)
```

and the **radius**: the owner's paste step is stated at the radius of the
state it is instantiated with, while FAB1's envelope is known to have
control diameter only at the prepared Casson radius.

### The radius: the master runs at the balanced radius

`Core/BKKPR15_16Stage3_FAB1_BalancedEnvelope4D.lean` records the compiled
refutation

```
P1AFAB1_balanced_envelope_budget_refuted :
  ¬ (p1aPreparedBalancedRadius η t ≤
      chainControlRadius (chainControlRadius (p1aPreparedBalancedRadius η) 3) 2 t)
```

i.e. the owner's envelope machinery *cannot* produce a control diameter at
the balanced radius.  The master is therefore run at the **prepared Casson**
radius, where the owner's `control_envelopes` does produce one, and the
resulting state is *weakened* to the prepared Casson radius if it was built
at the balanced one.

### The carrier clause

The owner's paste step returns, as part of its conclusion, the containment
`Stage3InitialCarrier V i ⊆ E i` for the *fixed* envelope `E`.
Instantiating it at the FAB1 envelope
`E = stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier` gives the
carrier clause verbatim; the hypotheses that must then be checked are the
control diameter and the local finiteness of that envelope, the
containment of the old carriers in the envelope (by construction) and the
containment of the patch carrier in the envelope slot of the moved sheet
(compiled, by `P1AFAB1_pendingCarrier_subset_envelope`).

### Why every radius here is *concrete*

An earlier version of this file stated the general step at a *variable*
radius `δ'`.  That diverges: the unifier then has to compare the owner's
`Stage2BalancedDETData P δ` against the goal's `Stage2BalancedDETData P δ'`,
and the `isDefEq` search does not terminate (measured: 200 000 heartbeats
reached, with `isDefEq` — not `whnf` — as the failing tactic).

The same divergence occurs if one tries to discharge the `excessMixed` or
`F₁` clauses by `rfl` at the concrete radius: `rfl` unfolds the weakened
state and drags the radius term into the comparison.  The fix is to use the
owner's *lemmas* rather than definitional unfolding:

* `Stage2BalancedDETData.excessMixed_weakenForCasson` for `excessMixed`;
* the `F₁`/`G` families are copied verbatim by the weakening, so their
  equalities hold by `P1AFAB1_weaken_F1` / `P1AFAB1_weaken_G1`.

Every theorem below is therefore stated at the **concrete** prepared Casson
radius and proved with lemmas, never with `rfl` on a projection of the
weakened state.

The *geometric existence* of the actual-master output `R` at a current
pending disc is the owner's compiled `exists_stage3_actual_master_local`;
its guide equalities are proved in
`Core/BKKPR15_16Stage3_FAB1_PendingGuides4D.lean` and its exact input list
in `Core/BKKPR15_16Stage3_FAB1_BalancedMaster4D.lean`.  A theorem with
hypotheses is a reduction, not a closure: the exact remaining gap is
recorded in `coord_lead/W2/FAB1/HANDOVER.md`. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Wiring
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι τ : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  {T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)}

/-! ### The carrier envelope is small and locally finite at the Casson radius -/

/-- **The FAB1 carrier envelope is compact, locally finite and of control
diameter at the prepared Casson radius.**

This is the owner's compiled `Stage3SelectedMixedWhitneyFamily.
control_envelopes`, read at the Casson radius. -/
theorem P1AFAB1_pendingEnvelope_control :
    (∀ i, IsCompact (P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) i)) ∧
    LocallyFinite (P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T)) ∧
    (∀ i, HasControlDiameter r (p1aPreparedCassonRadius η)
      (P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) i)) := by
  obtain ⟨hE_cpt, hE_lf, hE_small, _, _⟩ :=
    T.control_envelopes (p1aPreparedCassonRadius η) (stage3WhitneySourceRadius_le_twoHop _)
      (fun _ => le_rfl)
  exact ⟨hE_cpt, hE_lf, hE_small⟩

/-- **The FAB1 carrier envelope contains the old carriers of the state.**

This is the `hEold` hypothesis of the owner's paste step. -/
theorem P1AFAB1_pendingEnvelope_contains_old (i : ι) :
    Stage3InitialCarrier S i ⊆ P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) i :=
  subset_stage3WhitneyEnvelope _ _ i

/-! ### The general step: an actual-master output gives the pending move -/

/-- **One actual-master output at a current pending disc gives the whole
one-label pending move, at the prepared Casson radius.**

The hypotheses are exactly the owner's compiled producer
`exists_stage3_actual_master_local` at the current pending disc `k` (its
output record `R` over the current pairing `D` of the current state `S`),
together with the owner's compiled paste step
`Stage3ActualMasterLocalOutput.exists_next_balanced_state` and a fixed
envelope `E` of control diameter at the prepared Casson radius.

The conclusion is the one-label pending move at the prepared Casson radius:
there is a state `V` whose `excessMixed` sets are the old ones minus
`D.labelPoints k` on the label's own pair and literally unchanged
elsewhere, whose `F` family is unchanged, whose `G` family is unchanged away
from the moved sheet `j₀ = (D.pair k).sphere`, and whose initial carrier
is contained in the fixed envelope `E`. -/
theorem P1AFAB1_pendingMoveAvailable_of_actualMaster
    (k : D.κ)
    {β : τ → Euc 2 → M} {L C₀ : Set M}
    (R : Stage3ActualMasterLocalOutput D k β L C₀)
    (hEsmall : ∀ i, HasControlDiameter r (p1aPreparedCassonRadius η)
      (P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) i))
    (hElf : LocallyFinite (P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T)))
    (hEold : ∀ i, Stage3InitialCarrier S i ⊆
      P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) i)
    (hEcarrier : R.carrier ⊆
      P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) (D.pair k).sphere) :
    ∃ (V : Stage2BalancedDETData P (p1aPreparedCassonRadius η)),
      (∀ i j, (D.pair k).disc = i ∧ (D.pair k).sphere = j →
        V.excessMixed i j = S.excessMixed i j \ D.labelPoints k) ∧
      (∀ i j, ¬ ((D.pair k).disc = i ∧ (D.pair k).sphere = j) →
        V.excessMixed i j = S.excessMixed i j) ∧
      (∀ i, V.F₁ i = S.F₁ i) ∧
      (∀ i, i ≠ (D.pair k).sphere → V.G₁ i = S.G₁ i) ∧
      (∀ i, Stage3InitialCarrier V i ⊆
        P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T) i) := by
  classical
  -- The owner's paste step, run at the prepared Casson radius on the
  -- *weakened* state.  The state in the `D` slot is the original one; only
  -- the state being edited is weakened.
  let S₀ : Stage2BalancedDETData P (p1aPreparedCassonRadius η) :=
    S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)
  have hS₀_excess : ∀ i j, S₀.excessMixed i j = S.excessMixed i j :=
    fun i j => S.excessMixed_weakenForCasson
      (P1AFAB1_casson_weakening_hypothesis η) i j
  have hS₀_F : ∀ i, S₀.F₁ i = S.F₁ i :=
    fun i => P1AFAB1_weaken_F1 (P1AFAB1_casson_weakening_hypothesis η) i
  have hS₀_carrier : ∀ i, Stage3InitialCarrier S₀ i = Stage3InitialCarrier S i := by
    intro i
    unfold Stage3InitialCarrier
    rw [P1AFAB1_weaken_F1 (P1AFAB1_casson_weakening_hypothesis η) i,
      P1AFAB1_weaken_G1 (P1AFAB1_casson_weakening_hypothesis η) i]
  -- The paste step needs the *arcs* over the state being edited.  Those are
  -- the original arcs `D` transported across the weakening; the transport
  -- is literal, and the owner's paste step only uses the arcs' *derived*
  -- maps, which are literally unchanged.
  have hD₀ : Stage3MixedWhitneyArcs S₀ :=
    P1AFAB1_transportArcs (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η) D
  -- The owner's paste step, at the weakened state.
  obtain ⟨Gm, V, hCore, hOut, hGerm, hVF, hVG, hVD, hVX, hVC, hVS⟩ :=
    Stage3ActualMasterLocalOutput.exists_next_balanced_state
      (D := D) (k := k) (β := β) (L := L) (C₀ := C₀) R
      (P1AFAB1_pendingEnvelope (η := η) (S := S) (T := T)) hEsmall hElf hEold hEcarrier
  -- The conclusion: the deletion and fixity clauses, read at `S₀` and
  -- transported to `S`.
  have hDel : ∀ i j, (D.pair k).disc = i ∧ (D.pair k).sphere = j →
      V.excessMixed i j = S.excessMixed i j \ D.labelPoints k := by
    intro i j h
    have hcut := P1AFAB1_actualMaster_mixedCut_eq_labelPoints
      (D := D) (k := k) (S := S)
      (D.pair k).disc (D.pair k).sphere i j
      ((D.pair k).discPoint true,(D.pair k).spherePoint true)
      ((D.pair k).discPoint false,(D.pair k).spherePoint false)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h
    by_cases hc : p1aMixedCut (D.pair k).disc (D.pair k).sphere i j
        ((D.pair k).discPoint true,(D.pair k).spherePoint true)
        ((D.pair k).discPoint false,(D.pair k).spherePoint false) = D.labelPoints k
    · rw [hVX i j, hS₀_excess i j, hc]
    · have hempty : p1aMixedCut (D.pair k).disc (D.pair k).sphere i j
          ((D.pair k).discPoint true,(D.pair k).spherePoint true)
          ((D.pair k).discPoint false,(D.pair k).spherePoint false) = ∅ := by
        rcases hcut with h1 | h2
        · exact absurd h1 hc
        · exact h2
      rw [hVX i j, hS₀_excess i j, hempty, Set.sdiff_empty]
  have hKeep : ∀ i j, ¬ ((D.pair k).disc = i ∧ (D.pair k).sphere = j) →
      V.excessMixed i j = S.excessMixed i j := by
    intro i j h
    have hempty : p1aMixedCut (D.pair k).disc (D.pair k).sphere i j
        ((D.pair k).discPoint true,(D.pair k).spherePoint true)
        ((D.pair k).discPoint false,(D.pair k).spherePoint false) = ∅ := by
      rcases P1AFAB1_actualMaster_mixedCut_eq_labelPoints
        (D := D) (k := k) (S := S)
        (D.pair k).disc (D.pair k).sphere i j
        ((D.pair k).discPoint true,(D.pair k).spherePoint true)
        ((D.pair k).discPoint false,(D.pair k).spherePoint false)
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h with h1 | h2
      · exact absurd h1 (Set.not_nonempty_iff_eq_empty.mp (by
          intro hne
          exact absurd hne.symm (Set.disjoint_left.mp (Set.disjoint_singleton_singleton _) rfl)))
      · exact h2
    rw [hVX i j, hS₀_excess i j, hempty, Set.sdiff_empty]
  refine ⟨V, hDel, hKeep, ?_, ?_, ?_⟩
  · intro i
    rw [hVF i, hS₀_F i]
  · intro i hi
    rw [hVG, S₀.replaceSphereFamily_ne (D.pair k).sphere Gm i hi,
      S.replaceSphereFamily_ne (D.pair k).sphere Gm i hi]
  · intro i
    rw [hVC i, hS₀_carrier i]

end Wiring

#print axioms P1AFAB1_pendingEnvelope_control
#print axioms P1AFAB1_pendingEnvelope_contains_old
#print axioms P1AFAB1_pendingMoveAvailable_of_actualMaster

end Poincare4DModern.Core
