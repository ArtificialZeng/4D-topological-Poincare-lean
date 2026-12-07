import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingRule4D
import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_ActualMasterBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_WhitneyArcsTransport4D

/-! ## FAB1 — the transported mixed Whitney arcs, at an abstract radius

The owner's *actual-master* machinery (`exists_stage3_actual_master_local`
and `Stage3ActualMasterLocalOutput.exists_next_balanced_state`) is stated at
the radius of the state it is instantiated with.  The owner's *pending-label*
machinery (`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`)
is stated at the **prepared Casson radius**, because its states are
`Stage2BalancedDETData P (p1aPreparedCassonRadius η)`.

The two radii differ, and the passage between them is the owner's compiled
`Stage2BalancedDETData.weakenForCasson`, which changes **only** the diameter
bounds: `F₁`, `G₁` and `diag_dual_pt` are literally unchanged, so the whole
`Stage3MixedWhitneyArcs` transports literally
(`Core/BKKPR15_16Stage3_FAB1_WhitneyArcsTransport4D.lean`).

### Why the transport is stated at an *abstract* radius

Writing the transported arcs at the concrete prepared-Casson radius makes
Lean's unifier explode.  The cause was isolated by bisection (see
`coord_lead/W2/FAB1/HANDOVER.md`): it is **not** the radius tower
(`stage3WhitneySourceRadius` = `chainControlRadius` = `infConvFun`) by itself,
but the fact that

* `κ : Type` is a **`Type`-valued** field of `Stage3MixedWhitneyArcs`, so any
  equality on it requires `Sort` unification; and
* `Stage3ActualMasterLocalOutput` takes `D` *and* an implicit state `S` and
  radius `δ`, so putting the transported arcs in the `D` slot forces Lean to
  compare `Stage3MixedWhitneyArcs (S.weakenForCasson …)` against the state's
  own type.

With the concrete radius in that comparison, `isDefEq` does not terminate
(8 000 000 heartbeats were reached on `rfl` alone).  With the radius
**abstract** the same `rfl` checks succeed in milliseconds.

This file therefore states the transport once, at an abstract radius
`δc`, as

* `P1AFAB1_transportAt` — the transported arcs;
* `P1AFAB1_transportAt_kappa` — the transported label type is the original one;
* `P1AFAB1_transportAt_pairDisc`, `P1AFAB1_transportAt_pairSphere`,
  `P1AFAB1_transportAt_labelPoints` — the three transport equations.

and the *consumer* of these facts is `Core/BKKPR15_16Stage3_FAB1_CassonStep4D.lean`,
which instantiates them at the prepared Casson radius.  The instantiation of a
`Prop` is cheap, because nothing has to be unified: it is the *comparison* of
two `Type`s that is expensive. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Transport
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}

/-- **The mixed Whitney arcs transported to a larger radius `δc`.**

The radius `δc` is a *parameter*, so that no radius term is ever unfolded by
the unifier; and the transported arcs are a *term*, so that the weakened
state never appears in a position where it would be compared against a
variable.

The result lives at the radius `δc`; the caller supplies the weakening
hypothesis `h : ∀ t, p1aPreparedBalancedRadius η t ≤ δc t`. -/
def P1AFAB1_transportAt (δc : ControlRadius)
    (h : ∀ t : HalfLine, p1aPreparedBalancedRadius η t ≤ δc t)
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η))
    (D : Stage3MixedWhitneyArcs S) :
    Stage3MixedWhitneyArcs (S.weakenForCasson (δ' := δc) (h := h)) :=
  P1AFAB1_transportArcs (δ' := δc) (h := h) D

/-- **The transported label type is the original label type.** -/
theorem P1AFAB1_transportAt_kappa (δc : ControlRadius)
    (h : ∀ t : HalfLine, p1aPreparedBalancedRadius η t ≤ δc t)
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η))
    (D : Stage3MixedWhitneyArcs S) :
    (P1AFAB1_transportAt δc h S D).κ = D.κ := rfl

/-- **The disc index of a transported label is the disc index of the original
label.** -/
theorem P1AFAB1_transportAt_pairDisc (δc : ControlRadius)
    (h : ∀ t : HalfLine, p1aPreparedBalancedRadius η t ≤ δc t)
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η))
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    ((P1AFAB1_transportAt δc h S D).pair k).disc = (D.pair k).disc :=
  P1AFAB1_transportArcs_pairDisc (δ' := δc) (h := h) D k

/-- **The sphere index of a transported label is the sphere index of the
original label.** -/
theorem P1AFAB1_transportAt_pairSphere (δc : ControlRadius)
    (h : ∀ t : HalfLine, p1aPreparedBalancedRadius η t ≤ δc t)
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η))
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    ((P1AFAB1_transportAt δc h S D).pair k).sphere = (D.pair k).sphere :=
  P1AFAB1_transportArcs_pairSphere (δ' := δc) (h := h) D k

/-- **The label points of a transported label are the label points of the
original label.** -/
theorem P1AFAB1_transportAt_labelPoints (δc : ControlRadius)
    (h : ∀ t : HalfLine, p1aPreparedBalancedRadius η t ≤ δc t)
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η))
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    (P1AFAB1_transportAt δc h S D).labelPoints k = D.labelPoints k :=
  P1AFAB1_transportArcs_labelPoints (δ' := δc) (h := h) D k

/-- **The pending mixed sets of a transported pairing are the pending mixed
sets of the original pairing.** -/
theorem P1AFAB1_transportAt_pendingMixed (δc : ControlRadius)
    (h : ∀ t : HalfLine, p1aPreparedBalancedRadius η t ≤ δc t)
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η))
    (D : Stage3MixedWhitneyArcs S) (L : Set D.κ) (i j : ι) :
    (P1AFAB1_transportAt δc h S D).pendingMixed L i j = D.pendingMixed L i j :=
  P1AFAB1_transportArcs_pendingMixed (δ' := δc) (h := h) D L i j

end Transport

#print axioms P1AFAB1_transportAt_kappa
#print axioms P1AFAB1_transportAt_pairDisc
#print axioms P1AFAB1_transportAt_pairSphere
#print axioms P1AFAB1_transportAt_labelPoints
#print axioms P1AFAB1_transportAt_pendingMixed

end Poincare4DModern.Core
