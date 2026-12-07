import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_TransportedArcsPackage4D
import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_TmpProbe

/-! ## FAB1 — the transport facts, instantiated at the prepared Casson radius

This file instantiates the abstract-radius transport of
`Core/BKKPR15_16Stage3_FAB1_TransportedArcsPackage4D.lean` at the concrete
prepared Casson radius.

### Why the concrete state is hidden behind a `def`

`Stage3MixedWhitneyArcs` has a **`Type`-valued** field `κ`, so any equality
on it requires `Sort` unification; the unifier then unfolds the whole
structure, including the `Stage2BalancedDETData.weakenForCasson` state
argument of the transport, and the `isDefEq` search does not terminate when
the concrete radius sits in that argument (measured: 8 000 000 heartbeats
reached on `rfl` alone; with an abstract radius the same `rfl` succeeds in
milliseconds).  Reindexing with `rw` or `subst` costs the same search, so it
does not help.

The state is therefore placed behind an **opaque `def`**: the body is
elaborated once, and every use of the transported arcs is a term whose type
is already known.

### What is *not* available, and why it matters

Even with the opaque `def`, the three **label-typed** facts of the transport
— `pairDisc`, `pairSphere`, `labelPoints` read in the *original* label type
— are **not** compilable at the concrete radius: the projection
`(P1AFAB1_cassonArcs S D).pair k` requires the unifier to determine the
label type of the transported pairing, and comparing it with `D.κ` is
exactly the `Sort` unification that does not terminate.  This is recorded
here as a *negative* result rather than left implicit: it is the reason the
actual master is run at the **balanced** radius
(`Core/BKKPR15_16Stage3_FAB1_BalancedMaster4D.lean`), where the label type
never has to be transported at all.

What *is* available at the concrete radius — and is proved below — is
everything the *state* bookkeeping needs: the disc family, the sphere
family, the mixed coincidence sets and the initial carrier are all literally
unchanged by the weakening.

The consequence for FAB1's architecture is stated in
`Core/BKKPR15_16Stage3_FAB1_BalancedMaster4D.lean`: the actual master is run
at the **balanced** radius, where no transport is needed at all. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Casson
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}

/-- **The prepared initial state: the balanced state weakened to the prepared
Casson radius.**

The definition is deliberately opaque to the unifier. -/
def P1AFAB1_cassonState (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)) :
    Stage2BalancedDETData P (p1aPreparedCassonRadius η) :=
  S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
    (p1aPreparedBalancedRadius_le_casson η)

/-- **The prepared Casson state is the weakening of the balanced state.** -/
theorem P1AFAB1_cassonState_eq (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)) :
    P1AFAB1_cassonState S =
      S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
        (p1aPreparedBalancedRadius_le_casson η) := rfl

/-- **The mixed Whitney arcs transported to the prepared Casson radius.** -/
def P1AFAB1_cassonArcs (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η))
    (D : Stage3MixedWhitneyArcs S) :
    Stage3MixedWhitneyArcs (P1AFAB1_cassonState S) :=
  P1AFAB1_transportArcs (p1aPreparedBalancedRadius_le_casson η) D

/-- **The disc family of the prepared initial state is the original disc
family.** -/
theorem P1AFAB1_cassonState_F₁
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)) (i : ι) :
    (P1AFAB1_cassonState S).F₁ i = S.F₁ i := rfl

/-- **The sphere family of the prepared initial state is the original sphere
family.** -/
theorem P1AFAB1_cassonState_G₁
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)) (i : ι) :
    (P1AFAB1_cassonState S).G₁ i = S.G₁ i := rfl

/-- **The mixed coincidence sets of the prepared initial state are the mixed
coincidence sets of the balanced state.** -/
theorem P1AFAB1_cassonState_excessMixed
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)) (i j : ι) :
    (P1AFAB1_cassonState S).excessMixed i j = S.excessMixed i j :=
  S.excessMixed_weakenForCasson (p1aPreparedBalancedRadius_le_casson η) i j

/-- **The initial carrier of the prepared initial state is the original
initial carrier.** -/
theorem P1AFAB1_cassonState_carrier
    (S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)) (i : ι) :
    Stage3InitialCarrier (P1AFAB1_cassonState S) i =
      Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing := rfl

end Casson

#print axioms P1AFAB1_cassonState_F₁
#print axioms P1AFAB1_cassonState_G₁
#print axioms P1AFAB1_cassonState_excessMixed
#print axioms P1AFAB1_cassonState_carrier

end Poincare4DModern.Core
