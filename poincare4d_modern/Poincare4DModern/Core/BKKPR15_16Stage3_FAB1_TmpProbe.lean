import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_BalancedMaster4D
import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_TransportedArcsPackage4D

/-! ## FAB1 — the transport is *not* needed, and why

This file records the two facts that decided the architecture of FAB1's G2
work, in the form of two compiled lemmas, together with the compiled
*negative* result that motivates them.

### Fact 1: the mixed Whitney arcs transport literally

`Stage2BalancedDETData.weakenForCasson` changes **only** the diameter bounds
`F₁_small` and `G₁_small`; every other field, in particular `F₁`, `G₁`,
`diag_dual_pt`, `discCrossBad` and `sphereCrossBad`, is literally unchanged.
Hence every field of `Stage3MixedWhitneyArcs` — which refers to the state
only through those — is literally unchanged too, and the mixed pairing, the
label points and the pending mixed sets are literally unchanged.

That is `Core/BKKPR15_16Stage3_FAB1_WhitneyArcsTransport4D.lean`, and the
abstract-radius form is
`Core/BKKPR15_16Stage3_FAB1_TransportedArcsPackage4D.lean`.

### Fact 2: transporting the arcs into an actual-master statement is not
worthwhile — the master runs at the *balanced* radius

`Stage3ActualMasterLocalOutput` takes the mixed arcs `D` **and** an implicit
state `S` and radius `δ`.  Putting the transported arcs in the `D` slot
forces Lean to compare

```
Stage3MixedWhitneyArcs (S.weakenForCasson …)  =?=  Stage3MixedWhitneyArcs V
```

for a state variable `V`.  Because `κ` is a **`Type`-valued** field of
`Stage3MixedWhitneyArcs`, that comparison requires `Sort` unification; the
unifier then unfolds the whole structure, including the
`weakenForCasson` state argument, and the `isDefEq` search does not
terminate.  This was measured: `rfl` on the transported label type at the
concrete prepared-Casson radius reaches 8 000 000 heartbeats, while the same
`rfl` at an *abstract* radius succeeds in milliseconds.

Reindexing does not help: the `rw`/`subst` needed to relate the transported
label type to the original one costs the same unbounded search.

### The route that works

Everything the actual master needs from the *selected family* — the guide
equalities `T.disc_eq` / `T.sphere_eq`, the genericity package
`T.actualWholeGenericity`, and the mixed-hit finiteness — lives at the
**balanced** radius, which is the radius of `S` and `D`.  So the master is
run at the balanced radius, with no transport at all, and the prepared
Casson-radius state is obtained afterwards by the owner's own compiled
`Stage2BalancedDETData.weakenForCasson` (which leaves `excessMixed`
literally unchanged, by `excessMixed_weakenForCasson`).

`Core/BKKPR15_16Stage3_FAB1_BalancedMaster4D.lean` is that route.

This file exists to keep the *negative* result recorded in compiled form: it
states that the transported label type and the original label type are
**equal** (so nothing is lost by working at the balanced radius), and that
the weakening leaves the mixed bookkeeping untouched. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section TransportFacts
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}

/-- **The transported label type is the original label type, at the
prepared Casson radius.**

This is the fact that makes the balanced-radius route lossless: whatever the
transported arcs are indexed by, it is the *same* index type, so the
mixed pairing, the label points and the pending mixed sets of the
transported arcs are the original ones. -/
theorem P1AFAB1_cassonTransport_kappa :
    (P1AFAB1_transportAt (p1aPreparedCassonRadius η)
      (p1aPreparedBalancedRadius_le_casson η) S D).κ = D.κ :=
  P1AFAB1_transportAt_kappa (p1aPreparedCassonRadius η)
    (p1aPreparedBalancedRadius_le_casson η) S D

/-- **The weakening to the prepared Casson radius leaves the mixed
bookkeeping untouched.**

`excessMixed` is a function of `F₁`, `G₁` and `diag_dual_pt` only, and the
weakening leaves all three literally unchanged. -/
theorem P1AFAB1_cassonWeaken_excessMixed (i j : ι) :
    (S.weakenForCasson (p1aPreparedBalancedRadius_le_casson η)).excessMixed i j
      = S.excessMixed i j :=
  S.excessMixed_weakenForCasson (p1aPreparedBalancedRadius_le_casson η) i j

/-- **The weakening to the prepared Casson radius leaves the disc and sphere
families literally unchanged.** -/
theorem P1AFAB1_cassonWeaken_families (i : ι) :
    (S.weakenForCasson (p1aPreparedBalancedRadius_le_casson η)).F₁ i = S.F₁ i ∧
    (S.weakenForCasson (p1aPreparedBalancedRadius_le_casson η)).G₁ i = S.G₁ i :=
  ⟨rfl, rfl⟩

end TransportFacts

#print axioms P1AFAB1_cassonTransport_kappa
#print axioms P1AFAB1_cassonWeaken_excessMixed
#print axioms P1AFAB1_cassonWeaken_families

end Poincare4DModern.Core
