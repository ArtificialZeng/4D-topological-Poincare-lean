import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_TransportObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage3PreparedScales4D

/-! ## FAB1 — the state-level facts of the prepared Casson radius

### What this file settles

The pending rule `Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`
quantifies over states at the **prepared Casson** radius
`p1aPreparedCassonRadius η`, while the mixed Whitney arcs `D` live over the
**balanced** radius `p1aPreparedBalancedRadius η`.  The bridging map is the
owner's compiled `Stage2BalancedDETData.weakenForCasson`, which changes
*only* the two diameter bounds `F₁_small`/`G₁_small`.

This file records, as compiled lemmas at the *concrete* prepared Casson
radius, exactly what the weakening preserves:

* the disc family `F₁` and the sphere family `G₁`;
* the mixed coincidence sets `excessMixed`;
* the distinguished diagonal point `diag_dual_pt`;
* the forbidden crossing sets `discCrossBad` / `sphereCrossBad`;
* the initial carrier `Stage3InitialCarrier`.

### Why the proofs use lemmas and never `rfl`

At a *concrete* radius, `rfl` on a projection of the weakened state makes the
unifier compare the weakened state with a state *variable*.  That comparison
unfolds the concrete radius term — an infimum over `HalfLine` — and the
`isDefEq` search does not terminate (measured: 8 000 000 heartbeats reached,
failing tactic `isDefEq`, never `whnf`).

Two devices avoid this:

1. **The weakening hypothesis is a named theorem.**  `rfl` and `rw` then
   compare *proof terms* of a radius inequality only against the same named
   constant, which is a single constant and does not unfold.
2. **Every projection equality is discharged by the owner's own lemma**
   (`P1AFAB1_weaken_F1`, `P1AFAB1_weaken_G1`, …), which are `rfl` at an
   *abstract* radius and hence compile.

The result is that the whole state-level bookkeeping of the pending rule is
available at the concrete prepared Casson radius.  What is *not* available is
the *label-indexed* transport of the arcs themselves; see
`Core/BKKPR15_16Stage3_FAB1_TransportObstruction4D.lean`. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Casson
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}

/-- **The weakened state's disc family is the original one, at the prepared
Casson radius.** -/
theorem P1AFAB1_cassonArcs_F₁ (i : ι) :
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).F₁ i = S.F₁ i :=
  P1AFAB1_weaken_F1 (P1AFAB1_casson_weakening_hypothesis η) i

/-- **The weakened state's sphere family is the original one, at the prepared
Casson radius.** -/
theorem P1AFAB1_cassonArcs_G₁ (i : ι) :
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).G₁ i = S.G₁ i :=
  P1AFAB1_weaken_G1 (P1AFAB1_casson_weakening_hypothesis η) i

/-- **The weakened state's mixed coincidence sets are the original ones, at
the prepared Casson radius.** -/
theorem P1AFAB1_cassonArcs_excessMixed (i j : ι) :
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).excessMixed i j
        = S.excessMixed i j :=
  S.excessMixed_weakenForCasson (P1AFAB1_casson_weakening_hypothesis η) i j

/-- **The weakened state's distinguished diagonal point is the original one,
at the prepared Casson radius.** -/
theorem P1AFAB1_cassonArcs_diag (i : ι) :
    ((S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).diag_dual_pt i).1
        = (S.diag_dual_pt i).1 :=
  P1AFAB1_weaken_diag (P1AFAB1_casson_weakening_hypothesis η) i

/-- **The weakened state's forbidden disc points are the original ones, at the
prepared Casson radius.** -/
theorem P1AFAB1_cassonArcs_discCrossBad (i : ι) :
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).discCrossBad i
        = S.discCrossBad i :=
  P1AFAB1_weaken_discCrossBad (P1AFAB1_casson_weakening_hypothesis η) i

/-- **The weakened state's forbidden sphere points are the original ones, at
the prepared Casson radius.** -/
theorem P1AFAB1_cassonArcs_sphereCrossBad (i : ι) :
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).sphereCrossBad i
        = S.sphereCrossBad i :=
  P1AFAB1_weaken_sphereCrossBad (P1AFAB1_casson_weakening_hypothesis η) i

/-- **The weakened state's initial carrier is the original one, at the
prepared Casson radius.** -/
theorem P1AFAB1_cassonArcs_carrier (i : ι) :
    Stage3InitialCarrier
      (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
        (h := P1AFAB1_casson_weakening_hypothesis η)) i
      = Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing :=
  P1AFAB1_cassonTransport_carrier (i := i)

end Casson

#print axioms P1AFAB1_cassonArcs_F₁
#print axioms P1AFAB1_cassonArcs_G₁
#print axioms P1AFAB1_cassonArcs_excessMixed
#print axioms P1AFAB1_cassonArcs_diag
#print axioms P1AFAB1_cassonArcs_discCrossBad
#print axioms P1AFAB1_cassonArcs_sphereCrossBad
#print axioms P1AFAB1_cassonArcs_carrier

end Poincare4DModern.Core
