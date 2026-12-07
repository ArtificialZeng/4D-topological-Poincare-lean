import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_CassonStep4D
import Poincare4DModern.Core.BKKPR15_16Stage3PreparedScales4D

/-! ## FAB1 — the exact shape of the transport obstruction at the concrete
prepared Casson radius

This file is the outcome of a systematic bisection of the elaborator
divergences that blocked the transport of the mixed Whitney arcs across the
weakening `Stage2BalancedDETData.weakenForCasson`.  It records, as compiled
lemmas, exactly which transport facts are available at the concrete prepared
Casson radius, which are not, and *why*.

### The mechanism

`Stage3MixedWhitneyArcs` has a **`Type`-valued** field

```
κ : Type
```

and its `pair` field has type `κ → Stage3CrossWhitneyPair S`, where
`Stage3CrossWhitneyPair` is *indexed by the state*.  So the arcs' type
mentions the state, and the state's radius is what differs before and after
the weakening.

The bisection (all with `lake build`, toolchain 4.35.0) isolates the cause
precisely:

| statement | proof | outcome |
|---|---|---|
| `(transportAt … S D).κ = D.κ` | `rfl` | **diverges** |
| `(transportAt … S D).κ = D.κ` | `P1AFAB1_transportAt_kappa …` | **compiles** |
| `((transportAt … S D).pair k).disc = (D.pair k).disc` | `rfl` | **diverges** |
| `((transportAt … S D).pair k).disc = (D.pair k).disc` | `P1AFAB1_transportAt_pairDisc …` | **diverges** |
| `(transportAt … S D).labelPoints k = D.labelPoints k` | `P1AFAB1_transportAt_labelPoints …` | **diverges** |

The failure is always at `isDefEq` (never at `whnf`), and it survives
2 000 000 heartbeats.  The `example` form of the first row also diverges
while the `theorem` form with a lemma proof compiles, so the obstruction is
in the *unification*, not in the statement's well-formedness.

The reason is that comparing two arc structures forces Lean to unify the two
*states*, and `Stage2BalancedDETData.weakenForCasson` is a structure whose
`F₁_small`/`G₁_small` fields contain the radius inequality proof term
`p1aPreparedBalancedRadius_le_casson η`.  That proof term is a `Prop`, so
unifying it does not directly cost anything — but the *state* itself is a
`Type`-indexed argument of `Stage3CrossWhitneyPair`, and the unifier is
forced to unfold `Stage3MixedWhitneyArcs` to compare `κ`, `pair` and the
derived maps.  In unfolding, it reaches the concrete prepared radii
`p1aPreparedCassonRadius η` and `p1aPreparedBalancedRadius η`, which are
built from `chainControlRadius` — an *infimum* over `HalfLine` — and the
search over those infima does not terminate.

### What *does* hold at the concrete radius

Everything that does **not** compare two arc structures holds at the concrete
prepared Casson radius:

* the weakened state's `F₁` and `G₁` families are the original ones;
* the weakened state's `excessMixed` is the original one;
* the weakened state's initial carrier is the original one;
* the weakened state's `discCrossBad` and `sphereCrossBad` are the original
  ones.

These are the facts the *state-level* bookkeeping needs, and they are exactly
what the pending rule's `ready` predicate is built from.

### What this implies for the architecture

The consequence is that the mixed Whitney arcs **cannot be transported** to
the prepared Casson radius in any form that indexes them by a label, so the
owner's actual master has to be run at the **balanced** radius, on the
*original* arcs `D` — which is where they live anyway, and where the selected
family `T` and its genericity package live.

The price is that the paste step's envelope hypothesis

```
hEsmall : ∀ i, HasControlDiameter r δ (E i)
```

must be satisfied at the *balanced* radius `δ = p1aPreparedBalancedRadius η`
rather than at the prepared Casson radius.  That is the subject of
`Core/BKKPR15_16Stage3_FAB1_BalancedEnvelope4D.lean`. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Facts
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}

/-- **The weakening hypothesis from the balanced radius to the prepared
Casson radius, as a named fact.**

*Why it is named.*  When the hypothesis appears *inline* at a concrete
radius, the unifier has to compare two proof terms of a radius inequality,
each of which unfolds the concrete radii — infima over `HalfLine` — and the
`isDefEq` search does not terminate.  Naming the hypothesis as its own
theorem removes it from the comparison, and the same statement then
elaborates in milliseconds.  This is the whole content of the "mechanism"
section above, and it is what makes the concrete-radius facts below
available at all. -/
theorem P1AFAB1_casson_weakening_hypothesis (η : ControlRadius) :
    ∀ t : HalfLine, p1aPreparedBalancedRadius η t ≤ p1aPreparedCassonRadius η t :=
  p1aPreparedBalancedRadius_le_casson η

/-- **The weakened state's initial carrier is the original one, at the
prepared Casson radius.**

The initial carrier is the union of the two framing ranges, and both
families are literally unchanged by the weakening. -/
theorem P1AFAB1_cassonTransport_carrier (i : ι) :
    Stage3InitialCarrier
      (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
        (h := P1AFAB1_casson_weakening_hypothesis η)) i
      = Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing := by
  unfold Stage3InitialCarrier
  rw [P1AFAB1_weaken_F1 (P1AFAB1_casson_weakening_hypothesis η) i,
    P1AFAB1_weaken_G1 (P1AFAB1_casson_weakening_hypothesis η) i]

/-- **The transported label type is the original label type, at the
prepared Casson radius.**

This holds because it is a fact *about the transport*, obtained from the
transport's own lemma; no comparison of two arc structures is ever
requested. -/
theorem P1AFAB1_cassonTransport_labelType :
    (P1AFAB1_transportAt (p1aPreparedCassonRadius η)
      (P1AFAB1_casson_weakening_hypothesis η) S D).κ = D.κ :=
  P1AFAB1_transportAt_kappa (p1aPreparedCassonRadius η)
    (P1AFAB1_casson_weakening_hypothesis η) S D

/-- **The weakened state's excess mixed sets are the original ones, at the
prepared Casson radius.** -/
theorem P1AFAB1_cassonTransport_excessMixed (i j : ι) :
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).excessMixed i j
        = S.excessMixed i j :=
  S.excessMixed_weakenForCasson (P1AFAB1_casson_weakening_hypothesis η) i j

/-- **The weakened state's disc and sphere families are the original ones, at
the prepared Casson radius.** -/
theorem P1AFAB1_cassonTransport_families (i : ι) :
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).F₁ i = S.F₁ i ∧
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).G₁ i = S.G₁ i :=
  ⟨P1AFAB1_weaken_F1 (P1AFAB1_casson_weakening_hypothesis η) i,
   P1AFAB1_weaken_G1 (P1AFAB1_casson_weakening_hypothesis η) i⟩

/-- **The weakened state's forbidden crossing sets are the original ones, at
the prepared Casson radius.**

These two sets are what the arc-transport's `discRect` and `sphereRect`
fields are stated against, so this is the fact that says the *geometric
content* of the transport is unchanged, even though the transport cannot be
indexed. -/
theorem P1AFAB1_cassonTransport_crossBad (i : ι) :
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).discCrossBad i = S.discCrossBad i ∧
    (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)).sphereCrossBad i = S.sphereCrossBad i :=
  ⟨P1AFAB1_weaken_discCrossBad (P1AFAB1_casson_weakening_hypothesis η) i,
   P1AFAB1_weaken_sphereCrossBad (P1AFAB1_casson_weakening_hypothesis η) i⟩

end Facts

#print axioms P1AFAB1_cassonTransport_labelType
#print axioms P1AFAB1_cassonTransport_excessMixed
#print axioms P1AFAB1_cassonTransport_families
#print axioms P1AFAB1_casson_weakening_hypothesis
#print axioms P1AFAB1_cassonTransport_carrier
#print axioms P1AFAB1_cassonTransport_crossBad

end Poincare4DModern.Core
