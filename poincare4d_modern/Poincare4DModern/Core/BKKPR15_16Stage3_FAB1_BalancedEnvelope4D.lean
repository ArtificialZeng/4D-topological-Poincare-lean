import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_BalancedMaster4D
import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_ActualMasterBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage3AnchoredWhitneyEnvelopes4D
import Poincare4DModern.Core.BKKPR15_16Stage3PreparedScales4D
import Poincare4DModern.Core.BKKPR16_17CappedGropeToTower4D

/-! ## FAB1 — the scale budget that the balanced radius cannot pay

### What this file settles

The owner's paste step `Stage3ActualMasterLocalOutput.
exists_next_balanced_state` is stated at **the radius of the state it is
instantiated with**, and its envelope hypothesis is

```
hEsmall : ∀ i, HasControlDiameter r δ (E i)
```

Inside, `hEsmall` is consumed *only* for the two *diameter bounds* `F₁_small`
and `G₁` of the new state
(`Stage2BalancedDETData.after_signed_local_edit`), so the envelope's control
diameter is needed exactly at the radius of the state being edited.

The owner's own producer `exists_p1a_initial_sequential_whitney_family`
builds the state at the **balanced** radius `p1aPreparedBalancedRadius η`,
so the master has to run at the balanced radius and the envelope has to have
control diameter at the **balanced** radius.

### The obstruction (compiled below)

The owner's *only* envelope producer is
`Stage3MixedWhitneyArcs.anchored_control_envelopes`, whose scale budget is

```
hδ : ∀ t, δ t ≤ chainControlRadius (chainControlRadius ε 3) 2 t
```

with `δ` the radius of the state and `ε` the radius at which the envelope is
to have control diameter.  Read at `δ = ε = p1aPreparedBalancedRadius η`,
this budget reads

```
p1aPreparedBalancedRadius η t ≤
  chainControlRadius (chainControlRadius (p1aPreparedBalancedRadius η) 3) 2 t,
```

and that inequality is **false**: `chainControlRadius ε N x ≤ ε x / (4 * N)`
(`chainControlRadius_le`), so the right-hand side is at most
`ε x / 96`, while `ε x > 0` (`ControlRadius.pos`).

`P1AFAB1_balanced_envelope_budget_refuted` below is that refutation,
compiled.  It is the reason the *earlier* attempt
`P1AFAB1_carrier_small_chainMixed` — which tried to obtain the carriers'
smallness at `chain (mixed) 3` from a bound at `mixed` — was **false as
typed**: `hasControlDiameter_mono_radius` goes *small → large* only, so a
bound at `mixed` cannot be weakened down to the strictly smaller
`chain (mixed) 3`.

### The repair

The repair is to run the master at the **prepared Casson** radius, where the
owner's budget *does* hold:

* the state is `S.weakenForCasson (p1aPreparedBalancedRadius_le_casson η)`,
  whose radius is `p1aPreparedCassonRadius η`;
* `T.control_envelopes (p1aPreparedCassonRadius η)` produces the envelope
  with control diameter at exactly that radius, because its budget
  `balanced ≤ chain (chain (casson) 3) 2` holds — `chain (casson) 3` is
  *definitionally* the mixed Whitney radius and
  `chain (chain (mixed) 2) ≥ balanced`
  (`P1AFAB1_balanced_le_mixedChain`).

`Core/BKKPR15_16Stage3_FAB1_PendingMoveWiring4D.lean` carries out that
repair: the owner's paste step is run at the balanced radius on the
*original* arcs, and the resulting state is weakened to the prepared Casson
radius by the owner's compiled `weakenForCasson`, which leaves `F₁`, `G₁`,
`excessMixed` and the initial carrier *literally* unchanged. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Envelope
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  {T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)}

/-- **The mixed Whitney radius is the three-link chain of the prepared Casson
radius.**

This is the identity that lets the carriers' control smallness — which the
owner states at the mixed Whitney radius — be read at the three-link chain
of the Casson radius, as `anchored_control_envelopes` demands. -/
theorem P1AFAB1_mixedWhitney_eq_chainCasson (t : HalfLine) :
    chainControlRadius (p1aPreparedCassonRadius η) 3 (by omega) t
      = p1aPreparedMixedWhitneyRadius η t := rfl

/-- **The three-link chain of a control radius is strictly below it.**

`chainControlRadius ε N x ≤ ε x / (4 * N)`, so for `N = 3` the chain is at
most `ε x / 12`, which is strictly below `ε x` because `ε x > 0`. -/
theorem P1AFAB1_chainControlRadius_three_lt (ε : ControlRadius) (t : HalfLine) :
    chainControlRadius ε 3 (by omega) t < ε t := by
  have h := chainControlRadius_le ε (N := 3) (by omega) t
  have h' : chainControlRadius ε 3 (by omega) t ≤ ε t / 12 := by
    convert h using 1 <;> norm_num
  exact lt_of_le_of_lt h' (div_lt_self (ε.pos t) (by norm_num))

/-- **The balanced radius is below the mixed Whitney radius.**

The balanced radius is `stage3WhitneySourceRadius` of the mixed Whitney
radius, and the source radius is below the loop radius, which is below its
own input. -/
theorem P1AFAB1_balanced_le_mixed (t : HalfLine) :
    p1aPreparedBalancedRadius η t ≤ p1aPreparedMixedWhitneyRadius η t :=
  (stage3WhitneySourceRadius_le_loop _ t).trans
    (stage3WhitneyLoopRadius_le_self _ t)

/-- **The balanced radius fits inside the two-link enlargement of the
three-link enlargement of the mixed Whitney radius.**

This is the scale budget `hδ` that
`Stage3MixedWhitneyArcs.anchored_control_envelopes` demands when it is read
at `ε = p1aPreparedMixedWhitneyRadius η`:

```
δ t ≤ chainControlRadius (chainControlRadius ε 3) 2 t
```

with `δ = p1aPreparedBalancedRadius η` and `ε = p1aPreparedMixedWhitneyRadius η`.

The proof is the pointwise monotonicity of `chainControlRadius` in its input
radius, applied twice: `stage3WhitneyLoopRadius mixed ≤ mixed` gives
`chain (loop mixed) 3 ≤ chain mixed 3`, and that gives
`chain (chain (loop mixed) 3) 2 ≤ chain (chain mixed 3) 2`.  The left-hand
side is *definitionally* the balanced radius. -/
theorem P1AFAB1_balanced_le_mixedChain (t : HalfLine) :
    p1aPreparedBalancedRadius η t ≤
      chainControlRadius (chainControlRadius (p1aPreparedMixedWhitneyRadius η) 3 (by omega)) 2
        (by omega) t := by
  have h1' : ∀ z : HalfLine,
      stage3WhitneyLoopRadius (p1aPreparedMixedWhitneyRadius η) z
        ≤ p1aPreparedMixedWhitneyRadius η z :=
    fun z => stage3WhitneyLoopRadius_le_self _ z
  have h2' : ∀ z : HalfLine,
      chainControlRadius (stage3WhitneyLoopRadius (p1aPreparedMixedWhitneyRadius η)) 3
        (by omega) z
        ≤ chainControlRadius (p1aPreparedMixedWhitneyRadius η) 3 (by omega) z :=
    fun z => chainControlRadius_mono_radius h1' (by omega) z
  have h3 : chainControlRadius
        (chainControlRadius (stage3WhitneyLoopRadius (p1aPreparedMixedWhitneyRadius η)) 3
          (by omega)) 2 (by omega) t
      ≤ chainControlRadius (chainControlRadius (p1aPreparedMixedWhitneyRadius η) 3 (by omega)) 2
        (by omega) t :=
    chainControlRadius_mono_radius h2' (by omega) t
  unfold p1aPreparedBalancedRadius stage3WhitneySourceRadius
  exact h3

/-- **The balanced radius cannot pay the envelope budget at its own scale.**

This is the compiled refutation of the route that would have produced a
control diameter at the balanced radius.  `anchored_control_envelopes`
demands, at `ε = δ = p1aPreparedBalancedRadius η`,

```
p1aPreparedBalancedRadius η t ≤
  chainControlRadius (chainControlRadius (p1aPreparedBalancedRadius η) 3) 2 t,
```

but `chainControlRadius ε N x ≤ ε x / (4 * N)` bounds the right-hand side
by `ε x / 96`, and `ε x > 0`.

**Consequence:** the owner's envelope machinery provably has control
diameter only at radii *at least* as large as the prepared Casson radius.
The master must therefore run at the prepared Casson radius, which is what
`Core/BKKPR15_16Stage3_FAB1_PendingMoveWiring4D.lean` does. -/
theorem P1AFAB1_balanced_envelope_budget_refuted (η : ControlRadius) (t : HalfLine) :
    ¬ (p1aPreparedBalancedRadius η t ≤
        chainControlRadius (chainControlRadius (p1aPreparedBalancedRadius η) 3 (by omega)) 2
          (by omega) t) := by
  intro h
  have hb : 0 < p1aPreparedBalancedRadius η t :=
    (p1aPreparedBalancedRadius η).pos t
  have h1 : chainControlRadius (p1aPreparedBalancedRadius η) 3 (by omega) t
      < p1aPreparedBalancedRadius η t :=
    P1AFAB1_chainControlRadius_three_lt _ t
  have h2 : chainControlRadius
        (chainControlRadius (p1aPreparedBalancedRadius η) 3 (by omega)) 2 (by omega) t
      ≤ chainControlRadius (p1aPreparedBalancedRadius η) 3 (by omega) t :=
    chainControlRadius_le_self _ (by omega) t
  linarith

/-- **The carriers' control smallness at the mixed Whitney radius does not
give control smallness at the three-link chain of that radius.**

This is the second half of the same obstruction: `hasControlDiameter_mono_radius`
goes *small → large*, so a bound at `mixed` yields a bound at any radius
`≥ mixed`, and `chain (mixed) 3 ≤ mixed` is strictly the wrong way.  The
statement is the *negative* of the earlier (false) attempt
`P1AFAB1_carrier_small_chainMixed`. -/
theorem P1AFAB1_carrier_small_chainMixed_obstructed
    (η : ControlRadius) (t : HalfLine) :
    ¬ (p1aPreparedMixedWhitneyRadius η t
        ≤ chainControlRadius (p1aPreparedMixedWhitneyRadius η) 3 (by omega) t) := by
  intro h
  have hlt : chainControlRadius (p1aPreparedMixedWhitneyRadius η) 3 (by omega) t
      < p1aPreparedMixedWhitneyRadius η t :=
    P1AFAB1_chainControlRadius_three_lt (p1aPreparedMixedWhitneyRadius η) t
  linarith

end Envelope

#print axioms P1AFAB1_mixedWhitney_eq_chainCasson
#print axioms P1AFAB1_balanced_le_mixed
#print axioms P1AFAB1_balanced_le_mixedChain
#print axioms P1AFAB1_balanced_envelope_budget_refuted
#print axioms P1AFAB1_carrier_small_chainMixed_obstructed

end Poincare4DModern.Core
