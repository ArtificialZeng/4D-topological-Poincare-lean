# Actual local flowboxes for the marked boundary circle

Source: `formal435/Poincare4D/BoundaryLocalFlowbox.lean`, namespace
`Poincare4D.BoundaryLocalFlowbox`. The 92 previously frozen modules and
the aggregate are unchanged. The phase windows come from the separately
verified `BoundaryPhaseCoordinates` module; they are actual circle
exponentials on strict real angle windows, with proved inverses.

## Actual ambient shear

`Coordinates = ℝ × ℝ × ℝ`, with input `(t,u,v)` and output
`(sigma,theta1,theta2)`. Define

```text
g(t) = π−t + 2 max(t−π/2,0) − 2 max(t−3π/2,0),
sigma = (g(t)+u−t)/2,
mu    = (g(t)+u+t)/2,
theta1 = mu+v, theta2 = mu−v.
```

`shear` is a genuine homeomorphism of the whole ambient real
three-space. Its actual inverse is

```text
mu = (theta1+theta2)/2,
t  = mu−sigma,
u  = mu+sigma−g(t),
v  = (theta1−theta2)/2.
```

Both inverse identities and both continuity statements are proved.
The `max` graph is used as a continuous graph, without pretending it is
smooth. `graph_left`, `graph_middle` and `graph_right` prove its exact
three affine pieces and their matching values at the two joins.

## Actual open transverse domain and map

Write `gap=R−r`, where `R=1/4` and `r=1/8`. The explicit open box has
`sigma∈(-gap,gap)` and two angle offsets in `(-π,π)`. `angleShift c d`
subtracts the two selected angle centers. `flowDomain c d` is the full
inverse image of that strict box under the actual shifted shear.
`isOpen_flowDomain` proves it is open in the actual ambient `ℝ³`.
`flowCoordinates` is an actual homeomorphism onto the product of those
three strict intervals.

`angleChart c d` applies the actual phase-window maps to the two angle
coordinates. `flowbox negative c d` then composes this map with the
already proved `LocalPlumbingBoundary.boundaryChart`. Consequently
`isOpenEmbedding_flowbox` is proved by composition of actual open
embeddings and the constructed restricted homeomorphism. Neither an
open chart nor an injectivity result is a model field.

`physicalFlow_formula` and `flowbox_physical` give the **full transverse**
physical formulas, for all allowed `(t,u,v)`, not just the core:

```text
a = r+max(sigma,0), b = r+max(−sigma,0),
physical point = (a exp(i theta1), b exp(i theta2)).
```

The angular centers cancel the shifts exactly. The two nonzero
transverse coordinates remain in this formula. `positiveFlowbox`
is separately an actual open embedding of the strict real box, with
un-sheared sigma and two angle windows centered at `π/2`.

## Exact old path formulas, including both negative joins

The negative flowbox uses angle centers `(π,π)`. The actual old three
path segments have these explicit zero-section time parameters:

```text
leftRadial(s):       t = π/2 − gap(1−s),
phasePath(s):        t = π/2 + πs,
rightRadial true(s): t = 3π/2 + gap s.
```

`physicalFlow_leftRadial`, `_phasePath` and `_rightRadial` prove the
physical coordinate equalities with the **existing actual Path**
segments. The phase identity uses the actual exponential addition
formula; the right radial identity includes actual complex conjugation
in `signedSwap true`, not merely equality of radii. The three
`zeroSection_*` theorems prove their exact equalities in the actual
global boundary subspace through the real local quotient inclusion.

`left_zero_mem`, `phase_zero_mem`, and `right_zero_mem` prove membership
in the genuine open source. The phase statement includes both endpoints,
so both negative graph joins are in this one actual flowbox. The two
outer port endpoints are correctly excluded by strict sigma bounds.

For the positive sign, `positive_zeroSection_leftRadial` and
`positive_zeroSection_rightRadial` prove the corresponding exact original
path formulas on the straight sigma zero section; no constant middle
path segment is introduced.

The final requested coverage theorems are

```text
localBoundaryPath_false_mem_range t (0<t) (t<1),
localBoundaryPath_true_mem_range  t (0<t) (t<1).
```

They cover the complete actual local path away from its two ports,
with the original `Path.trans` speed unchanged. Their proofs split the
actual concatenated path ranges, use the already proved path injectivity
to exclude only the two port parameters, and supply explicit witnesses
from the exact zero-section formulas. The negative phase segment,
including its joins, is fully included. No reparametrized replacement
curve or assumed local-flatness field is substituted for the old path.

## Scope and verification

This provides actual local product coordinates and their complete
transverse formulas around the local parts of the marked boundary
circle. The two port endpoints are handled by separate actual port
flowboxes. This module does not assemble a periodic product map around
the entire circle, prove a solid-torus neighborhood or uniform disk
radius, compute return transport, or compare any framing with the
required zero framing. Equal central sections alone do not discharge
the future overlap and periodic-closing obligations.

`lake build Poincare4D.BoundaryLocalFlowbox` completed 3427 jobs with
exit 0 and zero warnings on Lean 4.35.0-rc3. All 69 public declarations
are checked in `AxiomAudit.lean`. Only `propext`, `Classical.choice`,
and `Quot.sound` occur, without `sorryAx`. The frozen source hash and
exact metadata are in `verification.json`; raw evidence is in
`build.log` and `axioms.log`.
