# SAME-Dq original incoming chart-ball barrier

Namespace `Poincare4D.ActualCriticalBeltBarrier`. The four mathematical modules
and Audit compile with pinned official Lean 4.35.0, zero warnings. The scoped
all-owned gate covers 28 declarations, including generated/private names,
using only propext, Classical.choice and Quot.sound; it also rejects owned
axioms, unsafe, partial and implementedBy. Exact current hashes, successful
receipts and logs are in verification.json. No old/reference module was rebuilt.

Pinned suppliers: SAME-chart local complement `90dd70f66` and actual attaching
tube clearance `e109a6dae`. The existing original attaching-tube inverse and
its direction-normalization/right-inverse proofs are reused, not claimed as
new mathematics. No other author's field/calculus source was changed.

## Actual geometric result

`incoming_closedChartBall_in_closed_attachingTube D h_rho h_rhor hcut x hx`
proves, for the SAME original chart D and x in its literal incoming level
`c - handleHeight D`, that membership in the actual closed chart ball gives
an ORIGINAL `w : AttachingTubeDomain D` satisfying

```
||w.1.val|| <= rho
attachingTubeMap D w = x.
```

Its only radius inputs are `0 < rho < handleRadius D` and
`s^2 <= 2*handleHeight D + 2*rho^2`. No desired tube factorization, alternative
chart or altered attaching energy is assumed. The theorem is general in n,k;
the actual consumer specializes it to the required 5-dimensional index-two
chart, whose direction factor is the literal original S1.

The original normal-form equation on the incoming level gives
`||u||^2 = 2h + ||v||^2`. The Euclidean Morse norm splits as
`morseNorm^2 = ||u||^2 + ||v||^2`, hence the closed chart-ball bound gives
`||v|| <= rho`. Positivity of original h and the existing original inverse
reconstruct the unit direction by
`(sqrt ((attachingNormalScale D)^2 + ||v||^2))^-1 * u`, with unit norm proved
in the original attaching-tube producer. Its actual right inverse supplies
the displayed equality on original points.

## Radius, carrier and nonvacuity

`barrierRadius D rho = sqrt (2h + rho^2)` is produced explicitly. Under
`0 < rho < r = handleRadius D`, the proof gives

```
2h < barrierRadius^2 < 2h + 2*rho^2
barrierRadius < chartComplementRadius D = 2*r
barrierRadius < D.R
barrierRadius < D.smoothRadius.
```

These follow from the existing exact identity h=r^2. No extra radius premise
was needed; there is no failing countercondition under the stated inputs.

`closedChartBall D s` is the IMAGE under the SAME original chi of the compact
model set `{y | morseNorm n y <= s}`. It is proved equal to the independently
specified target/inverse-chart condition
`x in chi.target and morseNorm n (chi.symm x) <= s` whenever s<=D.R.
Compactness is proved using a closed-and-bounded model set and chi's actual
continuity on its original source; Hausdorffness gives ambient closedness.
The proof does not confuse the function-space sup norm with the Euclidean
Morse norm: `supNorm_le_morseNorm` supplies the needed boundedness and smooth
chart-ball containment. The WHOLE compact model ball lies strictly inside
`Metric.ball 0 D.smoothRadius`, with an explicit carrier-in-smooth-image
corollary. The carrier is nonempty, and the entire SAME original attaching
circle is proved resident in it through the original zero-section equality.

Only the carrier's intersection with the incoming level is asserted to lie
in the attaching tube. The full ambient ball has a different dimension; no
such full-ball tube inclusion is claimed.

## WHOLE actual old belt is safe

`exists_actual_next_belt_barrier D2 h2 Dq hq B h_epsilon` composes the existing
actual Sard/closed-tube-clearance producer. It outputs the actual small a',
compact whole moved p-belt image, a genuine `0 < rho < handleRadius Dq`, the
above radius inequalities, compactness and closedness of the SAME-Dq carrier,
and disjointness of the ambient range of EVERY movedBeltAtNext point from
that entire carrier. Tube clearance and the radius are outputs here, not
caller-supplied desired avoidance statements. The proof works on the actual
lower attaching level and then embeds that level's whole belt into original W.

This actual consumer retains the previous producer's honest prerequisites:
smooth original P and g, two actual original index-two charts of the SAME g,
the original three-stratum RegularBand, membership of the two true old-belt
and next-attaching energies, the actual SmoothTransportFamily B and positive
epsilon. It does not produce an arbitrary regular band or a crossing map.
The generic `closedChartBall_avoids_cleared_set` separately exposes the
closed-tube clearance premise for downstream reuse.

## Original JointFamily geometry

`joint_closedChartBall_native_interior J q hq h_rho h_rhor` identifies Dq as
the true index-two reindexing of J's actual chart and proves native-interior
containment of the WHOLE ambient carrier using J's original chart-target
interior property. `joint_closedChartBall_disjoint_ends` proves disjointness
from BOTH literal physical ends; separate bottom/top corollaries are also
included. No desired interior/end-protection certificate is supplied.

## Scope

This supplies an actual compact closed barrier and whole incoming belt
avoidance. It constructs no radial-shell/exterior field, complete flow,
critical-level transport, Whitney disk/move, dual system or cancellation.
It does not modify the field lane or assert any final Poincare conclusion.
No source outside this new exclusive directory, shared task state, index or
Git commit was changed.
