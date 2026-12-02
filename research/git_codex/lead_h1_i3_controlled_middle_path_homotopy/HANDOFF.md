# H1 I3 controlled middle path homotopy

Author base `e2f0e103080a53f05463958f5595e504a92dc87e`.
Accepted strict-lower integration `17115632a187ffd84cb8ba3bd7f6dad2c505321f`.

## Proof interfaces

The terminal theorem is
`Poincare4D.H1.Handle.I3Middle.finite_strict_lower_middle_replacement`.
It takes the same original `R,m,b,X,N,s,p,q,γ,δ,Δ` and their three
original range hypotheses. It instantiates
`finite_strict_separated_lower_paths` directly and returns those same
witnesses `F,lower,ηL` with their original clauses.

For every selected `L = lower i` and `0 < a < d < 1`, it supplies
a finite collection of native chart windows and an open neighborhood
`D.neighborhood` of `L.toContinuousMap` in the compact-open topology.
A replacement path `L'` with the same endpoints in that neighborhood,
equal to `L` off `Icc a d`, has an actual `H : L.Homotopy L'`.
The entire track lies in literal old `X ∩ H1.band R m b` and in
`{w | N.c < N.ρ w} ∩ H1.band R m b`. At every time and every
non-tip path parameter the track lies in `interiorStratum U`.
It is fixed off `Ioo a d`, including both seams. The final
lower range meets the literal upper range exactly at the original
new feet.

The two stored composites are pointwise in their respective sets.

- `(ηL i).trans H` stays in old `X ∩ H1.band R m b`.
- `((ηL i).trans H).symm.trans (I3Collar.whiskerHomotopy (F.left i)
  (F.right i) (Δ i))` stays in the same band and reaches the literal
  upper path.

[Terminal proof](source/H1I3ControlledMiddlePaths.lean)

## Chart seams and closeness

`native_middle_windows` identifies the physical interior with the native
manifold interior and uses `exists_interior_coordinates` there. It
places every coordinate ball inside the literal strict physical interior
intersected with the original band. Each chosen window retains its
coordinate map, radius, exact region, target-ball inclusion, and affine
interpolation formula. A closed parameter support reads into that
one chart, and the continuous mask equals one on its smaller open core.
The compact modified interval supplies a finite cover by these cores.

A common connector starts at the original path and is extended by
finitely many masked chart blends. Each extension shrinks the open
graph neighborhood using compactness of the time interval, so wherever
its mask is supported, the replacement point and all earlier reads lie
in the same convex window. The local join is the literal affine
interpolation in that window. On a zero-mask frontier it equals the
earlier read, giving the exact continuous seam. The diagonal is fixed
through every stage. At the last time, any core with weight one reaches
the replacement point, and further stages keep it there.

The open compact-open neighborhood tests this same graph domain at
each point of the compact interval. Equality outside the closed interval
extends to the two seam points because the equality locus is closed.
This gives the homotopy fixed on the complete unchanged ends.

[Chart windows](source/H1I3MiddleWindows.lean)
[Finite connector stages](source/H1I3MiddleControl.lean)
[Compact-open neighborhood and homotopy](source/H1I3MiddleHomotopy.lean)
[Actual strict physical region](source/H1I3NativeMiddle.lean)

## Next input

The class-preserving bridge accepts a sufficiently close middle path
from a later approximation theorem. Construct that approximation,
matched tangent germs, and the actual admissible smooth circle and
collar in subsequent work.

## Provenance and build evidence

The seven strict-lower supplier sources, source snapshots, objects and
receipts match the author artifacts. The source, snapshot, and receipt
bytes were checked against integration
`17115632a187ffd84cb8ba3bd7f6dad2c505321f`. The scoped path has 24 roots
and 41,361 relative artifact names with no overlapping names.
The qualified native `InteriorCoordinates` object and its reference
source are pinned by hash. [Supplier pins](environment/supplier_pins.json)

The audit verifies the exact expanded all-time track and terminal
signatures, the supplier module identities, and the actual proof arcs
from finite native windows through the seam, compact-open and
composition proofs. Its full kernel walks from both results visit
56,631 declarations. The only axioms at either root are `propext`,
`Classical.choice`, and `Quot.sound`. The six stock `Init` runtime
implementations are outside the kernel closure.
[Audit source](source/H1I3ControlledMiddleAudit.lean)
[Official audit log](build/H1I3ControlledMiddleAudit-001.log)

Pinned Lean 4.35.0 was used with live memory sampling, 240 seconds,
8 GiB, and 8 million heartbeats. No guard fired. The first window build
also exited 0 and is retained. The second exports the coordinate map,
target ball, and affine read as window fields. Earlier elaboration
probes are retained. The generic closed-seam lemma has an
unused-order-hypothesis lint warning.

| Module | Passing probe | Official receipt | Exit |
| --- | --- | --- | ---: |
| H1I3MiddleWindows | 005 | [002](build/H1I3MiddleWindows-002.json) | 0 |
| H1I3MiddleControl | 003 | [001](build/H1I3MiddleControl-001.json) | 0 |
| H1I3MiddleHomotopy | 003 | [001](build/H1I3MiddleHomotopy-001.json) | 0 |
| H1I3NativeMiddle | 001 | [001](build/H1I3NativeMiddle-001.json) | 0 |
| H1I3ControlledMiddlePaths | 001 | [001](build/H1I3ControlledMiddlePaths-001.json) | 0 |
| H1I3ControlledMiddleAudit | 001 | [001](build/H1I3ControlledMiddleAudit-001.json) | 0 |
