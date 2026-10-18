# Actual normal-loop and peripheral comparison

This frozen batch proves a geometric comparison needed for the single-kink
`GlobalSelfPlumbing` model. It does not define a preferred longitude or assert
that the original four-dimensional Poincaré endpoint is complete.

## Verified sources

| Source | Public declarations | Result |
| --- | ---: | --- |
| `NormalLoopClassification.lean` | 4 | Native normal winding classifies based loops in the actual punctured normal disk. |
| `BoundaryNormalHomotopy.lean` | 4 | Equal winding, with a common actual basepoint, gives a nonvanishing homotopy on the actual outer source circle. |
| `ActualPeripheralHomotopy.lean` | 7 | The actual outer-mark parallels are closed embedded circles in the complement of the whole actual core; normal homotopies give homotopies there. |

All definitions are in `Poincare4D.ChildNormalLoop`. Import in the table order.
There are no additional raw research dependencies.

The principal statements are:

* `normalWinding_eq_iff_homotopic`: for any actual basepoint in
  `FramingInvariant.PuncturedDisk r`, equality of the native winding integers
  is equivalent to based path homotopy. The radius is not assumed contractible:
  its actual interval factor is contracted in the proof.
* `exists_outer_boundary_homotopy_of_winding_eq`: constructs an actual
  `C(unitInterval × sphere (0 : Plane) 3, Plane)` which never vanishes and has
  the two specified outer-circle endpoint maps.
* `peripheralParallel`: the literal graph
  `outerMark negative (circleCoordinate.symm θ, (α θ).val)` in the actual core
  complement.
* `peripheralParallels_homotopic_of_winding_eq`: constructs its homotopy in
  that complement. The outer base coordinate stays fixed throughout.

The peripheral implication is a forward construction. No converse about
arbitrary homotopies in the ambient complement, ambient isotopy, unique
preferred framing, parent Kirby zero framing, or finite-kink extension is
asserted.

## Reproducible evidence

`source-freeze.json` records the three final proof-source hashes.
`evidence/verification.json` records the official Lean 4.35.0 author check:
fresh compilation of all three complete sources, all 15 public axiom queries,
zero warnings, only `Classical.choice`, `Quot.sound`, and `propext`, 4,984 actual
import-header sources, and 5,021 unchanged tracked hashes. No `sorry` or added
axiom occurs. The commands and complete axiom-query source are retained there.

Independent review also passed, without source edits:
`../child_preferred_longitude_peer_review/REPORT.md` and
`../child_preferred_longitude_peer_review/evidence/verification.json`.
It freshly checked all three sources and all 15 declarations, with the same
4,984 import-header sources and 5,022 unchanged tracked hashes.

Run `python3 verify.py` from this directory to reproduce the author gate using
the installed official toolchain and the stable project dependency path.
It writes only this directory's author evidence and objects. The independently
reviewed proof sources remain frozen.

`AUDIT.md` separates these verified comparisons from the remaining geometric
preferred-longitude and relative-intersection obligations.
