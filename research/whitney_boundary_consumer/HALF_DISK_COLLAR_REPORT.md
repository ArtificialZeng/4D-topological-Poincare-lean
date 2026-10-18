# Half-disk collar domain — final author result

`HalfDiskCollarDomain.lean` is frozen at SHA-256
`044f1126739657d10f2289f8af1f2f39302b882bb5c2f1690fc221de60629417`.

The public definition `Poincare4D.WhitneyBoundaryConsumer.halfBoundary` is the literal complete diameter and upper semicircle, including both corners. The private rational inverse `t = Re(z)/(1+Im(z))` proves that its zero section is exactly the union of the existing `movingZero` and `stationaryZero`; this equality is not an extra premise.

The public theorem `exists_halfDisk_collar_domain` takes an open actual band domain `O` containing those two complete zero arcs and any open base neighborhood `J` containing the half-boundary. It constructs **one fixed** open `B ⊆ J` and **one** `a > 0`. For every `0 < η ≤ a`, it proves all three conclusions:

- `B × ball(0,2η) ⊆ O`;
- every point of `BoundaryWhitneyMove.Base η` satisfying `normSq z = 1` or `Im z = 0` lies in `B`;
- `Base η \ B` lies in the strict half-disk `‖z‖ < 1`, `0 < Im z`.

The normal-width bound uses the native compact tube lemma on the exact zero section. The outer-continuation control uses the strictly positive continuous defect `max (‖z‖ - 1) (-Im z)` on a compact bad set. The fixed `B` and all-smaller-η quantifier permit a later independent minimum with other geometric bounds.

Official Lean 4.35.0 fresh whole-source compilation succeeded with an empty diagnostic log; both public declarations were queried and use only `propext`, `Classical.choice`, and `Quot.sound`. Direct same-directory compilation session `59625` and fresh evidence session `73243` both ended with exit code zero. The source, selected immediate band/core source-and-object dependencies, and unchanged parent environment hashes agree before and after the short gate. Existing transitive Mathlib/reference caches were reused; this is not a full recursive dependency rebuild or an independent peer review.

Evidence: `half-disk-collar-evidence/verification.json`, `half-disk-collar-evidence/AxiomAudit.log`; freeze manifest: `half-disk-collar-freeze.json`. The same-directory `HalfDiskCollarDomain.olean` is available to the assembly consumer. This result supplies the uniform geometric domain selection; it does not itself assert construction of `BoundaryData` or the final Whitney move.
