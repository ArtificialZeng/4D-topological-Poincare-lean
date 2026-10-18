# Actual complete dumbbell boundary coverage

Author: root. Independent review pending.

The one source is frozen at SHA256 `f7dc06bd58eb66a9121bce44d4b6308e2599f644e036e3c7a686e58e52bfeeb5`.
Official Lean 4.35.0 freshly compiled the entire source with exit 0 and empty diagnostics.
All four public declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
Actual import headers cover 5732 sources; 5768 tracked source/config/checker hashes remain unchanged.
There are no forbidden tokens or unresolved imports. See `evidence/verification.json`.

The terminal `frontier_cases negative x hx` classifies every point of the actual ambient
frontier of the same `sphereBall` into an original foot boundary point outside the entire
closed attaching disk, an original attaching circle point, or an original tube point at
strictly interior time with normal parameter on the entire original boundary circle.
No coverage, local-flatness, or coordinate hypothesis is added.

A foot on the union frontier cannot be an interior point of that foot, because its
ambient interior lies in the union interior. The genuine ambient whole-foot chart
then forces the original co-core parameter to satisfy `boundaryPredicate`.
For tube points, the previously established whole frontier criterion yields the exact
normal norm. Time zero and one are sent to the actual corresponding attaching circle
by literal endpoint formulas; all remaining times are strictly between zero and one.
For foot points in the attaching disk, the same endpoint formulas and actual tube
frontier criterion force the original disk parameter onto its circle, ruling out a
missing seam-disk-interior case. Both signs, both feet, all circle phases, and all tube
times are covered.

This supplies exhaustive case analysis for the three real ambient chart constructions.
It does not itself assemble the three charts or produce a global bicollar, marked
Kirby identification, Casson recognition, or the original four-dimensional theorem.

Reproduce with `python3 research/dumbbell_boundary_cover/verify.py` from the project root.
