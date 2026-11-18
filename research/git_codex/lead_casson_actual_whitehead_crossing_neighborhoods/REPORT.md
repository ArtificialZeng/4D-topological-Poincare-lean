# Actual signed Whitehead crossing neighborhoods

The two original Whitehead crossings now have disjoint open neighborhoods in `SignedPrototypeCoreComplement b`, the literal deleted-core space from `9eed431a87`. For each sign `u = ±1`, the neighborhood is homeomorphic to an open product box with its two straight wires deleted. The physical coordinate formulas identify the original core with the wires pointwise and extend its source marks to the four cut faces of the closed square.

- `ActualWhiteheadCrossingIsolation` removes the compact image of every source phase outside the two original open branch rooms. The original exact two-point fiber ensures the complement contains the chosen crossing. On their complete rooms, the straight and hook branches stay at physical depths `(if b then -u else u)/4` and `0`, respectively.
- `ActualWhiteheadCrossingBase` straightens the hook using `X = x - (15/128 + spanCap(4y))` and centers the other coordinate at `Y = y - u/8`. For each sign it constructs a positive radius `δ < 1/8` whose whole closed square lies inside the clean base and the original angular and hook coordinate rooms.
- `ActualWhiteheadCrossingFibers` proves the complete original phase fiber for every point of that closed square. The straight axis read is `annularStraightPhase u (r* + X)` and the hook axis read is `annularHookPhase (arcsin (4*(Y+u/8)))`. The two open annular squares are disjoint.
- `ActualWhiteheadCrossingPair` constructs the actual ambient homeomorphism using those corrected base coordinates and the physical imaginary coordinate. Its inverse stays strictly inside the original radius-two torus.
- `ActualWhiteheadCrossingWires` identifies the physical core at every point of the box, with original marks on the complete closed arcs. Under the chart the two wires are `{(X,0,(if b then -u else u)/4)}` and `{(0,Y,0)}`. The chart restricts to a homeomorphism of the deleted pairs.
- `ActualWhiteheadCrossingComplement` expresses this chart on the actual original `SignedPrototypeCoreComplement b` subtype, preserving its source marks. `original_two_crossing_neighborhoods` supplies both disjoint open local charts simultaneously from the original tube data.

The next marked group calculation can split each box at a small open interval around the midpoint of the two wire heights. Its overlap contains neither wire. Each single-wire subbox can be read as an interval times a punctured rectangle. A based van Kampen calculation with the marked access paths still needs to be supplied, followed by the path comparisons to the original exterior and its peripheral torus. The Wirtinger relations, the outer meridian's infinite order and Casson shrinking remain open in Lean.

## Verification

The original annular sources are pinned at `a3678847f5`. The original core exterior deformation is pinned at `9eed431a87`, the actual exterior parameter comparison at `c9aa4d6c47`, and the original zero tube parameter at `932453100a`. The bounded author environment uses Lean 4.35.0, 240 seconds, 8 GiB, and 8,000,000 heartbeats. The exact source pins and compiler dependency bindings are recorded in [VERIFICATION.json](VERIFICATION.json).

Seven final source-bound Lean compilations completed with exit 0 and zero warnings. The Lean audit checked nine types, ten actual supplier uses, all 142 owned declarations, and a closure of 20,157 declarations. The closure uses `propext`, `Classical.choice`, and `Quot.sound`. Independent source review and independent compilation remain open.

| Module | Time | Peak RSS | Live RSS samples |
| --- | ---: | ---: | ---: |
| `ActualWhiteheadCrossingIsolation` | 5.92s | 3.66 GiB | 55 |
| `ActualWhiteheadCrossingBase` | 6.12s | 3.66 GiB | 57 |
| `ActualWhiteheadCrossingFibers` | 5.60s | 3.66 GiB | 52 |
| `ActualWhiteheadCrossingPair` | 8.43s | 3.66 GiB | 78 |
| `ActualWhiteheadCrossingWires` | 8.25s | 3.63 GiB | 76 |
| `ActualWhiteheadCrossingComplement` | 7.02s | 4.32 GiB | 65 |
| `ActualWhiteheadCrossingAudit` | 9.15s | 4.40 GiB | 85 |
