# SmoothStage leaf report

Task `LEAD-CX-SMOOTH-LEAVES`, under Claude leadership, 2026-11-13.
All work is contained in the assigned scope. Frozen supplier files were read as inputs.

## Results

- S1 proves the principal-power sector homeomorphism with forward exponent `2/3` and inverse exponent `3/2`, including zero. `endpoint` proves equality on both sector edges. Both maps are real `ContDiffOn` of order infinity on `slitPlane ∩ {u | u ≠ 0}`. The module imports only Mathlib.
- S2 constructs `crossingPatch` from an arbitrary frozen `SeamCollar`, proves its exact source, and proves pairwise `Compat`. Overlapping windows have a unique integer phase translation. Empty overlaps use the same compatibility API with vacuous transition equalities.
- A0 proves closedness of each seam, finite seam indexing, closedness of their union, and disjointness of distinct closed seams. Each block carrier after removing all closed seams is the complement of the finite union of the other closed block images. It is open, and the restricted block inclusion is an open embedding.
- S6 gives `roundedSeam_of_charts`. Crossing charts are the S2 charts. Rim charts and their model source, coverage, height and compatibility facts are parameters. The constructor proves every `RoundedSeam` field. `closedSeam_lift` proves actual seam coverage from the frozen collar fields. `chart_base` supplies compatibility with the base through parent, child and canonical charts using locality.

## S6 residual input

The constructor takes a rim chart family `rim`, its model source sets, and these chart facts.

1. Every rim domain lies in `seamModel`, and its physical source is its image under `C.Γ`.
2. Rim charts cover the depth-zero model rim.
3. Each rim chart height vanishes exactly on `seamModelBoundary`.
4. Rim–rim and crossing–rim compatibility hold.
5. Every combined chart is compatible with the collar parent charts, child charts and child outside canonical chart.

These are the supplied S3–S5 data. Their producers remain the assigned responsibility of the other scopes.
The original `poincare_4d_topological` remains incomplete.

## Official builds

Commands were run from this scope using `python3 environment/build.py <Module>`.
Every receipt binds the exact source snapshot, environment, log and object hashes and records the resource caps.

| Module | Official exit | Receipt under `build/` | Source SHA-256 |
|---|---|---|---|
| `SSLeafPow` | 0 | `SSLeafPow-001.json` | `00c6dbecf2e6a7dc91b64b683a328a6495e398e78c6aeec77b1af1412506c108` |
| `SSLeafCrossing` | 0 | `SSLeafCrossing-001.json` | `f41804c71f6d6fd795e032853b7ffffba2e655ec50c045fce6121b67dbdf86a6` |
| `SSLeafCarrier` | 0 | `SSLeafCarrier-001.json` | `be46589d3b5c26cc7fa4288ba2a6e7bf8c935b7fc9926c04d6407df96e50adc1` |
| `SSLeafFields` | 0 | `SSLeafFields-001.json` | `2306b71b59f17096d88d032c1cdb5464087c84c3fa3063b53746fffaaabb7fc9` |
| `SSLeafAudit` | 0 | `SSLeafAudit-001.json` | `cce1fff00ac091a1e1abd11c811e0a8db705878d7d1eb55105c8ddfceb01818a` |

## Audit

`SSLeafAudit` checks exact public contracts, pins Lean 4.35.0, enumerates every owned declaration in all four leaf modules, and checks safety and partiality flags. Its explicit constant walk follows types, theorem and definition values, opaque values and inductive constructors. Unknown constants, nonstandard axioms, unsafe or partial dependencies and exhaustion of the walk bound throw an error.
Official `SSLeafAudit-001` exited 0 on its first official attempt. Final probe 028 passed. The audit found 97 owned declarations, all safe and total, and checked the complete closure of 81,625 constants. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Seven failed audit development probes were retained in runs 020–023 and 025–027. Run 021 reached the 240-second watchdog. Runs 022, 023 and 025 were stopped during diagnosis. The final implementation caches the computed imported-module-name array, scans declarations once and deduplicates the dependency queue before insertion. The standalone exact-contract probe 024 passed. The bounded final walk finishes with an empty queue.

## Development evidence

- S1 endpoint probe 002 and final Mathlib-only probe 009 passed. Five failed probes 003–007.
- S2 final probe 011 passed. One failed probe 010.
- A0 final probe 015 passed. Three failed probes 012–014, including the 240-second watchdog timeout. Explicit dependent arguments resolved the expensive elaboration.
- S6 final probe 019 passed. Three failed probes 016–018. Probe 018 was stopped after 110 seconds and resolved by explicit Sum indices.

The official proof builds each passed on their first attempt. Source hashes were rechecked against their receipts.

Final verification checked all five official receipts against the current source, source snapshots, logs, objects and environment hashes. Every binding passed.
