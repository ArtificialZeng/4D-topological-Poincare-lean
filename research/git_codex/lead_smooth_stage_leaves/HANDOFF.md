# LEAD-CX-SMOOTH-LEAVES handoff

## S1 complete

`source/SSLeafPow.lean`, Mathlib-only imports. Principal complex powers give the requested sector-to-half-plane homeomorphism, both inverse identities including zero, the endpoint equality, and real smoothness on the punctured slit plane.
Endpoint probe 002 passed. Full final probe 009 passed. Five failed development probes 003–007. Official `SSLeafPow-001` exit 0, receipt in `build/SSLeafPow-001.json`.

## S2 complete

`source/SSLeafCrossing.lean` constructs the crossing `AmbientPatch` directly from the frozen collar. Exact source formula and pairwise `Compat` proved by integer translation. Uses only ε positivity and bound, embedding and injectivity fields. One failed development probe 010, final probe 011 passed. Official `SSLeafCrossing-001` exit 0.

## A0 complete

`source/SSLeafCarrier.lean` proves finite seam indexing, each seam and their union closed, distinct closed seams disjoint, and the requested off-seam open block images and open embeddings. Full final probe 015 passed. Three failed development probes 012–014, including one watchdog timeout at 240 seconds. The timeout was resolved with explicit dependent arguments. Official `SSLeafCarrier-001` exit 0.

## S6 complete, conditional on supplied chart data

`source/SSLeafFields.lean` constructs `roundedSeam_of_charts` from the S2 crossing patches and a supplied rim family, model source/coverage/height facts, and the S3–S5 compatibility facts. It proves all requested `RoundedSeam` fields, including `cover`, `off_others`, `reads`, and `base`. The seam lift and base locality proof are internal.
Final probe 019 passed. Three failed development probes 016–018, including an intentionally stopped 110-second elaboration run. Explicit Sum indices resolved that elaboration cost. Official `SSLeafFields-001` exit 0.

## Audit complete

`source/SSLeafAudit.lean` passed official build `SSLeafAudit-001`, exit 0. It checks exact public contracts, Lean 4.35.0, all 97 owned declarations including generated declarations, and an explicit transitive closure of 81,625 constants. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. Unknown constants, unsafe or partial constants, nonstandard axioms and an unfinished closure walk throw errors.
Final audit probe 028 passed. Seven failed development probes 020–023 and 025–027 are retained. Probe 024 separately passed all exact contracts. Audit enumeration and queue costs were resolved by caching imported module names and deduplicating the queue.

## Delivery

All five official modules passed on their first official attempt. Current source, source snapshots, logs, objects and environment hashes match every official receipt.

| Leaf | Module | Official receipt | Exit |
|---|---|---|---|
| S1 | SSLeafPow | build/SSLeafPow-001.json | 0 |
| S2 | SSLeafCrossing | build/SSLeafCrossing-001.json | 0 |
| A0 | SSLeafCarrier | build/SSLeafCarrier-001.json | 0 |
| S6, conditional chart assembly | SSLeafFields | build/SSLeafFields-001.json | 0 |
| Audit | SSLeafAudit | build/SSLeafAudit-001.json | 0 |

The exact statements are in PLAN.md and the typed contract checks in source/SSLeafAudit.lean. REPORT.md records the residual S3–S5 chart inputs and development history.
The original `poincare_4d_topological` remains incomplete.

