# LEAD-CX-ROW3-R2 handoff

## Final status

Item 1 is complete. All four exact revision-2 targets are proved in `source/R3v2Transfer.lean`, using the full record equality `r2_spines_eq` and the accepted revision-1 suppliers.

Item 2 is blocked. `r2_torusTransverseOnceTarget_holds` remains unproved. `PLAN.md` records the candidate construction. Officially compiled partial results supply the exact complement-valued torus, compact undeleted support, closed extended-core carrier, and oriented product charts on the root-handle interior.

Item 3 is complete for all supplied declarations. The throwing audit passes 35 owned constants and their 83,286-constant closure, with exactly `propext`, `Classical.choice`, `Quot.sound`.

## Exact geometric boundary

The first missing data are `Row3Geometry.core` and its exact `core_image` and `core_proper` proofs. Core and torus image regularity, smooth rank-two immersion and full regular locus remain open. So do `core_based`, `single` and `other_core`.

`ArbitraryFinite.finitePair` is used by the actual block/cap maps as a topological marked homeomorphism. Compatibility of the constructed product root charts with those maps and the attachment seams has not been proved. A common compatible atlas or actual derivative equations are needed.

`ThreeStageMeridian.coreCircle_face` constrains angles under incidence. The two-parameter uniqueness and real four-dimensional nonzero determinant required by `TransverseSingle` remain open. No field was proved contradictory. No geometric impossibility theorem is claimed.

Geometry construction has stopped at this boundary. The original `poincare_4d_topological` remains incomplete.

## Official exits

- `build/R3v2Transfer-001.json` has exit 0.
- `build/R3v2GeometryTopology-001.json` has exit 0.
- `build/R3v2GeometryCharts-001.json` has exit 0.
- `build/R3v2Audit-001.json` has exit 0.

All receipts match the current source SHA-256 values. No watchdog fired. No official build failed. The source hashes and root-closure counts are in `REPORT.md`.

## Module-by-module record

Transfer passed probe 003 after the dependent-rewrite failure in 002, then official 001.

Topology passed probe 006 after the subtype/proof-elaboration failure in 005, then official 001. Its compiled carrier closedness does not establish a proper plane parametrization.

Charts passed probe 008 after the derivative-API failure in 007, then official 001. Their exact regular locus is the strict interior of both root disks.

Audit passed probes 010 and 011 after 009 rejected an imported core compiler annotation under an extra closure-wide check. The final gate checks all owned annotations, closure safety, unknown constants and precisely the standard-three axioms. Official 001 passed. Probe 004's failed API inspection is also preserved.

## Verification and operational notes

This is author verification using the prepared supplier objects. Independent review remains pending. No module reached its strike threshold.

Early batched read-only inspections exceeded the aggregate 8-KB output cap. This deviation is recorded in `REPORT.md`. All writes stayed in this scope. The prepared environment and all frozen inputs are preserved.
