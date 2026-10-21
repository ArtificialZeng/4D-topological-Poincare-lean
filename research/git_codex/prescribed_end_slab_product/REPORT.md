# CX-CODEX2-PRESCRIBED-END-SLAB-PRODUCT

Status: all three exact checkpoints **author compiled**, expanded original-data
consumer and all-owned kernel/std3/safety gate PASS. No named prescribed-field
or flow-compatibility input remains. This is a bounded relative slab result.

## Exact raw result

`PrescribedSlabFinal.nativePrescribedEndSlabProductTarget_holds` takes only the
same original `OriginalMorseData U g f₀ f₁`, `a b`, and original
`RawCancelPair g a b` with its own D/F. It internally produces the cancelled
height h, its `ModifiedWithin`, five-model `MorseStrip` and interior
noncriticality, native smoothness, compact sublevels, original bottom/top
restrictions, closed-band native noncriticality, and equality h=g on a genuine
open neighborhood containing both literal physical ends.

The actual homeomorphism H has domain the **original** lower level `{g=a}`
times `[a,b]` and codomain the **original** closed slab `{g∈[a,b]}`. It has
lower identity, forward/inverse **new h** height coordinates, the original
endpoint level equations, and each separate physical-end membership iff.
For every original lower-level x in either literal physical end, it ALSO has
the pointwise prescribed original-flow formula

```
(H (x,t)).val = data.F.flow (a-t.val) x.val
```

for every t in the closed interval. Thus the lower endpoint uses time 0 and
the upper endpoint uses time a-b. The formula belongs to the SAME H witness
as the height, identity and face clauses. No desired H, new field, successful
cancellation or compatibility certificate is a raw Final premise.

The two raw Targets in `PrescribedEndSlabTarget.lean` were frozen after its
passing Target002, before any Main build. Target001's type errors and exact
source are preserved. The frozen source has remained unchanged.

## Checkpoint 1: actual prescribed field, including an open neighborhood

`PrescribedEndNeighborhood.exists_relative_cancelled_height` consumes the
actual root `NativeOpenEndPair.nativeOpenEndPairTarget_holds` and retains its
open neighborhood. Native smoothness, compact sublevels and closed-band
noncriticality use the previous actual product packet's proved helpers.
The prior cancellation/product producers are preserved and reused.

`old_rate_on_end_band` derives dh(DV)=-1 at the actual physical-end band
points by open differential congruence, native/five field transport and
`physical_end_mem_unitRegion`. `old_unit_open_neighborhood` additionally
constructs an OPEN part of W containing BOTH whole ends: intersect the root
open neighborhood with the complement of the finite closed Morse chart
balls. These balls are compact, lie in native interior charts, and avoid
both physical ends. On this produced open part within the CLOSED h-band,
the original DV has exact rate -1. No arbitrary-neighborhood rate is assumed.

Only the end intersection with the compact closed band is used as a compact
set K. Neither entire physical end is assumed compact. Native tangent-map
smoothness gives a smooth rate rho for the old native field. On its actually
constructed nonzero locus, `-rho⁻¹ • oldDV` is a smooth unit-rate field and
agrees with oldDV in the produced unit-rate region within the band.

`PrescribedFieldPatch.exists_end_cutoff` constructs a real smooth cutoff χ
in `[0,1]`, equal to one on an open neighborhood of K, with compact closed
support inside the constructed good region. The actual regular-band field B
comes from `exists_actual_native_regular_slab_field`, with its old endpoint
regularities supplied by the preceding packet. The patched field is

```
V = χ • normalizedOld + (1-χ) • B.
```

Smooth section extension and addition prove its native smoothness. Convex
linearity proves global height-rate bounds `[-1,0]` and exact band rate -1.
Tangency of oldDV is derived from ORIGINAL F's native curves and physical-end
invariance by differentiating the constant physical height. Linearity
preserves tangency in V. The support is contained in the union of two actual
compact supports. The existing native compact completeness producer supplies
the complete solution family on this same W and V.

`exists_prescribed_field_near` proves that V actually equals oldDV on an OPEN
neighborhood of K, within the closed band. `nativePrescribedUnitFieldTarget_holds`
discharges the frozen raw field Target. `CHECKPOINT1.json` preserves the first
compiled field checkpoint; `CHECKPOINT1_FINAL.json` binds this stronger final
neighborhood version. No Boundaryless W input or instance is introduced here.

## Checkpoint 2: real product and prescribed OLD flow

`PrescribedSlabFlow.native_product_with_prescribed_ends` calls the EXISTING
`native_slab_product_of_complete_family` on this patched field, its actual
complete family, new h and proved rate bounds. The original product/flow
infrastructure is consumed without rebuilding its producers.

For the SAME realization flow Φ, actual unit-rate confinement gives its
closed h-band membership for times `[a-b,0]` starting at the lower level.
End preservation and prescribed field equality make that segment an old-DV
integral curve. `curve_eq_old_on_closed_interval` applies native uniqueness
on the open interval at its midpoint, extends equality to the closed interval
by continuity, and uses the original F flow law to anchor it at time 0.
`realization_flow_eq_old` consequently proves Φ x (a-t)=F.flow (a-t) x.
No old globally linear height formula outside the band is asserted or used.
`CHECKPOINT2.json` binds the passing final flow/product source.

## Checkpoint 3: original carriers and exact consumer

`PrescribedSlabFinal.prescribed_original_slab_product` transports the actual
new-h product through the exact singleton and Icc preimage equalities of
`ModifiedWithin`. These are identity maps of underlying W points, so all
height, inverse, lower identity, old endpoint level, physical face and OLD F
point formulas survive in one H on the literal original carriers.

`nativePrescribedEndSlabProductTarget_holds` calls the actual field producer
and this construction. `PrescribedSlabConsumer` checks both raw consumers
and expands D₀, p/q/D/F/hp/hq/epsilon/good/chart/gap and the ENTIRE output,
including the actual supplied F in the last formula. `CHECKPOINT3.json`
records its passing final consumer build.

## Actual receipts and safety

| Current module | Selected passing receipt |
|---|---|
| Frozen raw Targets and prescribed-field type | `build/PrescribedEndSlabTarget-002.json` |
| Open old-unit and normalized-field neighborhoods | `build/PrescribedEndNeighborhood-005.json` |
| Actual cutoff, prescribed field, native completeness | `build/PrescribedFieldPatch-006.json` |
| Same real product flow and closed OLD F formula | `build/PrescribedSlabFlow-003.json` |
| Original-carrier raw Final | `build/PrescribedSlabFinal-002.json` |
| Two raw and one expanded original-data consumers | `build/PrescribedSlabConsumer-002.json` |
| All-owned/private/generated std3/safety and API provenance | `build/AuditPrescribedEndSlab-001.json` |

The gate checks Target 29, Neighborhood 11, FieldPatch 6, Flow 4, Final 13,
Consumer 4, Audit 0: **67 owned declarations**, including every private and
generated declaration. Transitive axioms are restricted to `propext`,
`Classical.choice`, `Quot.sound`. Owned axioms, unsafe, partial and implementedBy
are rejected. Exact original API module provenance and actual proof-term
consumption of the real cancellation, unit-region, field, native completeness,
native interval uniqueness, slab product and carrier preimage APIs also pass.

All seven selected current-source builds have zero warnings. All **nine**
failed build receipts, full logs and exact attempted source snapshots remain:
Target001; Neighborhood001/002/003; FieldPatch001/002/003/005; Flow001. They
record elaboration, local compactness/type annotations, scalar tangent
conversion, section/structure layout, arithmetic or function-congruence
repairs. No attempt was watchdog-killed or retried unchanged after a kill.
Passing earlier source versions remain preserved as well.

Every build uses the local official **Lean 4.35.0 Release** wrapper with the
240-second and 5 GiB RSS watchdog. Each receipt binds before/after source,
attempted source snapshot, full log, archived environment, wrapper and output
object hashes with actual RSS. `RECEIPT.json` and `MANIFEST.json` are immutable
final seals; `environment/verify_delivery.py` verifies all evidence and refuses
to replace a different existing seal. See `REPRODUCE.md`.

## Provenance and remaining scope

`provenance/ACTUAL_SUPPLIERS.json` binds the actual open-end producer, static
field and prior slab-product supplier to passing source receipts and currently
resolved objects. An older receipt without an object hash is reported as
source-bound only; its missing historical object comparison is not invented.
`RESOLVED_APIS.json` records 11 actual API object resolutions; `READ_ONLY_INPUTS.json`
binds 52 bounded read-only task, predecessor and named field/flow/cutoff inputs.
Every predecessor source AND object still matches its immutable passing receipt.
The predecessor host commit cbdc67f7c, root producer pin 400cd4d3f and dispatch
9c6b0cfd4 are assignment-reported pins; no Git command was run.

There is **no remaining named proof input or model adapter for this bounded
prescribed-end slab Target**. The genuine raw inputs remain a chosen original
RawCancelPair and OriginalMorseData. Pair selection/window scheduling, marked
handle/trace realization and protected gluing beyond this exact boundary
formula, and proper global normalization/assembly remain separate. This packet
does not supply Whitney/DET, geometric 2/3 cancellation, W11, a global same-W
product, or full four-dimensional topological Poincare. Interfaces here remain
Type 0; outer universe transport remains an assembly issue.

Writes are confined to this new exclusive scope. Earlier sources, integration
and other authors are untouched. No Git, models, push or account/API change
was used. Author compilation is ready for the coordinator's checkpoint commit;
it is not a claim of independent mathematical review or integration.
