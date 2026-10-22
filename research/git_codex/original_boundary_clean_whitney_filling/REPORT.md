# Original A/D boundary-clean generic Whitney filling

The exact CP1–CP3 contract is proved and author-compiled. Public entry point:
`Poincare4D.OriginalBoundaryCleanWhitneyFilling.originalBoundaryCleanWhitneyFinal`
in `source/BoundaryCleanWhitneyConsumers.lean`. It constructs a boundary-clean
generic immersed filling from the same original A/D inputs, with actual finite
isolated double-point data and both original sources of every self-pair in the
literal source interior. Root may independently review this substantive packet.

The raw inputs are unchanged: native smooth4 ambient `X`, original normal
sphere-product charts and `a,b`, original `A : TubeArcData`, original continuous
`D : ClosedDisk → X` and its old circle boundary equation. The raw prefix of
each frozen target is token-identical to the sealed
`originalRawNoTripleWhitneyFillingTarget`. There is no added proper-boundary,
finite curve family, successful avoidance, framing or smoothing premise.
There is no ambient `Boundaryless` assumption.

## CP1: actual original curves and protected geometry

The two curves are defined explicitly for all real parameters:

```text
boundaryCurves 0 t = planeCoordinates.symm (t, 0)
boundaryCurves 1 t = planeCoordinates.symm (t, t * (1 - t)).
```

`boundaryCurves_contDiff` proves genuine global real smoothness by polynomial
operations and the actual continuous linear source equivalence. The original
closed interval is only used for their frontier/range laws. The two curves
cover the entire actual lens frontier, including both corner vertices, using
the existing `frontier_lens_edges`. No curve injectivity is assumed or needed.

For the actual original no-triple map `d` and its same `C/K` embedding, set
`S = planeCoordinates ⁻¹' lens`, `P = planeCoordinates ⁻¹' K` and
`U = (planeCoordinates ⁻¹' interior lens) \ P`. The proof derives compactness
of `S`, openness of `U` and `U ⊆ S`. Every point of `S \ U` lies in `P`:
a noninterior lens point lies in the frontier, hence in `interior K`.
The same `d` agrees with the same embedded `C|K`, which proves injection on
`S \ U`. Each original boundary curve on `[0,1]` lands in that protected set.
`OriginalBoundaryPreparedCore` produces all these facts from original A/D,
retaining all previous no-triple/generic filling conclusions and choices.

## CP2: actual avoidance and unchanged open collar

`BoundaryCleanStep` consumes the actually compiled support producer
`ActualFiniteProtectedCurveAvoidance.finiteProtectedCurveAvoidanceTarget_holds`
on this `d/S/U` and the actual two curves. Its `FiniteProtectedCurveTarget-003`
and `FiniteProtectedCurveFinal-002` successful receipts match their current
sources and compiled objects and are locally snapshotted. The producer was
not assumed while live: CP1 was completed and sealed first, then the actual
supplier environment was added and used. The task-local `SUPPLIERS.md` did not
exist at initial read; the exact source/module path named in TASK.md was used.

The actual supplier preserves rank, target-native interiority, native
self-transversality, absence of triples, and actual finite pairs/swap/images.
It gives a genuine `RelativeReplacement d β U`. Whole-frontier coverage by
the two original curves upgrades its curve conclusion to

```text
∀ z ∈ planeCoordinates ⁻¹' frontier lens,
  ∀ y ∈ planeCoordinates ⁻¹' lens, β z = β y → z = y.
```

This is against the entire actual compact source, including the two vertices.
It is not merely pairwise injection along the boundary curve.

`OriginalBoundaryCleanCore` preserves the exact original choices `C/E/F/N/K`.
The supplier homotopy is fixed outside `U`, hence on the whole preimage of
`K`, so the new map equals the same `C` there. The original left/right
parametrizations follow from the same original collar equations. The genuine
old and new homotopies are concatenated using the existing
`ContinuousMap.Homotopy.trans`; their restrictions agree at the actual middle
map. The result starts at the actual produced `F` and remains fixed for all
times on the **open whole-frontier neighborhood** `interior K`. No open-collar
homotopy from `D ∘ E` is invented from the old circle boundary equation.

## CP3: actual source interiors and rebuilt isolated packet

`boundary_clean_selfPairs_interior` proves both points of every actual
self-pair lie in `planeCoordinates ⁻¹' interior lens`. A self-pair source in
the frontier would contradict the CP2 whole-boundary injectivity law.
`coordinate_preimage_interior` proves the actual set equality

```text
planeCoordinates ⁻¹' interior lens = interior (planeCoordinates ⁻¹' lens)
```

using the actual source homeomorphism. Source interior is thus proved
separately from the retained target-native interior condition.

The sealed actual `finite_isolated_double_point_packet` is rerun for the new
boundary-clean `β`; old packet data for a different map is not reused as if
unchanged. This gives actual swap-pair/target-image representatives, pairwise
disjoint target neighborhoods, two actual original source branches, supplied
simultaneous coordinate-axis normal forms, and compact no-hidden-sheet
exclusion on the whole `S`. Both original source points of every chosen
representative are proved to lie in literal `interior S`. All preceding raw
filling conclusions, original choices, exact edges and open-fixed homotopy
remain outputs of the full expanded final target.

## Checkpoints and verification

| Checkpoint | Actual compiled gate | Owned declarations |
| --- | --- | ---: |
| CP1 | `build/AuditBoundaryPrepared-001.json` | ALL15 |
| CP2 | `build/AuditBoundaryClean-001.json` | ALL19 |
| CP3 | `build/AuditBoundaryCleanWhitney-001.json` | ALL26 |

All 17 owned modules have successful source-bound final receipts and objects.
The final all-owned audit covers every declaration of the 14 target/proof/
consumer modules, including six generated declarations; there are zero private
declarations. All three audit modules introduce zero declarations. Transitive
axioms are limited to exactly the allowed std3 set `propext`, `Classical.choice`,
`Quot.sound`. Owned axioms, unsafe constants, partial definitions and
`implementedBy` are rejected. Three literal expanded original raw consumers
and the explicit actual supplied-geometry consumer compile. The final gate
also prints the full final target, expanded raw consumer, supplied-geometry
consumer and both source-interior lemmas.

The official compiler is Lean 4.35.0 Release, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, binary SHA-256
`d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
The unchanged bounded wrapper uses `autoImplicit=false`, 8,000,000 heartbeats,
240 seconds and 5 GiB RSS. There were 19 actual Lean attempts, two failures,
and no watchdog kills. Maximum observed RSS: 4,398,317,568 bytes.

Both failures remain as exact source snapshots, logs and JSON receipts:

- `ProtectedBoundaryPreparation-001` needed explicit coordinate membership
  goals when applying `interior_subset` to preimage sets; 002 compiled.
- `OriginalBoundaryCleanWhitneyCore-001` needed `Set.mem_prod` in the final
  literal source-interior simplification; 002 compiled.

`BoundaryCleanTarget.lean` contains all three frozen raw targets. Its sole
successful compilation precedes the first new proof compilation; its hash
remains frozen. CP1 stays sealed with its historical environment, while
CP2/CP3 bind the extended actual supplier environment. Every receipt is checked
against its own archived configuration. All ten named API modules are pinned
by source/object/success receipt hashes and local snapshots. The immediate
predecessor's entire 182-entry manifest remains unchanged.

`environment/verify_delivery.py` checks those bindings, exact raw input-prefix
and consumer comparisons, all historical attempts, module resolution,
dependency build order, checkpoints, official binary identity and all-owned
std3/safety output. It writes `verification.json`, `MANIFEST.json` and
`MANIFEST.sha256`. No predecessor/foreign source edits, dependency rebuild,
Git operation, model dispatch or push were used. Reported host commit IDs are
recorded provenance; the worker did not run Git to inspect them.

## Honest remaining DAG

All CP1–CP3 clauses of this exact contract are closed, including the former
boundary-clean/source-interiority gap. This is a boundary-clean generic
**immersed** filling. Prescribed Whitney framing and embedded/disjoint Whitney
disks remain; so do DET and sheet clearing, Whitney moves, geometric handle
cancellation/M3, the same-`W` product construction and the original
Freedman/Poincare theorem. None of those conclusions is claimed here.
