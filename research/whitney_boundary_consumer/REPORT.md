# Whitney boundary bands → actual BoundaryData → weak move

2026-10-17. Full-bundle author verification by `cell_stretching`.

**FINAL PASS: all 25 complete sources, all 130 explicit public declarations.** The old 22 band sources are byte-identical to `whitney_boundary_realization/PROGRESS.json.whole_source_passed`. The three consumers are freshly built with them in a new empty object directory. No Lean source, environment, canonical project, reference source, or existing PROGRESS file was edited by this gate.

Official toolchain: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.

## Verification result

- 25/25 fresh whole-source compilations: exit 0, **zero diagnostic bytes and no warnings** each.
- `evidence_bundle/AxiomAudit.lean` explicitly imports **all 25 modules**, then queries all 130 public declarations, rather than selected terminals.
- Every one of the 130 reports exactly `propext`, `Classical.choice`, `Quot.sound`; no additional axioms. No unresolved imports or forbidden source tokens.
- The declaration inventory includes definitions, theorems, same-line `@[simp]` declarations, and indented declarations. Private helpers are separately inventoried and kernel-checked as part of the complete source build. There are no structures/classes/instances requiring extra source-declared constructor/projection queries in this bundle.
- Actual recursive import-header sources: **5,356**. Source/config/direct cached object/checker records: **5,407**, unchanged before/after. All exact 25 source hashes also remain unchanged, and all old 22 freeze hashes match.
- Source resolution selects the **old band** `RelativeSmoothGerm.lean`, not the later different Mathlib-foundation module of that raw name. It is freshly rebuilt in the bundle before its consumers.
- Original band and consumer object directories are removed from the compilation import path. All 25 objects are created under `evidence_bundle/objects`; the checker confirms **no author object fallback** for any bundle module.
- Actual session `26293` completed with exit 0. Every absolute compiler command, working directory, duration, exit code, and log size is recorded in `evidence_bundle/verification.json`.

This is an author full-bundle verification, not a claim that all 25 authorship lines received a new independent semantic peer review. The new consumers' separate peer review is recorded independently.

## Complete module inventory

The following is both the import-topological build order and the complete bundle. Rows 1–22 use the frozen band directory; rows 23–25 use this consumer directory. Full source paths, complete SHA256 values, imports, all declaration names/kinds/line numbers, and private helpers are in `evidence_bundle/inventory.json`; `declarations.json` lists every queried public name.

| # | Module | Public declarations | Source SHA256 prefix |
|---|---|---:|---|
| 1 | MovingBoundaryChart | 13 | `7e493525f07c3dd7` |
| 2 | LocalWhitneyCorner | 10 | `cd9099ba7479beb1` |
| 3 | CornerNormalGauge | 6 | `edf11d37ef883aef` |
| 4 | RelativeCornerPatch | 3 | `0a426762c91f801b` |
| 5 | BothCornerMovingChart | 1 | `dad24cc53c5d9e27` |
| 6 | PairedCornerMovingChart | 4 | `18e28e613c012f01` |
| 7 | UpperArcCoordinates | 22 | `9be6d3bf6b3e3bf3` |
| 8 | StationaryBoundaryChart | 13 | `7edd362cf9869beb` |
| 9 | StationaryRemoteExclusion | 7 | `a22ee6d9c3d966f2` |
| 10 | RelativeSmoothGerm | 2 | `7c6fbdeec0712732` |
| 11 | CircularCornerMap | 10 | `d92ff46d95f1bd26` |
| 12 | StationaryCornerGauge | 3 | `9d3b96f1c0bf8c48` |
| 13 | BothBoundaryPatches | 1 | `02b74b9a6a501eb0` |
| 14 | CircularMovingBand | 1 | `bcec1a76b8524838` |
| 15 | NativeCornerJet | 7 | `f00fe2719f1361cf` |
| 16 | CircularStationaryBand | 1 | `3c079ad2d3b30bdf` |
| 17 | WholeStationaryChartClean | 1 | `a9a95c242c917762` |
| 18 | OpenBandGluing | 1 | `9c12e2ad31eed988` |
| 19 | InverseCornerBand | 6 | `0c260b463ec4d251` |
| 20 | BoundaryBandCore | 6 | `12d38a730aefd025` |
| 21 | CleanOpenBandMap | 3 | `bbb904394b794ddd` |
| 22 | ActualBoundaryBands | 1 | `e5cc42f50844b781` |
| 23 | HalfDiskCollarDomain | 2 | `044f1126739657d1` |
| 24 | MovingSourcePatch | 5 | `230f90c72bd30793` |
| 25 | ActualHalfDiskBoundaryData | 1 | `b70dea93c786bffb` |
| | **Total** | **130 = 122 + 8** | |

The exact final consumer SHA256 is `b70dea93c786bffb91a33558e6b5097e3cc507350143046da3cbf532fec3325a`.

## Actual consumer now verified

`Poincare4D.WhitneyBoundaryConsumer.exists_boundaryData_and_move_of_clean_halfDisk_filling` takes the same actual continuous filling d, a smooth boundary germ σ agreeing with d on an open neighborhood of the **whole half-disk boundary**, actual original sheet charts, the clean derivative/sign data and complete stationary boundary fibers, and actual clean half-disk interior. It constructs the previously missing `FiniteWhitneyCancellation.BoundaryData (range f) g`, then **immediately consumes `D.exists_move`**.

The data's disk equals the supplied d at every point of its enlarged base. The whole moving source patch is actually constructed in the original chart, and its range lies in that chart's source. The normal map's zero-section, entire stationary inverse-image condition, interior avoidance, open source patch, and full moving parameter equality are proved. The resulting continuous weak move is compactly supported in that patch and has the exact final intersection iff.

This does not construct a Whitney filling or its normal boundary germ from arbitrary original paired intersections. The actual paired arcs, smooth boundary germ and matching chart data, clean interior after clearing, and geometric tangent/sign/fiber conditions remain explicit inputs; no claim of the complete original four-dimensional theorem is made. The historical 22-source PROGRESS file was deliberately left unchanged, as requested.

## Reproduction and retained evidence

From the workspace root:

```text
python3 research/whitney_boundary_consumer/verify_bundle.py
```

Evidence directory: `research/whitney_boundary_consumer/evidence_bundle/`.

- `verification.json`: final PASS, complete source hashes, query names/counts, per-file counts, command records, exact scope.
- `inventory.json`, `declarations.json`, `source-freeze-input.json`: complete input inventory and all public/private declaration locations.
- `AxiomAudit.lean`, `all-public-axioms.log`, `axioms-by-declaration.json`: all 25 imports and all 130 results.
- `<Module>.log`: one log for every complete source build.
- `environment.json`: exact independent object path, source resolution order, and cached external prerequisites.
- `source-hashes-before.json`, `source-hashes-after.json`: all 5,407 recorded hashes.
- `fresh-object-hashes.json`, `objects/`: 25 newly built object hashes and objects.
- `status.json`: terminal completion status.

Seven direct external modules use already built cached objects: ActualArcWholeMove, BoundaryWhitneyMove, EndpointGermPatch, EndpointPairCharts, FiniteWhitneyCancellation, SingularWhitneyMove, WholeMatchedArc. Their actual sources are included in the recursive header-source record and their direct objects are hashed. **Their transitive objects are not rebuilt**, so this is not a full repository or full transitive-object clean build.
