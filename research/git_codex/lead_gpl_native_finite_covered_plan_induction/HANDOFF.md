# Literal finite GPL covered-plan induction

Author packet at base `0217c464cd559ac1c7ab45866e0ee2a968893be5`.
The integrated compact-tile packet `d462d92496`, fixed-plan step
`9bc6eb3823` and their earlier suppliers are pinned by source, object
and author receipt hashes in `environment/ORIGINAL-BINDINGS.json`.

- `finiteCoveredPlan_holds` takes the literal original Problem, its
  fixed `OriginalIncidenceCover`, its `OriginalIncidenceCores`, and a
  positive requested tolerance. `protectedCoreTiles_holds` supplies
  the actual initial protected family. The common budget `B` is
  strictly below the closed-core gap, the protected tile gap and the
  requested tolerance. The original cover's gap inequality puts it
  strictly below every fixed plan tolerance as well.
- `coveredPlanPrefix_exists` starts at the literal original map and
  identity ambient and native marking. Stage `j` has the refreshed
  dependent map, immersion, Problem, and cumulative marked state.
  The input indices for step `j` are a disjoint sum of the protected
  tile indices and the dependent disjoint union of all processed
  families' indices. The proof calls `plannedSardStep_holds` at original
  plan `j` with `ε = B / (n + 1)` and `b = j * ε`. It transfers each
  older family with the chosen step's actual refreshed tiles and
  same-field certificate, then adds the actual family returned by
  `OriginalIncidenceCores.tiles_after_plan`.
- `CoveredPlanTrace` stores those actual steps and dependent endpoints.
  `frames` exposes their ordered time-dependent ambient and native
  maps, marking, joint forward/inverse continuity, chart-slice
  smoothness, support and smallness. Its length is the actual number
  of plans processed. The two time-one fold equations identify the
  list's compositions with the exact cumulative ambient and native
  endpoints. The empty cover has identity ambient and native maps.
- Each cumulative support is the literal union of the original plan
  outers in its prefix. The original allowed-region and off-support
  forward/inverse fixation remain fields of the cumulative state.
  Both metric displacement estimates are bounded by `j * ε` at stage
  `j` and are strictly below `B` at the endpoint.
- `OriginalIncidenceCores.covers_current_hit` localizes every real
  terminal intersection by its exact cumulative marking and obtains
  membership in the actual terminal protected or processed tile.
  `PreparedTile.transverse_of_carries` evaluates the stored compact
  parameter pair in its actual chart domains, uses the tile's
  prepared rank at that equality, and applies genuine native
  chart-derivative transfer. The terminal map is literally
  `moved terminal.state.mark.lift f`.

Remaining work is joint time composition of the recorded frames,
chart-smallness of the composite, finiteness of the compact hit
parameter set, and assembly of the global GPL Result.

## Official source-bound verification

Official Lean 4.35.0 accepted GPLCoveredStageStatements-001,
GPLCoveredStages-001, GPLPreparedTileNative-001,
GPLCoveredPlanTrace-002, GPLFiniteCoveredPlan-002 and
GPLCoveredPlanAudit-001. Each final receipt records exit 0 under the
240 s wall, 8 GiB memory and 8,000,000 heartbeat bounds. The final
list projection uses the inductive recursor directly. The audit checks
the exact frozen outcome type, actual supplier uses and the safety
closure of 205 owned declarations (50,775 reached). The only axioms
are `propext`, `Classical.choice` and `Quot.sound`.
