# Compact prepared tile families for the original GPL cover

Author packet at base `c2b54fc457bb55f5894bd79ec27ab956056a3d94`.
The original fixed-plan step and finite incidence cover
`9bc6eb3823a916d01993cc64707eac8839e57aa1` and their suppliers are pinned
in `environment/ORIGINAL-BINDINGS.json` with source, object and author
receipt hashes.

- `originalIncidenceCores_holds` refines an already chosen finite original
  incidence cover. Each compact core lies in its named original plan
  inner and the additional compact component lies in the original
  prepared open. Interiors of the cores cover the compact original
  incidence image. The positive minimum of the original pair distance
  on the compact window pairs outside these interiors supplies a new
  near-incidence gap. `OriginalIncidenceCores.localizes_hit` applies it
  to the stationary endpoint of an actual marked hit.
- `plannedCoreTiles_holds` and `OriginalIncidenceCores.tiles_after_plan`
  consume the selected actual step, its terminal cumulative mark and
  the original closed core. They use the current literal chart reads
  on the immutable original first compact subpieces and the original
  second pieces restricted to the closed core. Each tile has the whole
  product of the two compact chart images. Preparation comes from
  the actual terminal native transversality in the larger open inner
  neighborhood. The rank proof uses both actual source domains and
  genuine invertible transition derivatives. The products contain all
  future pairs on the core whose original pair distance is below the
  fixed plan tolerance.
- `protectedCoreTiles_holds` supplies the original prepared-open
  family. It covers the stationary compact image of the original second
  window on this component in original atlas charts, using closed
  metric bands for nearby first points. Both pieces are genuine
  restrictions of the original finite window pieces. The actual
  original prepared-open witness gives preparation at equalities,
  while the full products retain all future compatible near pairs.
- `PreparedCoreFamily.after_step` is a consumer of the real selected
  step's transported tiles. It uses the exact pair, second piece and
  first source chart identities to retain coverage at the same
  tolerance. An index map embeds a core family in the step's entire
  list of prior tiles. `PreparedCoreFamily.transverse_after_step`
  uses that step's selected stability certificate to give native
  transversality at any later actual terminal hit on the core.
  `OriginalIncidenceCores.covers_current_hit` combines the stationary
  core localization and the literal current tile memberships.

For the planned families the tolerance is exactly the original plan
tolerance and stays so through transport. Taking the minimum of the
closed-core localization gap and the protected family's tolerance
therefore supplies a common budget for these families. The remaining
consumer is the ordered finite iteration that includes the protected
family from the start, adds each newly prepared core family after its
step, and controls the cumulative displacement under this budget.
Full composition, chart-smallness of the composite and finite
intersections remain global obligations.

## Source-bound verification

All seven final official Lean 4.35.0 builds exited 0 with the 240 s wall,
8 GiB memory and 8,000,000 heartbeat bounds. The receipts under `build/`
are GPLCompactTileStatements-001, GPLCompactIncidenceCores-001,
GPLPreparedTileProduct-001, GPLPlannedCoreTiles-002,
GPLProtectedCoreTiles-002, GPLCoreTileTransport-001 and
GPLCompactTileAudit-001. The audit checks the three exact frozen
targets, the actual supplier uses and the safety closure of 80 owned
declarations (48,608 reached). Its only axioms are `propext`,
`Classical.choice` and `Quot.sound`.
