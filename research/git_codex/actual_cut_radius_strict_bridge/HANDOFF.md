# Consumer handoff

Accepted namespace: `Poincare4D.ActualCutRadiusStrictBridge`.

Use `strictCutAtRadiusTarget_holds` when a genuine source radius `a` has already been selected. Use `strictRealizedCutTarget_holds` to choose both radii internally. Both retain SAME `G`, full `RealizedCut`, and now explicitly export `r/2<a`. `expanded_original_strict_cut_consumer` constructs `G` once from the original immersion data.

Main source/object: `source/StrictCutCore.lean`, `objects/StrictCutCore.olean`; accepted receipt `build/StrictCutCore-002.json`. Exact consumer: `source/StrictCutConsumers.lean`, receipt `build/StrictCutConsumers-001.json`. Final all-owned standard-axiom/safety gate: `build/StrictCutAudit-001.json`, **ALL15**.

The old realized-cut target did not expose this inequality. Do not recover it from generic confinement, especially for an empty packet. The new radius has an explicit `a/2` factor and covers the empty case.

No foreign source or active local quotient/round-room work was changed. Root owns the two-radius plane map; CLI1 owns the local signed quotient. This packet does not claim either result. The exact own Git file list and all artifact hashes are in `MANIFEST.json`; objects are hash-bound local artifacts, not committed dependency banks.
