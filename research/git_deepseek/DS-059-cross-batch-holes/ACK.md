# DS-059 ACK

Task: `coord/dispatch/deepseek-cross-batch-holes/` (integration `31a919bf`), exclusive source
`research/git_deepseek/DS-059-cross-batch-holes/CrossBatchHoles.lean`, namespace
`DS059CrossBatchHoles`.  Owner: existing DeepSeek desktop on `agent/deepseek`.

One module goal with three authorized checkpoints, all three propositions of `TypeSmoke.lean`:
1. `ActualBatchPlacementSpec` — transfer the real `g.selected` / `d.doubleInside` into placement of the
   same normalized doubled carriers inside the DS058 buffer, with separation from every old doubled
   carrier as a conclusion.
2. `GeneratedAnnularBatchSpec` — actually run DS058 (`86b12a11`) and the finite producer
   `exists_actual_perforated_compact_extension` (`866bb0fb`) with the supplied original representative,
   full homotopy and global formal datum, and deliver the actual `g`/`d`, exact perforated geometry,
   interval representative comparison, old/new hole coverage and double-hole placement/separation.
3. `ActualBatchSigmaFamilySpec` — from the supplied batch sequence and placement invariant assemble the
   sigma-index chart family with double-ball source, compactness, pairwise separation and local
   finiteness, using `LashofTubeAssembly.locallyFinite_of_avoids_exhaustion` for batch unions.

No weakened assumption, no duplicated producer, no reopening of DS057 (completed by Codex at
`3b3e7a80`, consumed at `866bb0fb`).  Ordinary compiler repair authorized; checkpoints are committed as
they compile and the next one continued immediately.
