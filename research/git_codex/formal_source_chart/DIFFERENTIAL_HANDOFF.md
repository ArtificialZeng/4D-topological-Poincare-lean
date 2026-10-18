# Actual source-chart differential square

New `SourceChartDifferential.lean`, namespace `LashofSourceChartDifferential`. Whole-source official Lean 4.35.0 receipt `build-differential/differential-02.json` exits 0, zero diagnostics. Its three terminal transitive axiom queries report exactly `propext`, `Classical.choice`, `Quot.sound`.

Public API:

- `representative_differential_agrees e hX hXY f`: the actual formal pullback of the selected original differential uniformly agrees with the selected differential of the actual regular pullback.
- `pullbackTo_regularDifferential e hX hXY f`: `formal.pullbackTo e hX hXY (regularDifferential f) = regularDifferential (regular.pullbackTo e hX hXY f)` on the ORIGINAL germ quotients.
- `differential_square e hX hXY`: actual SSet equality `dM ≫ formal.pullbackMapTo e hX hXY = regular.pullbackMap e hX hXY ≫ dN`.

Inputs: an actual open partial homeomorphism `e : OpenPartialHomeomorph N M`, `hX : X ⊆ e.source`, `hXY : MapsTo e X Y`, the original regular germ, compact Hausdorff parameter P, metrizable original source topologies N/M, and same-model atlases N/M/Q. E only needs the existing topological additive group assumptions. N/M/Q share one universe for the regular source-chart/SSet interfaces. No Hausdorff target, common global source chart, prescribed differential source, regular realization, or desired naturality is input.

The common representative domain is exactly the original chart pullback domain. The produced whole-section agreement source is `(F.map.source ∩ G.map.source) ∩ {z | second(z) ∈ chartDomain}`. Each factor is genuinely open and contains the whole original section. The last condition says both `second ∈ e.source` and `e second ∈ originalDomain`. The actual ambient differential pair formula on each source then gives the same original two evaluations. Independent choices of near-diagonal sources are NOT asserted equal. Compatible `metrizableSpaceMetric` is used locally only to obtain paracompactness of P times each open domain; it induces the existing topology and does not change any representative or germ type.

The first differential-01 run is retained: it failed only because the existing differential module's local paracompactness instance was private. The local compatible-metric instance was added, without changing the theorem's inputs, followed by successful differential-02. No failed query is acceptance evidence.

New private object prefix `build-differential/objects`; exact environment `build-differential/environment.json`. It reuses frozen `FormalSourceChart` and the root's actual successful `RegularSourceChart` output. `DIFFERENTIAL_INPUTS.json` records exact direct source/main bindings and matching successful regular receipt. The preceding `FINAL_FREEZE.json` and all 25 of its artifacts were rechecked unchanged. No old source/cache, Git, state, or other worktree was modified. This is author compilation evidence, not nonauthor review. The square is a transport tool for subsequent point comparison; this source makes no global S2, whole-cell, DET, or unconditional Poincaré claim.
