# Actual relative twist geometry — kernel-checked obstruction

Contract `dd0754262`. Exclusive author scope `research/git_codex/actual_relative_twist_geometry/`. The requested original-data producer is **not produced**. Its unchanged frozen statement is **refuted under its intended original inputs** by a kernel-checked theorem; this is not a successful geometry or matching assembly.

The exact conflict is `RelativeTwistGeometry.new_patch` on the entire SAME fitting set `V`. For the actual mandatory scalar/domain witnesses, set `q=(τ,-η)`. Since `1/4<τ<3/4` and `η>0`,

`q ∈ sourceSupport η ⊆ D ⊆ V`.

The literal C4 replacement at `sourcePoint τ ε q` uses `negativeCutoff η (-η)=0`, so it equals `room.chart (affine τ ε (straightBaseline q))`. But the frozen `G.new_patch` would make this equal to the uncut `room.chart (affine τ ε (patch false q))`. Fitting places both arguments in the chart source. Since `flatTime τ=1/4`, `sin(angle τ)=1`; also `amplitude(-η)=-η`. The baseline's affine coordinate 1 is zero, while the uncut patch's is `-εη`, which is nonzero because `ε,η>0`. Chart injectivity gives a contradiction.

The point is outside the physical `complexLens`; this is separately proved by `negative_edge_outside_lens`. Thus this is an incompatibility of the ambient full-V uncut-patch requirement with the literal negative extension, not a failure of the existing insertion on its physical source. No assertion that the existing conditional matching theorem is false is made.

[TwistGeometryTarget.lean](source/TwistGeometryTarget.lean) freezes the full requested original telescope and witnesses: one theta, room, τ/ε/η/χ/V/D, both literal C4 replacement maps as actual `InsertedDisk`s, every original scalar/fitting/native/germ/insertion law, the literal old theta law, and a `RelativeTwistGeometry` for each sign. No missing conclusion is assumed. Its successful freeze receipt predates every proof build, and its source hash remains unchanged.

[TwistGeometryObstruction.lean](source/TwistGeometryObstruction.lean:58) proves `requested_target_impossible`: given the original `e`, `BoundaryComparison e`, and `EndpointCompatibility E`, the full frozen requested proposition is false. The proof specializes its allowed arbitrary open neighborhood to `Set.univ` and contradicts its negative-sign geometry. [TwistGeometryConsumer.lean](source/TwistGeometryConsumer.lean) supplies both an exact expanded type check and the literal expanded raw refutation with all the same witnesses and laws. No `actualRelativeTwistGeometryTarget_holds` is exported; the safety gate explicitly checks its absence.

Actual positive geometric checkpoints are also kernel checked in [ActualRelativeGerms.lean](source/ActualRelativeGerms.lean): the entire original unchanged complement, including all three gluing sides, lies outside the actual cutoff support; the replacement has an actual ambient old germ at every such point; the actual replacement equals the uncut native patch on the nonnegative part of D; and the chart inverse gives the actual sheet coordinates there with source membership proved. These are supplemental true lemmas, not changes to or substitutes for the frozen full-V target.

| Checkpoint | Receipt | Result |
|---|---|---|
| Unchanged requested raw target frozen first | [TwistGeometryTarget-001](build/TwistGeometryTarget-001.json) | exit 0 |
| Negative-cutoff/uncut-patch mismatch | [CutoffObstruction-003](build/CutoffObstruction-003.json) | exit 0 |
| Full requested-target obstruction | [TwistGeometryObstruction-001](build/TwistGeometryObstruction-001.json) | exit 0 |
| Actual entire-complement germs and physical patch formulas | [ActualRelativeGerms-002](build/ActualRelativeGerms-002.json) | exit 0 |
| Literal expanded raw obstruction | [TwistGeometryConsumer-001](build/TwistGeometryConsumer-001.json) | exit 0 |
| All-owned/private/generated std3 and safety | [TwistGeometryAudit-001](build/TwistGeometryAudit-001.json) | exit 0, ALL17/6 |

All six modules compile with official Lean 4.35. The audit scans all 17 owned declarations, including 4 generated declarations; no private declarations are present. Every audited dependency is limited to `propext`, `Classical.choice`, and `Quot.sound`; axiom/unsafe/partial/implementedBy declarations are rejected. The exact raw obstruction and entire-complement germ print only std3 axioms. [FINAL_VERIFICATION.json](FINAL_VERIFICATION.json) binds successful source/object/receipt hashes, all preserved failure snapshots and logs, exact freeze ordering, official executable hash and selected direct suppliers.

There were 9 bounded build attempts, with 6 successful current modules and 3 preserved failures. No watchdog kills occurred. Each invocation used the inherited 240-second/5-GiB runner; peak observed RSS was 4,450,910,208 bytes. The three failures are preserved: two local elaboration corrections in `CutoffObstruction` and one in `ActualRelativeGerms`. The final target/consumer warnings only concern the intentionally retained unused `he` binder.

The remaining DAG is in [REMAINING_DAG.json](REMAINING_DAG.json). First, the original full-V uncut-patch requirement must be reconciled with the mandatory negative cutoff; no spec change is made here. Only after a coordinated source-faithful resolution can the full G fields be assembled on one fitting and the already proved matching theorem applied to every old D after that same geometry is fixed. Bottom-lift/ledger-to-G assembly and actual produced-G matching are not claimed. The C2 ledger is pinned/imported but its assembly is not redone: the obstruction is already independent of all ledger fields. Root's Euler work, C4 native ratio trace, C2 updated-collar work, general collar/repeated framing-zero correction, full embedded Whitney/DET, Casson standardness and handle cancellation/Poincare remain outside this packet or open as assigned.

No Git, new models, pushes, other-scope writes, supplier changes or dependency rebuilds were used. Supplier author references and exact direct source/object/receipt bindings are in [PROVENANCE.json](PROVENANCE.json) and [DIRECT_SUPPLIER_PINS.json](DIRECT_SUPPLIER_PINS.json). No new commit SHA is claimed; the coordinator commits. [HOST_COMMIT_FILES.txt](HOST_COMMIT_FILES.txt) gives the exact handoff inventory without objects; [MANIFEST.sha256](MANIFEST.sha256) binds the handoff bytes, with bounded accounting in [RUN_ACCOUNTING.json](RUN_ACCOUNTING.json).
