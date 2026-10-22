# Actual original mixed-triple finite cover — assigned target complete

`Poincare4D.ActualMixedTripleFiniteCover.mixedTripleFiniteCoverTarget_holds` proves the unchanged frozen `mixedTripleFiniteCoverTarget`. `exact_raw_mixed_triple_finite_cover` proves its literal expanded statement. The actual original disk and fixed sphere, both movable disk-point conditions, and every quantifier are retained. No successful cover, finite mixed-triple set, transverse replacement or final avoidance was added as a raw premise.

The target SHA256 is `11dfabf5908748ba1d7506c85876099663ad24e88508d46bf684bffb1d2a7e90`, identical to the coordinator's spec. Author `MixedTripleCoverTarget-001` compiled before the immutable freeze and all proof builds. The supplied dispatch pin is `12c2ce7f664562869aa9faa9b3f488a4bc1702ba`, spec pin `f5fa14bb225cca237307efc0eacf0c8024ad7e34`, and predecessor host pin `fb8080b57e9df70ef818aa4511cf99676d85841f`. These are supplied provenance labels; the author used no Git.

## Actual local geometry — checkpoint 1

`ActualMixedTripleBumps.lean` constructs two genuine smooth compact bumps near the distinct original disk points. The left support is contained in U and the native target-chart preimage, while avoiding the right point. The right support is then chosen inside the same permitted chart region and outside the left support. Disjointness and both cross-plateaus are proved. There is no third disk parameter or third zero-bump condition. The actual fixed sphere map is controlled near its original point by its continuity.

`MixedTripleCoverLocal.lean` produces the entire `MixedTripleCoverData`. It uses the native target chart at the common image and the actual preferred six-dimensional mixed source chart. Two nested precompact open sets yield a compact core whose interior contains the original mixed triple and whose whole set lies in both buffer and source-chart source. The compact sourceBuffer is the union of the two compact supports. The plateau equations imply that both disk projections of every buffer point belong to this sourceBuffer, which is chart-safe. All fixed-sphere images of the buffer are chart-safe as well.

`CHECKPOINT1_ACTUAL_LOCAL_DATA.json` records the real compiled local packet and preserves its compiled objects in `checkpoint1_objects/`. Work continued immediately to the authorized next checkpoint.

## Compactness and finite cover — checkpoint 2

`OriginalMixedTripleGeometry.lean` uses the actual reassociating homeomorphism from `(disk-pair) × sphere` to the original mixed source. The image of finite original selfPairs times the compact sphere is compact. Intersecting it with the closed equality `d(x)=g(q)` is exactly the original mixed-triple set. This proves compactness without claiming that mixed triples or fixed-sphere fibres are finite.

`MixedTripleFiniteCoverCore.lean` derives the actual finite selfPairs from the existing `finiteTransverseSelfPairsTarget_holds` on the original d and its explicit immersion/interior/self-transversality hypotheses. It constructs a local packet at every actual mixed triple, takes a finite subcover of the core interiors by compactness, and reindexes only that finite subcover by `Fin n`. Its centers remain actual original mixed triples. No arbitrary dummy center is selected. An additional direct theorem constructs a genuine zero-index family when the mixed-triple set is empty.

For every positive epsilon, the separated disk-pair × whole sphere product is compact. Removing the finite union of open core interiors yields the compact residual. A coincident residual point at positive separation would be an original mixed triple and hence belong to a covered core interior, a contradiction. Thus the same cover works for every positive epsilon, allowing later common-family selection to choose the scale after the cover.

`CHECKPOINT2_COMPACTNESS_AND_FINITE_COVER.json` records these compiled statements, including the unchanged full target, with objects in `checkpoint2_objects/`.

## Exact consumer and kernel gate — checkpoint 3

`MixedTripleCoverRawConsumer.lean` states the frozen raw proposition literally and consumes `mixedTripleFiniteCoverTarget_holds`. The final gate is `build/AuditMixedTripleFiniteCover-001.json` and `.log`: **ALL80 PASS**, across seven owned modules, including 12 generated/internal declarations and 0 private declarations. Every owned declaration, including structure projections, constructors, recursors and generated helpers, has recursive axiom closure contained in `[propext, Classical.choice, Quot.sound]`. Owned axioms, unsafe/partial declarations and implementedBy are rejected. Actual proof-body edges through owned helpers are verified for smooth-bump construction, real local geometry, the associating homeomorphism, the old finite-self-pair theorem, compactness, finite cover, empty cover, all-scale residual lemmas, main target and exact consumer.

Official Lean 4.35.0 Release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled all owned modules with per-build 240-second, 5-GiB RSS and 8-million-heartbeat bounds. Peak measured RSS was 4082008064 bytes. There were nine author attempts, all passed, with no watchdog kills. Two superseded successful attempts reported warnings: a deprecated set-membership name in `OriginalMixedTripleGeometry-001`, and unused section variables in the empty-cover theorem in `MixedTripleFiniteCoverCore-001`. They were corrected; their complete snapshots, logs and receipts remain. Current sources compile with zero warnings.

The spec's original failed `MixedTripleCoverTarget-001` namespace attempt and passing pre-freeze `-002` are also copied with their source snapshots and logs under `provenance/`. They are accounted separately from author builds. Eight named supplier/reference modules have pinned source and object hashes plus matching successful historical receipts and logs, with local text snapshots. Roles distinguish actual imported definitions and the consumed finite-self-pair theorem from read-only proof templates. No self-triple finiteness theorem was applied to mixed triples, and the other author's actual mixed local Sard patch was not duplicated.

## Honest remaining DAG and handoff

There is no remaining gap within the assigned frozen geometric-cover target. Its explicit original-map hypotheses remain exactly as supplied. This cover does not select a mixed-triple-avoiding perturbation. Finite mixed-triple parameter choice and avoidance, generic and boundary-clean common balls, full original Bnew and `originalRelativeMixedPositionTarget` remain separate work. Original ProtectedGenericDisk, embedded Whitney consequences, Casson, DET and the full project theorem are not proved by this packet. See `REMAINING_DAG.json`.

`RECEIPT.json`, `BUILD_ACCOUNTING.json`, `FINAL_VERIFICATION.json`, `CHECKPOINT3_FULL_RAW_COVER_AND_SAFETY.json`, `HOST_COMMIT_FILES.json` and `MANIFEST.json` bind the exact source, frozen target, compiler, wrapper/environment snapshots, checkpoints, every preserved attempt and gate. `environment/verify_delivery.py` validates and seals them. Object directories are local rebuild artifacts and excluded from the exact nonobject host list. The coordinator owns the commit. No Git, model dispatch, foreign write, predecessor edit, dependency rebuild, full-bank scan/hash, public push, UI action or network/account/billing change was made.
