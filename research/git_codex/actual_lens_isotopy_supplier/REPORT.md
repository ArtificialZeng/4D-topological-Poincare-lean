# Actual compact-supported chart-isotopy supplier

COMPILED_EXACT_STD3_SAFETY. `LensIsotopySupplier-003`, `LensIsotopyConsumer-003`, and `AuditLensIsotopySupplier-002` pass on the actual official Lean 4.35 compiler. Exact original generic radius theorem type is checked against the expanded consumer. Final gate: **ALL735**, 28 declaration modules plus a declaration-free audit, 90 private and 484 internal/generated declarations. These counts include copied suppliers; they are not 735 newly authored mathematical results.

The ready interface is `SUPPLIER_READY.json`. Import `LensIsotopySupplier`, then use `DifferentialGeometry.Topology.Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius`. It takes two actual Euclidean partial diffeomorphisms, a positive radius, both closed-ball source inclusions, an open support neighborhood containing both ball images and the center segment, and a positive product of their actual derivative determinants. It produces a jointly smooth all-real diffeomorphism family and inverse, identity at zero, the exact full closed-ball endpoint equation, and one compact support in that neighborhood with both directions fixed outside it. No successful isotopy or desired room map is an assumption.

## Minimal source-faithful reuse

The original stable435 `ManifoldIsotopyExtension.lean` imports heavy three-dimensional applications. Its first generic namespace, original lines 6–178, only needs `AffineBallIsotopy` and `PartialDiffeomorphTrans`. We retain its generic declarations and proof bodies verbatim, replacing the imports, removing an unused `BallChart` open, and omitting the later three-dimensional namespace. `PORT_PROVENANCE.json` binds the original source, selected block and exact port bytes. The theorem remains generic in dimension and radius.

The earlier recorded graph had 92 absent DG modules. The actual selected graph needed 23 DG modules, plus three absent Mathlib matrix/CStar modules discovered by a real failed import. Only these 26 missing modules were built. Twenty-four copies remain byte-identical to stable435 sources. ClaudeQ's seven compiled native local-family modules are a different API and did not resolve these selected missing modules; no false reuse claim is made.

Two locally copied DG modules required narrow elaboration/safety repairs, with original sources, failed snapshots and exact unified diffs retained:

- `CompactFlowGerm`: explicitly expose the scalar/application expression before the existing exponential commutation argument. The theorem statement and mathematical argument are unchanged.
- `LinearGermRealization`: explicitly expose scalar multiplication in one pointwise matrix identity. Also mark the same recursive `signPairs` definition `noncomputable`, removing the compiler-generated `signPairs._unsafe_rec`. The first all-owned audit correctly rejected that generated executable helper. The definition's formula and theorem statements remain unchanged. Both affected downstream owned modules, the port, consumer and audit were then recompiled.

The read-only namespace view links inherited objects and expands only directories receiving newly compiled modules. Its 621 link nodes are recorded for replay; targets were not recursively scanned or bank-hashed. Six selected boundary objects are pinned. Existing foreign environments, source files and object banks were not modified. `OBJECT_BINDINGS.json` binds all 29 selected current successful receipts, source snapshots, logs and objects.

## Actual checks and limitations

There are 41 preserved compiler attempts and 7 failures, including the original missing imports, narrow elaboration failures, one consumer attempted before the port compiled, and the generated-unsafe rejection. All attempts remain. Selected successful receipts contain 16 style warnings, all in the literal consumer; no warning is represented as zero. Maximum sampled compiler RSS is 3173892096 bytes. Non-audit attempts use a 240-second/5-GiB watchdog; the copied audit wrapper permits 900 seconds with the same RSS bound. Actual attempts terminated within those bounds. The preliminary graph loop was bounded to 1800 seconds and stopped on each failure; only repaired modules and actual affected dependents were retried.

Every declaration from the 26 compiled supplier modules and the port/consumer is included in the final standard-three axiom and unsafe/partial/implementedBy audit, including private/generated names. The audit itself contributes zero declarations. The original generic theorem and expanded consumer types are definitionally equal. Human certification of the original Freedman geometry remains NOT_REVIEWED.

The full original lens-room target is still C4's task. This packet supplies its genuine isotopy theorem; it does not assert completed reflected-germ assembly, whole rooms, Whitney framing, Casson standardness, DET, cancellation or the original Poincare theorem. Root separately owns the outside/trace/adjunction work.

## C4 host seal and continuation

The previous partial C4 packet was committed as `053301b853ac6417e83196f6431b6e93d60c7fb3`: exactly 190 host-listed regular files, all 189 manifest hashes and committed bytes matched; no object-bank files were committed. The old PID 59606 was absent, and the index was empty. ALL104 remained explicitly partial.

Continuation contract/Engine reservation: `7c856c2838aba7f5eb927ff3e2a2a95c2f1a071b`; actual-process registration: `33980726d8d94e267217fbf3002c24f5e95f7740`. The existing bounded runner resumed the SAME C4 session `01a16050-43ba-7930-9dce-b3751bbb025c`, runner PID 67734 / native PID 67736, at 12:01:54 UTC. No second model/session or overlapping resume was started. C4's actual log shows new reflected-chart, neighborhood and support-transport proof compilation. Its first supplier check occurred before release and recorded ABSENT; later acknowledgement must be established from a real read/log, not presumed from this file.
