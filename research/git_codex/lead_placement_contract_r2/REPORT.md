# Placement R2 author report

Status **DONE — statement/projection/sanity package; independent review pending.** Original `poincare_4d_topological` INCOMPLETE. No geometric existence theorem, calibration leaf, block-spine leaf or any of the eight decomposition rows was proved. After this handoff the package stops; no outside consumer, task dispatch, Git operation or next proof is started.

The review was read completely before other work. All semantic/source judgments and decomposition sizes are **ARGUED**. **COMPILED** below means final official Lean 4.35.0 elaboration/proof checks with the prepared runner. Probe successes are scratch diagnostics only. Existing dependency objects were reused read-only; no closure rebuild is claimed.

## Frozen statement changes

- `PlacementGeometryR2`: new namespace, finite visible framing/spines (no all-node input requirement beyond stage5); chosen rounded smooth stages with exact certified canonical interior chart maps; `SmoothEmbedding4` includes ContMDiff infinity, IsEmbedding and injective mfderiv; defining data reuse the unchanged R1 sequence via inheritance and add stage-chart compatibility. Strict relative-interior nesting is unchanged. Retained geometric data no longer contain raw-model recognition.
- `ControlledSBPlacementTargetR2`: `SourcePlacement` and `sourceTheorem51Target`, per-output `RawModelComparison`/`rawModelComparisonTarget`, separate original collar/`CollarLift`/`collarLiftTarget`, the combined record and its target. Source frontier/boundary are entirely in `Stage Q 5`. The whole source target has no ambient N, prescribed collar, RootCoordinates or retained raw comparison. Source full-negative agreement is setwise; the exact pointwise radius normalization belongs to the raw adapter.
- `Theorem51DecompositionR2`: five existing-type model/leaf fragments, all unproved defs. The complete eight-row plan and missing definitions/implications are in DECOMPOSITION.md. Rows3–6 and full controlled-limit realization remain DESIGN-OPEN. No theorem claims these fragments imply the source target.

TARGET_FREEZE.sha256 was written after all three official statement builds and before the first official proof build. No frozen statement source changed afterward. Revision1's passed unchanged definitions are imported, not copied. Revision1's defective ambient-frontier output is never assumed inhabited or converted into a new source output.

## Officially proved conditional results

All names are in `Poincare4D.PlacementContractR2`.

| Group | Exact results and practical limit |
|---|---|
| Three-part assembly | `assemblePlacement`, `controlledSBPlacement_of_three`: pick one supplied source output and use raw/collar adapters for that SAME output. The latter explicitly takes `sourceTheorem51Target` and the required pointwise adapter quantifiers. No geometric target is discharged. |
| Same-map projection | `ControlledSBPlacement.toPlacement`, `toPlacement_intoTower`, `toPlacement_attaching_model`: restrict the supplied source K map to its retained subtype and keep the same lifted collar. The marked root equation is proved using stage injectivity, the lift's stage-root equation and the raw adapter's full/open radius equations. No quotient is inverted. |
| Non-substitution | `SourcePlacement.closedEmbedding`, `retained_not_compact`, `ControlledSBPlacement.no_finiteStage_retained`, `no_compactHandle_substitute`; type-level `modelTowerStandard_not_record_cast`. Dense retained image plus a genuine excluded end excludes every compact retained replacement. The cast test exports only True; it does not prove the false claim that finite standardness precludes a genuine placement. |
| Relative-open sanity | `SourcePlacement.retained_interior`, `openAttaching_interior`, `retained_range_eq_interior`, `retainedStage_openEmbedding`: the entire retained image equals the stage-relative interior of the K image. |
| Rejected R1 obstruction | `SourcePlacement.root_not_stage_frontier`, `rootOpenIn_interior`, `root_frontier_attempt_rejected`: both the new-tree open root and the normalized original Q-root lie off the stage frontier. This negates the stage analogue of the reviewed obstruction; it does not falsely assert that a root cannot lie on a boundaryless ambient frontier, nor construct a geometric instance. |
| Exact missing collar openness | `collar_stage_open_iff`: the image of the lifted collar in the stage is open iff its image in the retained space is open. A bare embedding is not silently made an open/neat collar chart. The missing hypothesis is exactly `IsOpen (range P.lift.collar)` (or a genuine neat/local-diffeomorphism producer implying it). |
| Ambient convenience | `SourcePlacement.ambient_frontier_subset`: for a closed original tower embedding E and the named `IsOpenMap` hypothesis on its physical-interior restriction, the ambient frontier lies in `E.e '' (intoTower '' positiveFrontier ∪ physicalBoundary)`. This is a derived theorem, never a source-record field. |

The only output constructors are explicit conditional data assembly. No actual GeometricTower, SourcePlacement or ControlledSBPlacement instance is constructed. The geometric input-realization/terminal-stage reduction and the raw/corrected comparison still require independent mathematical work. The accepted ideal Theorem8.1 does not provide these row8 inputs.

## Deviations from brief, made explicit

1. **Corner category:** full-rank `tower_smooth` is stated on the physical interior with its compatible chosen atlas. Requiring the literal unrounded concave/convex corner inclusion into ambient Euclidean coordinates to be full-rank smooth is not valid. The source retained/regular maps do use the full SmoothEmbedding4 predicate. Boundary rounding/piecewise-smooth realization remains named work; no uncertified boundary or seam-corner chart was invented.
2. **Choice compatibility:** raw/collar targets are per-output families. In particular not every arbitrary source output must contain a caller's fixed closed collar. The uniform conditional combiner exposes its adapter quantifiers; their geometric validity is not inferred from bare source 5.1. Compatible source selection/lift is still needed. Field-by-field separation is in SPEC.md.
3. **Complete proof decomposition:** existing types support frozen calibration/block/compatible-atlas/defining-data fragments. They do not yet faithfully type the distinguished linking-circle/dual, shifted Casson moves, engulfing system or controlled smooth limit. DECOMPOSITION.md marks these DESIGN-OPEN and names `controlledIteration_to_SourcePlacement` and `geometricInputRealization`. No missing row is replaced with an arbitrary loop/set or successful conclusion field, and no unsupported rows-to-source theorem is claimed.
4. **Hash self-reference:** a file cannot generally contain its own SHA-256 as part of the bytes being hashed. HANDOFF.md provides hashes for every other existing scope file and points to FILES.sha256, whose census includes HANDOFF.md and every scope file except the census itself. The census's own hash is returned by the final filesystem check. This avoids a circular hash claim.

## Audit scope

The throwing audit pins the exact frozen manifest text and invokes SHA-256 checks on its three source files. It enumerates every declaration in the five new mathematical modules, including generated/private helpers, rejects owned axioms and disallowed implementations, and checks transitive dependencies against only `propext`, `Classical.choice`, `Quot.sound`. It identifies the nine unproved defs, rejects closed theorems producing their conclusions, checks source/adapters are separate, confirms mfderiv injectivity is present, verifies canonical interior-chart constants, and follows the actual source/lift/frontier suppliers through owned helpers.

The closed-geometric-theorem check tests the actual terminal proposition (target head, Nonempty or Exists of a geometric output), rather than arbitrary mention of a record in an equality. The earlier probe caught a false positive on generated `SourcePlacement.mk.sizeOf_spec`; the corrected check preserves the ban on hypothesis-free geometric producers and all safety/axiom checks. This audit is not a semantic proof of the geometric models or a complete theorem-prover for equivalence to the paper.

The official pass covers **293 owned declarations**, including **110 theorem constants** with generated helpers; these are not 110 independent geometric results. It prints all nine target definitions as UNPROVED and `PLACEMENT_R2_FREEZE_SAFE_STD3_PASS`. Every final official build exited0; no watchdog kill occurred.

## Final official receipts

| Module | Receipt | Exit | Seconds | Peak RSS KiB |
|---|---|---:|---:|---:|
| `PlacementGeometryR2` | `build/PlacementGeometryR2-001.json` | 0 | 13.2 | 4136592 |
| `ControlledSBPlacementTargetR2` | `build/ControlledSBPlacementTargetR2-001.json` | 0 | 11.2 | 4129536 |
| `Theorem51DecompositionR2` | `build/Theorem51DecompositionR2-001.json` | 0 | 9.2 | 3901760 |
| `PlacementProjectionR2` | `build/PlacementProjectionR2-001.json` | 0 | 10.3 | 3931776 |
| `PlacementSanityR2` | `build/PlacementSanityR2-002.json` | 0 | 9.7 | 4055856 |
| `AuditPlacementContractR2` | `build/AuditPlacementContractR2-001.json` | 0 | 9.7 | 4373264 |

All final mathematical logs are empty; the audit log contains its successful markers, unproved-def inventory and axiom lists. Sanity001 was an earlier success before the explicit normalized-Q-root version was added; Sanity002 is final. All earlier source snapshots/logs/receipts are preserved. VALIDATION.json binds final current source, archive, object, log, environment and freeze chronology. No closure rebuild is claimed.

## Probe and failure inventory

| Run under dev/probe/runs | Source-snapshot SHA-256 | Exit |
|---|---|---:|
| `001-Imp` | `107c260b12da15983dc6bc657c372953bf6a91d9d103b12b76eca9a786f6eb16` | 0 |
| `002-PlacementGeometryR2` | `2fdee6f6517e15d1aa38c70c85cdc5a06757de8a3ddb1284f7b42d291e2de008` | 1 |
| `003-PlacementGeometryR2` | `830d27e2d558062cea79e4b815a25ce75e594ba16d6b1611389acb4309048ec4` | 0 |
| `004-ControlledSBPlacementTargetR2` | `0e7313d617c5dd9d8cdeff1eae8a4075dc1ae8915479312f019419feaeb63150` | 0 |
| `005-Theorem51DecompositionR2` | `b045c8e532b03e82cf1684e08fdf4b91eb2e971ae12cf3cd3d8c8988e46fce24` | 0 |
| `006-PlacementProjectionR2` | `21d3a7016059f7d9ae2a94d2c6f8952a6639ad68446f44f28e40caeae38a0826` | 0 |
| `007-PlacementSanityR2` | `a6b488afa4c4fdb71496faea6f597a6a1c25a6f0ccfa98a30633772126d0dd8d` | 1 |
| `008-PlacementSanityR2` | `36e5d12676bfab976288a498dc777a5f5353bf4297c3d783f78d78e5b39020ca` | 0 |
| `009-AuditPlacementContractR2` | `709e1c253b3a6890c03c9ea262119933522012ebc5328a3e1d5c0de9e5f8e8f8` | 1 |
| `010-PlacementSanityR2` | `295e08ce9fc7348086df36b161ca2fc04a962e7f72d99b11c977d1042f23da58` | 0 |
| `011-AuditPlacementContractR2` | `5ef26f0f73df637ca802137cb0260e77c9e47307426a1f15bb0b44e31b444f4d` | 1 |
| `012-AuditPlacementContractR2` | `bc1adab7aae94fd48a4f339a13717ee7c64fa2b12cd900b89f70d5a2e30342c2` | 0 |

The prepared Imp probe was supplied by the lead. Failed probes: GeometryR2 **1/15**, caused by unsupported namespace-alias syntax (corrected to fully qualified R1 imports); SanityR2 **1/15**, unavailable image/closure lemma names (rewritten with `range_comp` and the closed-set closure equation); AuditR2 **2/15**, process-record layout syntax and the generated sizeOf-spec false positive described above. Projection/target/decomposition failures: zero. Failed OFFICIAL builds: **0/3 per module**. No strike threshold was reached; no caps, runner or environment were changed. No frozen statement was modified after freeze.

## Frozen and final source hashes

| File | SHA-256 |
|---|---|
| `source/PlacementGeometryR2.lean` | `830d27e2d558062cea79e4b815a25ce75e594ba16d6b1611389acb4309048ec4` |
| `source/ControlledSBPlacementTargetR2.lean` | `0e7313d617c5dd9d8cdeff1eae8a4075dc1ae8915479312f019419feaeb63150` |
| `source/Theorem51DecompositionR2.lean` | `b045c8e532b03e82cf1684e08fdf4b91eb2e971ae12cf3cd3d8c8988e46fce24` |
| `source/PlacementProjectionR2.lean` | `21d3a7016059f7d9ae2a94d2c6f8952a6639ad68446f44f28e40caeae38a0826` |
| `source/PlacementSanityR2.lean` | `295e08ce9fc7348086df36b161ca2fc04a962e7f72d99b11c977d1042f23da58` |
| `source/AuditPlacementContractR2.lean` | `bc1adab7aae94fd48a4f339a13717ee7c64fa2b12cd900b89f70d5a2e30342c2` |
| `TARGET_FREEZE.sha256` | `f4ec536fbdc9533570da50929af6637ee64b87facbdde1b2964071a603ee6a29` |
| `SPEC.md` | `c0437be95236a91bf24ae9203a703f2ef76f96979a1603787e846b7499e5cc8b` |
| `DECOMPOSITION.md` | `337c820c1d7bbc3b275b406622427d8d62ab8592c4a08eed316a315a0d2fd1d7` |
| `INPUT_PROVENANCE.sha256` | `4f5d907d7d76638b1819ee12b9db624b575829ef111f29a776ff4c375da6aba5` |
| `VALIDATION.json` | `2abbc60aa728f8ce56bbaac080dfadd5f77344df0a378b965a8f4824dd67c53c` |
| `environment/environment.json` | `96872b31f7e19f66ddad6b5c441bb2a6df841f9d3adde1cd8371ee7477175205` |
| `environment/build.py` | `d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434` |
| `dev/probe/run.py` | `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5` |

Writes stayed inside the new scope. Revision1 and the collar/edge/block/ideal and integration sources remained read-only. No Git state change, install, environment/config edit, sub-agent or session operation occurred. The package stops after the review handoff.
