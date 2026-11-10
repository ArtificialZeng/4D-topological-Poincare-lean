# Author report: controlled S–B placement contract

LEAD-CX-PLACEMENT, 2026-11-11. **AUTHOR_COMPLETE / TARGETS_FROZEN / INDEPENDENT_REVIEW_PENDING. Original theorem INCOMPLETE.** This package authors the lead's bounded task 3. It states geometric interfaces and proves elementary conditional lemmas only. Claude retains leadership. STOP after this report/handoff; no row-8 proof, next task, Git action or session operation is started.

The source interpretation and row-8 survey in SPEC.md/ROW8_STATE.md are **ARGUED**. Results marked **COMPILED** below have final official Lean 4.35.0 receipts. Development probes are not official evidence. No supplier/dependency closure was rebuilt; prepared imports were reused read-only. No actual `SixStageGeometry` or `ControlledSBPlacement` instance was constructed.

## Delivered statements

`source/PlacementGeometry.lean` defines the actual block/core/boundary mapping-cylinder interface, the **whole relative negative-face equation**, generator-circle connecting cylinders, computed lower spines, the simple finite fill and actual-edge-induced fill calibrations, smooth finite carriers and physical boundaries, S–B defining data/native quotient/retained locus, marked candidate comparison and smooth regular locus, and explicit full/open root-radius coordinates.

`source/ControlledSBPlacementTarget.lean` defines original six-stage geometry with an extended geometric closed collar; the output `ControlledSBPlacement`; and `controlledSBPlacementTarget`, a definition of an explicitly **UNPROVED** proposition. Output fields name the actual K embedding, full attaching equations, ambient frontier and old-boundary intersection, all four lower spines, smooth retained/regular maps, full root normalization and compatible closed/open collar lifts.

K is a **native decomposition quotient** of an independently given compact handle with actual defining regions and finite exterior comparisons. The relation uses entire nested branch continua. Positive frontier is the image of the normal rim and limit set; retained CH is its complement. K is not a free arbitrary type, nor a standard handle by definition. Its compactness is an elementary theorem from the native quotient. No diameter-shrinking or singleton assumption is made for the original Whitehead continua.

The two statement modules' final bytes are frozen in TARGET_FREEZE.sha256. The existence target is a **model-qualified and collar-relative** version of the geometric theorem, with the extra comparisons explicitly required. It is not declared equivalent to bare Theorem 5.1 for every topological `LevelTree`/arbitrary prescribed collar. The original input requires an infinitely extendable calibrated presentation and a genuine closed-collar extension; no nonempty instance of that entire input is claimed in this packet. The raw/corrected model comparison and its validity remain substantive mathematical review points. These limitations are stated in SPEC.md rather than hidden behind a success predicate.

## Officially proved scope

All names below are in `Poincare4D.PlacementContract`.

| Result | Status and exact content |
|---|---|
| `SBDefiningData.compactK` | **COMPILED.** The native quotient K of the compact handle is compact. |
| `ControlledSBPlacement.closedEmbedding` | **COMPILED.** Its supplied continuous injective K map into the Hausdorff finite stage is closed. No K map is constructed. |
| `ControlledSBPlacement.toPlacement` | **COMPILED.** For supplied P, returns `ThreadingContract.OpenCassonPlacement F P.defining.Retained`. It restricts exactly P.intoTower to the retained subtype, keeps exactly P.collar and its frame equation, and restricts that collar to define attachment. |
| `ControlledSBPlacement.toPlacement_intoTower` | **COMPILED.** The projected embedding has the exact formula `P.intoTower x.val`; no new map or tree is chosen. |
| `ControlledSBPlacement.toPlacement_attaching_model` | **COMPILED.** The projected attaching map agrees pointwise with the same retained candidate comparison under the explicit `P.root.openMap` normalization. |
| `ControlledSBPlacement.retained_not_compact` | **COMPILED.** Compact retained CH would have closed image in Hausdorff K; its supplied density would make that image all K, contradicting the excluded genuine quotient end. This uses no standardness theorem. |
| `ControlledSBPlacement.no_finiteStage_retained` | **COMPILED.** No homeomorphism from the compact original `Stage Q 5` to this retained CH can be supplied. |
| `ControlledSBPlacement.no_compactHandle_substitute` | **COMPILED.** Even supplying `ModelTowerStandard Q 5`, its compact domain cannot be substituted for the retained CH through a homeomorphism. |
| `modelTowerStandard_not_record_cast` | **COMPILED type-level test.** `fail_if_success` verifies that an old finite witness is not itself a term of the new output record's nonempty type. The exported theorem is deliberately only True; this is not a logical nonimplication theorem. |

The decisive missing finite-substitute field is **`retainedGeometry`**: its dense retained inclusion, excluded end and marked full-retained model comparison are not provided by a compact handle embedding. The old result also supplies no K map, source frontier equation, four-spine preservation, smooth retained/regular embedding or closed-collar lift. The check does **not** assert `ModelTowerStandard → ¬ Nonempty ControlledSBPlacement`; both are expected to hold for a genuine tower when the deep suppliers are proved.

## Geometry not proved

Theorem 5.1 reembedding/mitosis/engulfing, the required smooth signed Whitehead construction, any finite/infinite geometric model identification, the actual collar lift and raw/corrected calibration, original Whitney sheets/framing, row-10 standardness/normalization, same-track return, Whitney action, DET, cancellation, proper product and the original theorem remain unproved by this package.

In particular, `ZeroFramingCalibration.fill` is the zero-child finite test; it is **not** substituted for `edgeFill`, which uses the actual induced attachment of standard handles through the corrected child coordinates. `edgeFillRel` keeps `markingTwist (childSign ...)` exactly as the existing raw/corrected diagnostic requires. Whether a chosen raw model passes this stronger finite calibration and the smooth/whole-retained comparisons is not settled by defining the record. If it fails, that model must be replaced by its certified corrected counterpart under review; no theorem of source geometry would be refuted and no vacuous target would count as progress.

The source's block mapping cylinder has geometric regular-neighborhood meaning, beyond a mere SDR; the fields fix its core and positive boundary, exact corner, edge projection, and **whole relative negative face**. Computed connecting cylinders use the same realization and actual standard-generator circles. Piecewise smooth compatibility of these chosen core/cylinder presentations with the original signed geometric tower must be independently verified; it is not a new proof obtained from the continuity of their formulas. Similarly, finite marked forward/inverse smooth comparisons are explicit outputs, not properties inferred from arbitrary compact regions.

`ROW8_STATE.md` surveys the actual existing tools, theorem names/modules and field-by-field gaps. It preserves the historical 82% estimate as an estimate and changes no percentage. The raw and corrected finite carrier distinction, missing original boundary/spine geometry, strict versus non-strict nesting and conditional nature of end-extension tools are explicit. The two October original-carrier packets referred to by integration were read at their preserved codex-desk paths because the same paths were absent from integration; no source was copied or modified there.

## Verification and revisions

The final throwing audit checks every owned declaration in the three mathematical modules, including private/generated helpers: no owned axiom, unsafe, partial or implementedBy declaration; only `propext`, `Classical.choice`, `Quot.sound` transitively. It checks the existence target is still a definition with the right original/output data and no supplied success shortcut, forbids the consumer/standardness types in the geometric constructors, follows the exact projection/noncompactness suppliers through owned helpers, checks the child marking twist in the actual edge relation and verifies upstream defining modules. This is a typing/provenance/safety gate, not a proof of geometric faithfulness.

The initial freeze is preserved as TARGET_FREEZE-v1.sha256 with its successful author receipts. A final source-faithfulness pass added the full negative-cylinder/face condition and the separate actual-edge-induced filling calibration. PlacementGeometry was then officially rebuilt, the target officially recompiled against it, the final freeze written, and the final proof rebuilt. The first projection build's two unused-section-variable warnings were removed in the final proof. Earlier successful probes/objects reflect earlier statements and are not final evidence. All failed and superseded successful attempts retain their source snapshots and logs/receipts; named objects contain the final builds.

No environment/configuration file was edited, no install performed, no Git state changed and no sub-agent/session control used. All writes are inside this scope. Source hashes, snapshots, objects, logs, frozen inputs and all final receipts are checked below; no dependency-closure build is claimed.

## Final official receipts

| Module | Accepted receipt | Exit | Seconds | Peak RSS KiB |
|---|---|---:|---:|---:|
| `PlacementGeometry` | `build/PlacementGeometry-003.json` | 0 | 38.0 | 4140128 |
| `ControlledSBPlacementTarget` | `build/ControlledSBPlacementTarget-002.json` | 0 | 48.8 | 4134880 |
| `PlacementProjection` | `build/PlacementProjection-002.json` | 0 | 34.3 | 4063888 |
| `AuditPlacementContract` | `build/AuditPlacementContract-001.json` | 0 | 27.1 | 4362896 |

The final official audit passed **285 owned declarations** and printed `PLACEMENT_CONTRACT_SAFE_STD3_PASS` and `SUPPLIED_GEOMETRY_PROJECTION_ONLY; THEOREM_5_1_UNPROVED; ORIGINAL_THEOREM_INCOMPLETE`. All three queried projection/noncompactness theorem dependencies are exactly the standard three axioms. Final geometry, target and proof logs have zero diagnostic bytes; the audit log contains only its successful markers and axiom lists. No watchdog kill occurred. VALIDATION.json binds the current sources, snapshots, logs, objects, environment and freeze chronology.

## Probe inventory and strike accounting

All commands used the supplied runner, `python3 dev/probe/run.py dev/probe/<Module>.lean [<Module>.olean]`, except the preserved run001 invocation described below. Caps were 240 seconds / 8 GiB, maxHeartbeats=8000000, autoImplicit=false, official Lean 4.35.0. Scratch is not official evidence.

| Archived run under dev/probe/runs | Snapshot SHA-256 | Exit |
|---|---|---:|
| `001-PlacementGeometry` | `a04206ec412af93cacbf4deb7cc7d42ff53bd0cf0fba60b17a4ce7ac02b0e3fb` | 1 |
| `002-PlacementGeometry` | `93f18d49237be731bcbec95ac072a23c3506eb1ddf2fe8a8942a6d7b5f06c2fc` | 1 |
| `003-APIs` | `c299d21a5c567946769a813b203167492e9af2f6e011ff7ee92e881703f76229` | 0 |
| `004-PlacementGeometry` | `a8bacb0f38f0f696ec4c49d6e895a03afb2ea20938326301b6ab640a60722421` | 1 |
| `005-PlacementGeometry` | `141d04934dc03531bf1dd7df2d3de2ffc961d91a489f1390e6e1e21efafbc448` | 0 |
| `006-PlacementGeometry` | `0ec8d8127187badc30ba158e5847fbf56ddcc830fa2380a21d35faf39d03ffa4` | 0 |
| `007-ControlledSBPlacementTarget` | `27ba3b3b90dad44246dae3249fce46d3ec9e859a4b913e4ce2862a4c0b71b94d` | 0 |
| `008-PlacementProjection` | `74030d2600d1ae2eb3ce7b931ff9678351bad0fa437dfaf78f41b3aa77328264` | 1 |
| `009-PlacementProjection` | `bd3cbf191ad1817e6509023b111a9dffe5994b899712fb233acdd3db292d4e45` | 0 |
| `010-AuditPlacementContract` | `963da3a8e0718fd130e45481ff4bb8d2a887c17e1429a32870ffaac8e2eef9e0` | 0 |
| `011-PlacementGeometry` | `9b0e3275c445ec068f23bb0c666ddcf17ea8c9b429d0a1fca914daffa8787f7c` | 0 |
| `012-PlacementProjection` | `703721d0df03ab64b283e4218c856e80ae1897ee19b94f6bd8f0f0582b5a286d` | 0 |
| `013-PlacementGeometry` | `6c3536e314857e2057ffc3e93ab50b3aa007e75145e1d388d180c09ddfd1adbc` | 0 |
| `014-ControlledSBPlacementTarget` | `27ba3b3b90dad44246dae3249fce46d3ec9e859a4b913e4ce2862a4c0b71b94d` | 0 |
| `015-PlacementProjection` | `703721d0df03ab64b283e4218c856e80ae1897ee19b94f6bd8f0f0582b5a286d` | 0 |
| `016-AuditPlacementContract` | `d5a4237c6a1c106e26c395bcb0976c263a229535426bff9e407f438b2f674044` | 0 |

Failed probes: PlacementGeometry **3/15** (run001 supplied a source path outside the probe root; run002 exposed subtype/instance and Nat.leRecOn API elaboration; run004 needed an explicitly typed dependent sigma inclusion), PlacementProjection **1/15** (run008 exposed a closure/free-variable elaboration issue; separated the cut proof and made the projections explicit). Target, audit and API probes: zero failures. **Failed official builds: zero for every module (0/3).** No strike threshold was reached. Superseded successful warnings were removed from the final official sources. No mathematical field was weakened to fix a compiler error.

## Final hashes

| File | SHA-256 |
|---|---|
| `source/PlacementGeometry.lean` | `6c3536e314857e2057ffc3e93ab50b3aa007e75145e1d388d180c09ddfd1adbc` |
| `source/ControlledSBPlacementTarget.lean` | `27ba3b3b90dad44246dae3249fce46d3ec9e859a4b913e4ce2862a4c0b71b94d` |
| `source/PlacementProjection.lean` | `703721d0df03ab64b283e4218c856e80ae1897ee19b94f6bd8f0f0582b5a286d` |
| `source/AuditPlacementContract.lean` | `d5a4237c6a1c106e26c395bcb0976c263a229535426bff9e407f438b2f674044` |
| `SPEC.md` | `b5aa31577eeee9f6da00b85d2700e261b1e0bec2f1c7eb57bb9f5323c8aaa365` |
| `ROW8_STATE.md` | `25a3f13ae637607ecfb27eb74f22c0820eacc558cfa897376e9d25fda04ac138` |
| `TARGET_FREEZE.sha256` | `e70cdcb9e513cf00280894ec76496848740eaeada37e8ebea0c84c8eabd2f7ce` |
| `TARGET_FREEZE-v1.sha256` | `7277994cd9a4098ed77b1851c8beb35fd96b3333e983e3228d7478fdbfbc7f9b` |
| `INPUT_PROVENANCE.sha256` | `e1e1541ef27375db758a86bf1fde5ead75fe0b49e3057cbcdf238b09667eead9` |
| `environment/environment.json` | `c37c44796603dadf91a4a5dc13a21f8ebb0fa7213336e4c34e1494a08c864061` |
| `environment/build.py` | `d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434` |
| `dev/probe/run.py` | `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5` |

The input manifest pins 26 read-only sources/records. ARTIFACTS.sha256 covers the final deliverables after HANDOFF.md is written. No source supplier or geometric existence result is inferred from these hash checks.
