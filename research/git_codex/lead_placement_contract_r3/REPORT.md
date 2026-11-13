# Placement contract revision 3 report

Status DONE for the five requested revision deliverables. The Theorem5.1 source existence, smooth realization and collar existence targets remain OPEN. The original `poincare_4d_topological` is INCOMPLETE.

## Delivered scope

| Artifact | Status and evidence |
|---|---|
| Corrected finite carrier and geometry | COMPILED. `CorrectedStageR3` uses the finite subspace union of actual corrected `ArbitraryTree.nodeBlock` images. It supplies continuous block maps/inclusions and compactness. `PlacementGeometryR3` supplies the corrected calibration, finite/smooth/source presentation and finite-compatible retained atlas signatures. |
| Corrected calibration | PROVED, COMPILED. `correctedCalibrationTarget_holds` fills every field of `CorrectedCalibration`, including arbitrary finite parent signs and arbitrary finite child counts, with exact whole outer-mark equations. The proof uses the existing corrected block/cap cover, seam intersection characterization and compact-to-Hausdorff recognition. `acceptedOneOneCalibration` reuses the accepted four-sign theorem at its exact frozen type. |
| Accepted block-spine fit | COMPILED. `spinesOfEdges` installs `BlockSpineInstances.blockSpine` in every visible block of the revised `Spines` record. Corrected edge lifts into PositiveBoundary are explicit caller inputs. The sanity module instantiates the calibration in both revised record types. Full finite smooth/spine assembly remains OPEN. |
| M2 atlas repair | COMPILED signatures and consequences. Each inverse chart has a source fixed by its certified finite chart and the stable finite-image interior in Retained. Its values are fixed by `q ∘ finiteModel`. `atlas_eq` fixes the entire retained atlas to those transported inverses. `regular_chart_eq` fixes their overlap values in the regular-locus atlas. `chart_has_finite_origin` and `finite_chart_agrees` extract these constraints. Actual compatible smooth charts remain an output obligation. |
| M3 admissibility and joint choice | COMPILED signatures. `AdmissibleCollar.boundary_contact` excludes the review's extra physical-boundary contact. `admissibleCollarTarget` separately asserts existence. The combined target existentially selects cut, admissible collar, source and same-collar lift together. The class encodes necessary conditions. Geometric existence and controlled containment remain OPEN. |
| Raw-side obligations | FROZEN, OPEN. `RawStageComparison` preserves the entire compact root and is used only by the old raw finite placement consumers. `RawCassonComparison` compares the whole raw retained Casson pair with the corrected S–B retained pair, pointwise on the open root. `FrameAgreement` specifies the same chosen raw frame. The source signatures and corrected supplier have no reachable raw carrier/calibration/adapter dependency through owned declarations, as checked by the audit. |
| Conditional projection | PROVED, COMPILED. `ControlledSBPlacement.toPlacement` gives the existing `ThreadingContract.OpenCassonPlacement` for a supplied controlled output, raw finite comparison and exact same-frame agreement. `projection_root` gives the raw open-root equation. No raw existence/calibration theorem is used. |
| Sanity | PROVED, COMPILED. Retained points lie in the relative interior of the source image. Open root points lie off its relative stage frontier. Compact finite-stage retained substitutions and surjective whole-stage identity substitutions are rejected. Extra collar boundary contact is excluded directly by admissibility and is independently a consequence of any supplied lift. Terminal roots and naive identity record attempts fail. |
| Eight-row plan | ARGUED. `DECOMPOSITION_R3.md` updates every row, gives exact available inputs and bounded readiness, and preserves the open geometric input/iteration boundaries. |
| Throwing audit | COMPILED, exit0. It verifies the final statement/proof freezes, exactly377 owned declaration types including150 theorem constants and generated/private helpers, owned safety and transitive axioms restricted to propext, Classical.choice and Quot.sound. It checks repaired fields and marks six existence targets as open definitions. |

`SPEC.md` contains the old-to-new field ledger, dispositions of M1–M3 and F4–F6 with locations, and the raw consumer list. Source interpretations and mathematical coverage judgments in these documents are ARGUED. A compiled record definition fixes a target's meaning and supplies no existence proof.

## Preflight correction and failures

The first successful geometry build transported every finite chart on its entire retained part. Author checking found that an artificial terminal boundary of a finite stage becomes interior after attachment. The final definition uses `stableFinitePoint`, the preimage of the relative interior in Retained of the finite-stage image. This retains exact finite-chart equations while allowing later stages to supply charts at artificial boundaries. The initial own-scope freeze is archived as `build/PREFLIGHT_TARGET_FREEZE.sha256`, with its source in geometry build001. Geometry build002 and all dependent modules were rebuilt before the final freeze and audit. Prior revisions' frozen files stayed byte-identical.

Six failed probes are preserved. Stage003 used an unavailable compactness field. Geometry006/007 needed explicit smooth-predicate binders and the correct atlas direction. Supplier011 needed a dependent equality annotation and a corrected method-call layout. Sanity016/017 imported stale scratch oleans that shadowed the official final geometry. Those scratch objects were removed within this scope, and final probe018 passed with the official interfaces. An accidental variable rename inside one failure guard was also repaired before probe017. The actual root-negation theorem and final guard both compile. There were zero failed official builds and zero watchdog kills.

## Official receipts

All thirteen official calls exited0. Earlier successful builds are retained as preflight records. The final receipt for each module is listed below. `RECEIPT_CHECKS.json` verifies each final source hash, archived source, current object, log and unchanged environment against its receipt.

| Module | Final receipt | Exit |
|---|---|---:|
| CorrectedStageR3 | build/CorrectedStageR3-001.json | 0 |
| PlacementGeometryR3 | build/PlacementGeometryR3-002.json | 0 |
| ControlledSBPlacementTargetR3 | build/ControlledSBPlacementTargetR3-002.json | 0 |
| RawComparisonTargetR3 | build/RawComparisonTargetR3-002.json | 0 |
| PlacementSuppliersR3 | build/PlacementSuppliersR3-002.json | 0 |
| PlacementProjectionR3 | build/PlacementProjectionR3-002.json | 0 |
| PlacementSanityR3 | build/PlacementSanityR3-001.json | 0 |
| AuditPlacementContractR3 | build/AuditPlacementContractR3-001.json | 0 |

Final audit output includes `R3_ALL_OWNED_COUNT 377`, `THEOREM_COUNT 150`, `R3_FROZEN_TYPES_FREEZE_SAFE_STD3_PASS`, and `SOURCE_EXISTENCE_OPEN`. The axiom lists for calibration, projection and collar rejection each contain exactly the accepted three axioms.

| Module | Failed official | Failed probes |
|---|---:|---:|
| CorrectedStageR3 | 0 | 1 |
| PlacementGeometryR3 | 0 | 2 |
| PlacementSuppliersR3 | 0 | 1 |
| PlacementSanityR3 | 0 | 2 |
| All other modules/helpers | 0 | 0 |

All20 probes, including the lead's prepared Imp001, are archived with source snapshots and logs. Probe evidence remains diagnostic. The official receipts are the compilation evidence for delivered modules. Every final persistent file is hashed by CHECKPOINT.sha256, with the handoff and census bound by HANDOFF.sha256. The final statement/proof manifests are checked by the throwing audit. `INPUT_INTEGRITY.json` verifies the revision1/2 frozen bytes against their original manifests.

## Three points for the reviewer

1. Check the corrected finite carrier as a literal finite union of nodeBlock images, its physical boundary formula and exact corrected standard-child calibration. The prefix quotient-to-subspace homeomorphism and geometric §10 realization remain open. Raw comparisons are separate frozen obligations.
2. Check the stable finite-image restriction in source_eq. The inverse chart values and exact atlas union fix the retained smooth structure on every finite overlap. The producer still owes atlas coverage/compatibility and rounded smooth finite exteriors.
3. Check the collar quantifiers. Admissible-collar existence is separate, the combined output selects source and collar jointly, and the old OpenCassonPlacement projection uses the same selected collar plus explicit raw finite and frame comparisons. Whole/window row10 normalization remains separately scoped.
