# HANDOFF — `LEAD-R16-AGY-RETAINED`

Date: 2026-11-21 (UTC 19:41–20:14, ~33 min / 90 min time box).
Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_retained_geometry_r4_agy` (module prefix `RGA`).
Original theorem `poincare_4d_topological`: **INCOMPLETE**. `sourceTheorem51TargetR4` and `controlledSBPlacementTargetR4` remain **OPEN**.

## Deliverables & Status

| Target | Status | Modules / Files & Main Declarations | Official Build |
|---|---|---|---|
| **T1** | **DONE** | `source/RGAStatements.lean` (frozen, `STATEMENT_FREEZE.sha256` = `d9cb7b07c12c...`), `RGAConsumers.md`. `RetainedGeometryR4` changes ONLY `regular_eq` to `regular = (D.q '' D.limitSet)ᶜ`; `SourcePlacementR4`, `sourceTheorem51TargetR4`, `CollarLiftR4`, `collarLiftTargetR4`, `ControlledSBPlacementR4`, `controlledSBPlacementTargetR4` match R3 verbatim. Independent grep confirms zero downstream consumers read `RetainedGeometry.regular*` or `SourcePlacement.smooth_regular`. | `RGAStatements-001` exit 0 |
| **T2** | **DONE (explicit unconditional) + REDUCED (literal `actualSBDefiningData`)** | `source/RGAActualRetained.lean`: `retainedGeometryR4_explicit : Nonempty (RetainedGeometryR4 (ActualStableStage.definingData T hT))` and `exists_actualSBDefiningData_with_retainedGeometryR4` proved **unconditionally** (no hypotheses beyond `T, hT`). `source/RGACertifiedCompat.lean` + `source/RGACertifiedReduction.lean`: `retainedGeometryR4_actual_of_stageCompat : ActualCertifiedStageCompat T hT → Nonempty (RetainedGeometryR4 (ActualSBDefining.actualSBDefiningData T hT))`. | `RGAActualRetained-001`, `RGACertifiedCompat-001`, `RGACertifiedReduction-001` all exit 0 |
| **T3** | **REDUCED (exact explicit legacy bridges) + 4 REAL CONSUMER THEOREMS PROVED** | `source/RGAAdapters.lean`: `r3ToR1SBDefiningData` (`K`/`Retained`/`positiveFrontier`/`closedAttaching`/`openAttaching` preserved by `rfl`; `SpineData T` supplied unconditionally by `FiniteSpinesAssembly.allNodeSpines T`; remaining R1 fields bundled in `RawSBDataBridge`), `r3ToR2SBDefiningData`, `r4ToR2RetainedGeometry`, `r4ToR2SourcePlacement` (remaining legacy/DEFECT #7 fields bundled in `SourcePlacementR4ToR2Bridge`). `source/RGAConsumerExamples.lean`: `beta_geometry_iff_interiorConditions_r3`, `beta_recognition_of_compact_core_r3`, `jointAssociation_beta_common_instantiation_r4`, `sourcePlacementR4_retainedStage_openEmbedding_r2`. | `RGAAdapters-001`, `RGAConsumerExamples-001` both exit 0 |
| **T4** | **DONE** | `source/RGASanity.lean`: `isOpen_offLimit_general`, `retained_subset_offLimit_general` (for arbitrary `D : SBDefiningData T`), `RetainedGeometryR4.isOpen_regular`, `retained_subset_regular`, `regular_subset_intrinsic`, plus verbatim R4 ports of all R3 projection and sanity theorems and a `fail_if_success` R4-to-R3 cast guard. `REVIEW_NOTE.md` (25 lines ≤ 40). | `RGASanity-001` exit 0 |
| **Audit** | **DONE** | `source/RGAAudit.lean`: verifies Lean 4.35.0, `STATEMENT_FREEZE.sha256` via `shasum -a 256 -c`, 20 exact types via `Meta.isDefEq`, 5 open target defs, 295 owned declarations across 7 modules, 87,304 transitive closure declarations, zero forbidden declarations, axioms strictly `{propext, Classical.choice, Quot.sound}`. | `RGAAudit-001` exit 0 |

## Key Findings Requiring Lead Decisions

1. **T2 (`ActualSBDefining.actualSBDefiningData` vs `ActualStableStage.definingData`):**
   `ActualSBDefining.actualSBDefiningData T hT` defines `smoothStage n := Classical.choice (ParentCollarLead.smoothStageTarget_holds_nov18 T n)`. Because `Nonempty (SmoothStage T n)` is a `Prop`, `Classical.choice` picks an arbitrary, uncoupled `SmoothStage T n` at each stage independently; cross-stage smooth compatibility (`ActualCertifiedStageCompat T hT`, frozen in `RGAStatements.lean`) is NOT derivable from `Nonempty (SmoothStage T n)`. By contrast, `ActualStableStage.definingData T hT` (identical on every non-atlas field, using `ActualExplicitSeam.smoothStage T`) closes `RetainedGeometryR4` **unconditionally** (`retainedGeometryR4_explicit`).
   - **Recommended decision:** Standardize on `ActualStableStage.definingData T hT` as the canonical defining-data witness (retiring the `Classical.choice`-based `certifiedSmoothStage` wrapper), closing T2 unconditionally without any open compatibility obligation.

2. **T3 / DEFECT #9 (Why adapting R4 backward into frozen R1/R2 is self-defeating):**
   - `PlacementContractR2.SourcePlacement` contains `retainedGeometry : PlacementContractR2.RetainedGeometry defining`, whose frozen `regular_eq` is still the **old intrinsic half-space locus**. Therefore ANY adapter `SourcePlacementR4 → PlacementContractR2.SourcePlacement` MUST assume `IntrinsicRegularMatchesOffLimit S.defining` — **re-introducing DEFECT #7 (the exact Whitehead/Moise/Loop obstruction R4 eliminates)** — in addition to raw-vs-corrected stage comparisons (`RawTowerComparison`, `Stage5SmoothComparison`), raw `ZeroFramingCalibration`, `finite_smooth`, and R2 `SmoothStage` extras.
   - Meanwhile, our grep (`RGAConsumers.md`) confirms that `ActualBetaDecomposition`, `BetaIntFromFields`, `BetaRecognitionAdapter`, `JointAssociationTarget`, and `JointMeetingTarget` NEVER read `ZeroFramingCalibration`, `finite_smooth`, `regular_eq`, or `smooth_regular`.
   - **Recommended decision:** Re-target Row 10 consumers (`ActualBetaDecomposition`, `JointAssociationTarget`, `JointMeetingTarget`) directly to `PlacementContractR3.SBDefiningData` / `PlacementContractR4.SourcePlacementR4` (R4) rather than inhabiting the legacy R1/R2 bridges `RawSBDataBridge` / `SourcePlacementR4ToR2Bridge`.

## Official Build Receipts (All 8/8 Passed Attempt 1, Zero Warnings)

| Module | Lines | Receipt | Exit | Peak RSS (KiB) | Source SHA-256 (prefix) |
|---|---:|---|---:|---:|---|
| `RGAStatements` | 193 | `build/RGAStatements-001.json` | 0 | 4,495,680 | `d9cb7b07c12c` |
| `RGASanity` | 259 | `build/RGASanity-001.json` | 0 | 4,478,560 | `04af891d380c` |
| `RGAActualRetained` | 75 | `build/RGAActualRetained-001.json` | 0 | 4,445,712 | `53c1041dbd14` |
| `RGACertifiedCompat` | 255 | `build/RGACertifiedCompat-001.json` | 0 | 4,497,984 | `48618e76d2ab` |
| `RGACertifiedReduction` | 171 | `build/RGACertifiedReduction-001.json` | 0 | 4,480,080 | `95ae42fdd03b` |
| `RGAAdapters` | 231 | `build/RGAAdapters-001.json` | 0 | 4,476,800 | `1add4ca5eac5` |
| `RGAConsumerExamples` | 111 | `build/RGAConsumerExamples-001.json` | 0 | 4,576,176 | `e9a4e17d7159` |
| `RGAAudit` | 231 | `build/RGAAudit-001.json` | 0 | 5,117,136 | `06c6da2003c7` |

Boundary compliance: writes restricted exclusively to `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_retained_geometry_r4_agy`; sibling scope `lead_retained_geometry_r4_cx` never read; no Git state changes, installs, network calls, or sub-agents.
