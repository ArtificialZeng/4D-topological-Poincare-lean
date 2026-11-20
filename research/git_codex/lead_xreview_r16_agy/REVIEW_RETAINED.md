# Independent Review of Retained Geometry R4 (`lead_retained_geometry_r4_cx`)

Reviewed scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_retained_geometry_r4_cx` (`RGXStatements.lean`, `RGXActual.lean`, `RGXAdapters.lean`, `RGXLocalCollar.lean`, `RGXSanity.lean`, `RGXAudit.lean`, `RGXConsumers.md`, `REVIEW_NOTE.md`).
Frozen R3 baseline: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/lead_placement_contract_r3/source/{PlacementGeometryR3.lean, ControlledSBPlacementTargetR3.lean}` and `lead_row8_local_collar/source/LocalCollarTarget.lean`.
Sibling comparison: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_retained_geometry_r4_agy` (`RGA*`).
Freeze & build verification: `STATEMENT_FREEZE.sha256` (`cd95fc53...`) matches `source/RGXStatements.lean`; `REDUCTION_FREEZE.sha256` (`bdcc432f...`) matches `source/RGXActual.lean`; all 6 official builds (`RGXStatements`, `RGXActual`, `RGXAdapters`, `RGXSanity`, `RGXLocalCollar`, `RGXAudit`) exit 0 (`RGX_AUDIT_PASS owned=293 closure=87217 axioms=[Quot.sound, Classical.choice, propext]`).

## 1. Declaration-by-Declaration Audit (`RGXStatements.lean` vs R3 & Decision D7)

`RGXStatements.lean` (80 lines, importing only `PlacementSanityR3`) contains **zero** proof or legacy bloat:
- `RetainedGeometryR4` (`RGXStatements.lean:14-35`) vs `PlacementContractR3.RetainedGeometry` (`PlacementGeometryR3.lean:95-116`): **17 fields, identical names, binders, order, and types, with the single change** `regular_eq : regular = (D.q '' D.limitSet)ᶜ` (line 27) replacing the intrinsic half-space locus (`PlacementGeometryR3.lean:108`).
- `SourcePlacementR4` (`RGXStatements.lean:37-52`) and `sourceTheorem51TargetR4` (`54-55`) vs `ControlledSBPlacementTargetR3.lean:11-29`: verbatim modulo `RetainedGeometryR4`; both `smooth_retained` and `smooth_regular` are preserved verbatim (with `geometry.regular` now the off-limit locus).
- `CollarLiftR4`, `collarLiftTargetR4`, `ControlledSBPlacementR4`, `controlledSBPlacementTargetR4` (`RGXStatements.lean:57-79`) vs `ControlledSBPlacementTargetR3.lean:52-74`: verbatim modulo `SourcePlacementR4`.
- **Machine-checked diff:** `RGXAudit.lean:109-148` runs an automated constructor telescope comparison (`R3_FIELD_COMPARISON_PASS`) confirming exact binder/type identity for all four structures with exception count `= 1` (`regular_eq`) on `RetainedGeometryR4` and `0` on the other three. This is strictly stronger than manual inspection.
- **Sanity & non-vacuity (`RGXSanity.lean:13-158`):** Proves `offLimit_isOpen`, `retained_subset_offLimit`, `RetainedGeometryR4.isOpen_regular`, and `RetainedGeometryR4.retained_subset_regular` unconditionally for arbitrary `D : SBDefiningData T`, and ports all R3 projection/sanity lemmas (`closedEmbedding`, `retained_not_compact`, `toPlacement`, `projection_root`, `retained_interior`, `root_not_stage_frontier`, `no_finiteStage_retained`, `no_surjective_K_map`, `lift_boundary_condition`, `chart_has_finite_origin`, `finite_chart_agrees`). One nice theorem from `RGASanity.lean:114` missing here: `RetainedGeometryR4.regular_subset_intrinsic` (confirming `regular` still sits inside the old intrinsic manifold locus).
- **Consumer audit (`RGXConsumers.md:1-81`):** Accurate and thorough (even auditing `dev/probe`, `lead_obligation_register`, and `lead_row8_local_collar`). Confirms no downstream proof projects R3 `regular_eq` or any revision's `smooth_regular`.

Compared to `RGAStatements.lean` (193 lines, importing `ControlledSBPlacementTargetR2`, `ActualSBDefiningData`, and `LocalDiffeomorph` to freeze the open compatibility and legacy bridge records inside the same file), **`RGXStatements.lean` is much cleaner and more minimal as the canonical R4 contract file** (with the reduction frozen separately via `REDUCTION_FREEZE.sha256`).

## 2. Residual Comparison: `CertifiedOffLimitCompatibility` (`RGX`) vs `ActualCertifiedStageCompat` (`RGA`)

Both models independently found the exact same genuine obstruction in `ActualSBDefining.actualSBDefiningData T hT` (`ActualSBDefiningData.lean:34,47`):
- On `ActualStableStage.definingData T hT` (which agrees definitionally with `actualSBDefiningData T hT` on every non-atlas field and uses the coherent explicit seam atlas `ActualExplicitSeam.smoothStage`), **both** `RGXActual.retainedGeometryR4_explicit` (`RGXActual.lean:23-44`) and `RGAActualRetained.retainedGeometryR4_explicit` (`RGAActualRetained.lean:62-64`) close `Nonempty (RetainedGeometryR4 _)` **unconditionally**.
- On literal `ActualSBDefining.actualSBDefiningData T hT`, `smoothStage n := certifiedSmoothStage T n` uses an opaque per-stage `Classical.choice` from `Nonempty (SmoothStage T n)`. Since `SmoothStage T n` carries no cross-stage transition compatibility between `n` and `m`, cross-stage smoothness is not derivable from the record type alone.

Comparing the two frozen residual predicates:
- **CX's `CertifiedOffLimitCompatibility` (`RGXActual.lean:95-98`):**
  `∀ n m c d, Compat (certifiedOffLimitChart hT n c) (certifiedOffLimitChart hT m d)`.
  Directly states `contDiffGroupoid ∞ (𝓡∂ 4)` compatibility of the transported off-limit charts. *Pros:* 4-line definition; feeds `isManifoldOf` directly (`RGXActual.lean:192-200`), keeping the entire T2 reduction in one 284-line file (`retainedGeometryR4_actual_of_compatibility`, lines 251-282). *Con:* phrased in terms of transported quotient charts (`transport`, `offLimitPoint`), slightly closer to the `regularManifold` conclusion in disguise.
- **AGY's `ActualCertifiedStageCompat` (`RGAStatements.lean:124-133`):**
  `∀ n m (h : n ≤ m) x, (D.finiteModel n x).val ∉ ⋃ v, D.region n v → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (stageMap T h) x`.
  *Pros:* intrinsic to `Stage T n` and `stageMap T h`, with no mention of `offLimit` or `transport`; names the exact geometric property that `certifiedSmoothStage` lacks. *Con:* requires a 255-line transport module (`RGACertifiedCompat.lean`) to derive `Compat`.
- **Mathematical equivalence:** The two predicates are **logically equivalent**. `RGACertifiedCompat.certOffChart_compat` (`RGACertifiedCompat.lean:97`) formally proves `ActualCertifiedStageCompat → CertifiedOffLimitCompatibility`. Conversely, since `offLimitPoint hT n` and `offLimitPoint hT m` are open embeddings satisfying `offLimitPoint m (stageMap T h x) = offLimitPoint n x` on `offStageDomain hT n n` (`mem_offStageDomain_stageMap`), chart `Compat` of `certifiedOffLimitChart` directly yields `C^∞` local diffeomorphism of `stageMap T h` at every `x ∈ offStageDomain hT n n`.
- **Strategic takeaway:** Neither residual should be proved for opaque `Classical.choice`; downstream consumers of `actualSBDefiningData` should switch to `ActualStableStage.definingData T hT`, where `RetainedGeometryR4` is already closed unconditionally.

## 3. Review of `RGXLocalCollar.lean` and `RGXAdapters.lean`

- **`RGXLocalCollar.lean` (136 lines) — major advantage of `RGX`:**
  Faithfully ports `LocalCollar.SourceRootChart` and `LocalCollar.localCollarTarget` (`LocalCollarTarget.lean:22-32`) to `SourceRootChartR4` (`RGXLocalCollar.lean:14-18`) and `localCollarTargetR4` (`21-24`), and proves `localCollarTargetR4_holds` (`132-134`) unconditionally with all auxiliary equalities (`closed_same_source`, `open_same_source`, `closed_lift_eq`, `restriction_lift_eq`, lines 114-129). Confirmed: zero dependence on `S.geometry.regular*` or `S.smooth_regular`. `RGA` completely omitted this R4 port.
- **`RGXAdapters.lean` (255 lines) — sound, with two minor places where `RGA` is leaner:**
  1. `SBDefiningData.toR1` (`RGXAdapters.lean:39-82`) preserves `q`, `positiveFrontier`, `closedAttaching`, `openAttaching` by `rfl` (lines 84-94). However, `RawDefiningComparison` (`RGXAdapters.lean:18-30`) asks the caller to supply `spines : PlacementContract.SpineData T`, `rawStage : ∀ n, PlacementContract.SmoothStage T n`, and a `Diffeomorph`. `RGAAdapters.lean:46-81` is strictly leaner: `FiniteSpinesAssembly.allNodeSpines T` discharges `spines` unconditionally, and `pullbackChartedSpace` builds `rawStage` from a mere `Homeomorph`.
  2. `SourcePlacementR4.toR2` (`RGXAdapters.lean:148-225`) honestly isolates `OffLimitIsIntrinsic S.defining` (`98-99`), proving that adapting R4 *backward* into frozen R2 `SourcePlacement` inevitably re-introduces DEFECT #7.
  3. Consumer instances: `compact_frontier_singletonR4` (`RGXAdapters.lean:248-253`) genuinely calls `ActualBetaDesign.BetaPresentation.compact_frontier_singleton` (real Beta consumer), whereas `geometricAssociationProducerTargetR4_iff` (`232-236`) is only `Iff.rfl` and `jointAssociationMeetingProducerTargetR4` (`238-244`) is a definition without an invoked theorem. By contrast, `RGAConsumerExamples.lean:35-91` instantiates four real downstream theorems (including `JointAssociation.Meeting.ConsumerBinding.beta_common_instantiation` through the full R4→R2 adapter, plus `BetaInterior` and `BetaSphereBridge`).

## 4. Verdict and Canonical Choice

- **Verdict on `RGX`: `ACCEPT`.**
- **Canonical choice: `RGX` (`lead_retained_geometry_r4_cx`).**
  `RGX` has the decisively cleaner frozen contract (`RGXStatements.lean` at 80 lines with zero legacy/proof imports), automated R3↔R4 constructor verification in `RGXAudit.lean`, compact single-file `RGXActual.lean` reduction, and the already-proved `RGXLocalCollar.lean` port of `lead_row8_local_collar`. Port onto `RGX` from `RGA`: (1) the real consumer theorems in `RGAConsumerExamples.lean:35-91`, (2) the leaner R1 adapter (`allNodeSpines` + `pullbackChartedSpace`, `RGAAdapters.lean:46-81`), (3) `RGACertifiedCompat.certOffChart_compat` (`ActualCertifiedStageCompat → CertifiedOffLimitCompatibility`), and (4) `RGASanity.regular_subset_intrinsic` (`RGASanity.lean:114`).
