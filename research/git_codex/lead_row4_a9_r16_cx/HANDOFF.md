# LEAD-R16-CX-A9 handoff

Started 20:13:12 UTC. Work is under `research/git_codex/lead_row4_a9_r16_cx`. No frozen file was changed. The two-sided tube remains refuted in the literal complement. The A9 statement asks for a homotopy of the original sphere and uses the containing handle, so D6 requires no change to its clauses.

## T1 — done

`LANE_STATUS.md` traces the frozen interfaces and gives the precise unresolved supplier signatures. In particular, the universal compression bridge quantifies over every existing `R,E`. The pinned A9 only needs a compatible choice of `E` for the consumer. Extending an argument for selected compatible geometry to the universal frozen bridge is a separate obligation.

## T2 — done

- `A9X.foldNativeRead_regular` and `foldWindow_native_eval`, `A9XFoldWindow-001.json`, official exit 0. The original model cap on each side of the cylinder has a rank-two literal read for `27/32 < ‖z‖ < 29/32` in a strict inward chart of the actual `Handle Q`. The two coordinates give independent angular and radial derivatives. The chart is open by invariance of domain for the literal strip embedding into the original product-of-disks handle.
- `A9X.collarWindow_native_regular` in `A9XAnnulusWindow-001.json`, official exit 0, extends the verified native rank to `3/4 < ‖z‖ < 16/17` on both caps. This includes the full closed repair support and both interpolation interfaces. The radial derivative remains nonzero off the plateau, and the phase derivative is nonzero on the plateau.
- `A9X.foldStageRead_regular` and `foldRootRead_regular`, `A9XStageWindow-001.json`, official exit 0. The normalized chart agrees with the prescribed right-port block chart up to the explicit invertible affine coordinate change. The root-chart result uses the frozen `RootChartsCompatible` premise and membership in the chart system's regular locus.
- `A9X.foldFromOriginal`, `A9XFoldHomotopy-002.json`, and `foldTrack_fixedCutoff`, `A9XFoldMarks-001.json`, official exit 0. The patch is supported in `13/16 ≤ ‖z‖ ≤ 15/16` and the additional homotopy fixes the exterior, the original cutoff circle and the entire original torus side. The composition with `row3InwardRoundedFromOriginal` fixes the original torus side, including both rims. The repair uses `δ = 1/16` for the preceding inward rim rounding.

## T3 — reduced

- `torusTransverseOnceTarget_of_native` reduces the frozen geometry target to `nativeCoreTorusTarget`. The open construction includes proper literal extended cores, their full-regular reads and basings, and full-regular torus reads with one diagonal transverse hit and off-diagonal avoidance. For A9 the corresponding premise is `compatibleNativeCoreTorusTarget`, including the consumer smooth-stage compatibility and old-core normal crossings.
- `immersionOfFiniteReads` assembles one full immersion from finitely many reads of the same terminal map. `torusCompressionBridgeTarget_of_rounding` reduces the frozen bridge to `roundedAtlasTarget` and `commonPairedPositionTarget`. The open rounded-atlas supplier still needs the rim windows and their join to the proved collar at radius 16/17, the join at radius 3/4 and the rest of the original cap, and actual full-regular atlas coverage.
- `foldFamilyCorePosition` produces one moved sphere with finite intersections against every old core from `NativeFamilyProblem`. `familyProblem_of_preparation` supplies the compact windows. The open joint support and preparation data are `familyPreparationTarget`. The remaining geometric coefficient and common basing calculation is `nativeFamilyCoefficientTarget`, which can choose the atlas orientations used for the move.
- `whitneyDualOfOutput` proves algebraic-to-Whitney conversion on exactly the original intersection records. `a9Target_of_compressionBridge` reduces A9 to the pinned compatible geometry and the frozen compression bridge. `A9X.a9Target_of_nativeFamily` combines the reductions at the exact frozen A9 type. The universal Row 3 targets and `a9Target_holds` remain open.

## Throwing audit

`A9XAudit-002.json` exited 0 at 21:16:12 UTC. It checked exact theorem types and source-module ownership, 474 owned declarations and 89,090 constants in the closure. The axiom set is exactly `propext`, `Classical.choice`, and `Quot.sound`. The audit rejects the old two-sided rounding dependencies. All 25 final source modules have matching official exit-0 receipts, including their source, environment, object and log hashes.

## Reproduction

Use the official receipts in `build/`. Shared import contention caused three initial official watchdog exits. The final environment was regenerated with the lead's `mkscope_from.py`, prepending a local index of the original first-owner object paths. The original order and fallback paths remain in place. `environment/index_search_path.py` and its bindings manifest reproduce the index without modifying an upstream object. Final receipts bind the indexed environment, local sources and compiled local objects. The bindings manifest records the original path of each indexed object root.

The lead can retain the frozen A9 statement and choose whether to prioritize proving the universal bridge or proving the compression geometry on the compatible A9 consumer alone.
