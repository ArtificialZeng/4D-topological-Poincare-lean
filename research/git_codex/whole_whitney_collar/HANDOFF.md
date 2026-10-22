# Handoff: same whole_whitney_collar scope

**PARTIAL core geometry, author compiled. No whole-collar theorem.**

Read `REPORT.md` for the exact proved boundary and remaining DAG. Current accepted evidence is `CHECKPOINT02.json`; the initial recovery is `CHECKPOINT01.json`; full file binding is `MANIFEST.json`.

Most direct next source: `source/TubeMapInterpolation.lean` (`actual_tube_map_interpolation`, `normal_blend_derivative`). It constructs the full smooth tube interpolation and preserves coefficient plateaus/common values. Apply it to the actual local maps from `source/CornerEdgeRibbons.lean` and actual uniform normal-bridge ribbons from `source/ActualCornerRibbonBridge.lean`. `source/CornerTubeOverlap.lean` supplies the exact normal germs and inward velocities needed to prove edge rank. Finish G3b/G4 by actual cutoff/source-scale choices, rank openness, compact widths and overlap gluing; do not replace these by success inputs.

Exact final geometric consumer: `Poincare4D.WholeWhitneyCollar.retained_network_actual_corner_ribbons`. Its C4 NETWORK input has genuine all-real injection/regularity. The weaker frozen raw TubeArcData target does not; keep G0 open until proved. The exact same-D source transfer is already `retained_network_corners_and_source_filling` / `smooth_pair_source_transferred_filling`.

Selected current receipts:

- `build/RawWholeCollarConsumer-003.json`
- `build/AuditWholeWhitneyCollar-002.json` — ALL278 std3/safety across all 18 mathematical modules
- `build/CornerTubeOverlap-004.json`
- `build/NormalFieldBridge-004.json`
- `build/VariableNormalRibbon-008.json`
- `build/ActualCornerRibbonBridge-002.json`
- `build/CornerEdgeRibbons-002.json`
- `build/TubeMapInterpolation-005.json`
- `build/LensSourceComparison-003.json`
- `build/LensFillingTransfer-003.json`

WholeCollarTarget and its original source formulas remain frozen. No predecessor modifications or foreign writes; no Git/model/push. Coordinator commits this packet. CLI4 separately owns actual collar insertion, C2 interior smoothing. Whitney framing/DET/product remain OPEN.
