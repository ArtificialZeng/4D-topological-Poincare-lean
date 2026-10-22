# Handoff: local CP1 passes; full raw manifold-relative immersion OPEN

Exclusive scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/manifold_relative_immersion/`.

**ALL56 std3/safety PASS**, official Lean 4.35.0 Release. Twelve selected modules, zero selected warnings. Nine failed attempts/source snapshots/logs preserved. No Git/models/push/foreign writes. Host/coordinator commits this scope; no author commit SHA is asserted.

Start with `REPORT.md`, `RECEIPT.json`, `MANIFEST.json`, and `REMAINING_DAG.json`. Verify with `environment/verify_delivery.py`.

Actual useful producers, namespace `Poincare4D.ManifoldRelativeImmersion`:

- `chart_patch_smoothing`: continuous manifold-valued δ, genuine local Euclidean chart, compact K inside nested source room → smooth on K, smoothness retained at every originally smooth point, genuine compact-support relative replacement and continuous homotopy. Other nonsmooth patches may lie outside the chart.
- `chartSupportedImmersionTarget_holds`: smooth δ → native injectivity on new K ∪ arbitrary OLD compact A, retaining A via actual Euclidean C1 stability on A∩B and fixed germs elsewhere. A need not lie in this chart.
- `chartSupportedSmoothTarget_holds`: frozen local smoothing target, actual Euclidean relative-filling supplier.
- `finite_native_chart_cover` / `original_raw_finite_cover`: real finite SOURCE cover from original raw compactness/interior data, with radius-three compact patches subordinate to native chart sources and interior. Empty core allowed.
- `relativeReplacement_trans`, `finite_chain_replacement`, `chartPath_interior`: actual homotopy/support composition (zero-step included) and interior trace control.
- `exact_raw_chart_patch_smoothing`, `exact_raw_chart_immersion`: expanded LOCAL raw consumers, no successful output/stability/homotopy assumptions.
- `empty_raw_modification`: actual U=∅ raw branch, d=δ, empty support, constant homotopy.

Do not call this a complete full raw Final. `manifoldRelativeImmersionTarget` remains an unproved frozen definition. `RemainingManifoldTasks.lean` gives exact OPEN propositions, not assumptions used in the local consumers or axioms:

1. `nativeInteriorChartTarget`: native halfspace atlas → genuine Euclidean4 partial diffeomorphism at each interior point, explicit real identification with ℂ×ℂ.
2. `finiteManifoldSmoothingTarget`: execute finite patches while retaining future chart ranges, processed smooth cores, and interior working image. The source cover is done; this analytic induction is not.
3. `finiteManifoldImmersionTarget`: compact native rank-failure core inside U, finite repair preserving old immersed compact loci and future chart ranges. Then combine the two real inductions into the frozen full raw consumer using the proved composition machinery.

C3 whole cornered collar/source transfer and C4 signed smooth geometry were left untouched. No Boundaryless actual X/W; no framing, generic double-point, DET or full Poincare claim.

Freeze caveat: Target001–002 failed on notation; Target003 passed, then source stayed frozen. A premature first chart-extension invocation failed importing the target before it was available. This deviation and all attempts are recorded explicitly. All substantive proof attempts followed the passing target.
