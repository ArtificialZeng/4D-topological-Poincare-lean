# Same cleared source-chart tangent and genuine smooth region

Task CX-ACTUAL-CLEARED-SOURCE-CHART-TANGENT, contract c19909639.
Proof/source-bound evidence commit: `131bd0389ce3f7ccf06cafc73eb0c93dec15bd70`.

## Actual proved outputs

Namespace `Poincare4D.ActualClearedSourceChartTangent`.

`clearedSourceChartTangentTarget_holds X r O T a c cleared z hz hsame` preserves the same original ambient space, original normal slice, partial source chart and cleared sphere. From `hz : z ∈ c.target` and the actual source germ `cleared =ᶠ[𝓝(c.symm z)] originalSphereMap O T a`, it proves:

- `ContMDiffAt IPlane JFour ∞ (cleared ∘ c.symm) z`;
- injectivity of `mfderiv IPlane JFour (cleared ∘ c.symm) z`;
- its range is literally `ActualOpenEdgeWhitney.originalSheetTangent O T a (c.symm z)`.

The raw `actual_cleared_source_chart_tangent` repeats the entire frozen target type. No global smoothness of cleared or newly selected favorable chart is assumed.

`exists_open_smooth_source_germ_region O T a c cleared K hK hgerm` proves a single open `U` containing K, contained in the same c.target, on which the actual composite agrees with the original sphere composite and is `ContMDiffOn ... ∞`. The true source germs give interior membership in the equality set. Pointwise infinity smoothness is not used to assert openness.

## Direct consumer import

Object directory: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cleared_source_chart_tangent/objects`.
Import `ClearedSourceChartTangentCore` for the derivative output, or `ClearedSourceChartSmoothRegion` for both results. Source and object paths are recorded in environment/environment.json and the accepted receipts. The existing d205388d9 original open-halfdisk package supplies the actual same-c germs.

## Actual validation

Official Lean 4.35.0: Target001, Core003, SmoothRegion001, Raw001 and Audit001 all exit 0, zero warnings. Final receipt `build/AuditClearedSourceChartTangent-001.json`: ALL 6 / PRIVATE 0 / GENERATED 2; exact target/main/raw, standard-three axiom dependencies and owned safety PASS. Accepted source bytes, snapshots, logs, environment and compiled objects were verified against source-bound receipts. Failed attempts remain retained. This is author verification, not independent semantic review.

## Remaining original obligations

The actual disk-side tangent transport, common real-axis derivative, clean plane intersection and adapted stationary-chart construction are consumed in separately assigned work. This packet does not claim a globally smooth cleared sphere, full BoundaryData, embedded Whitney disk, DET, actual handle cancellation, or full Poincare theorem. No foreign source edits, supplier rebuild, extra model calls, UI activity or push.
