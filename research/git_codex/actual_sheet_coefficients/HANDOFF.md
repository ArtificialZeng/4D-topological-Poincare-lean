# CLI4 handoff: actual sheet coefficients

New scope only: `research/git_codex/actual_sheet_coefficients/`.
Task: `CX-CODEX4-ACTUAL-SHEET-COEFFICIENTS`, reported dispatch `851e6cb19`.
Predecessor ALL66 (`c0fba7018`) is preserved. Root's ALL103 local sign API
(`42ca31bfa`) is imported from its supplied objects. No Git/model dispatch or
foreign writes; host owns any commit. No ordinary review wait is required.

Import `ActualSheetCoefficientConsumers` using this scope's
`environment/environment.json` search path. Namespace:
`Poincare4D.ActualSheetCoefficients`.

Exports:

- `actualSheetCoefficientFinal`: all three frozen contracts.
- `actualOriginalSheetCoefficientTarget_holds` and expanded
  `actualOriginalSheetCoefficientConsumer`: actual original-sheet coefficient,
  internally derived ±1/invertibility, preimage independence, actual germ
  derivative and actual meeting calculation.
- `actualCoordinateChangeTarget_holds` and expanded
  `actualCoordinateChangeConsumer`: actual chain-rule Jacobians and coefficient
  invariance under explicitly positive source/ambient determinants.
- `computedCoefficientBoundaryTarget_holds` and expanded
  `computedCoefficientBoundaryConsumer`: same matching/smooth constituent
  arcs/continuous fillings/corner velocities, using the computed coefficients.
- `originalMeeting_difference_determinant`: actual difference determinant
  `[A,-B]` equals `[A,B]` by root's two-column determinant law.

The boundary raw inputs are original smooth injective sphere immersions into
the same actual half-space 4D model, original injective derivatives and actual
complementary tangent ranges, finite common image, actual fixed sheet whiskers,
and zero actual labelled sum weighted by `actualSheetCoefficient`. There is no
extra arbitrary sign, matching, or matrix-invertibility argument, and no
ambient `Boundaryless` assumption. Empty finite intersection is admitted.

Receipts: `CP1.json` (ALL44), `CP2.json` (ALL56), `CP3.json` (ALL63 final all-owned
gate), `verification.json`, `build/*.json`, `build/*.log`, and archived source
snapshots. Three raw Targets are frozen under `environment/*target-freeze.json`.
All failed attempts are retained. The final manifest includes every delivered
source/object/evidence file. Recheck without recompiling:

```sh
cd /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_sheet_coefficients
python3 environment/verify_delivery.py
```

For a deliberate recompilation, use only `python3 environment/build.py MODULE`
in dependency order, then refresh affected checkpoints and verification. The
wrapper records actual official435 execution, source/environment hashes and
watchdog evidence; unchanged watchdog-killed attempts are refused.

Remaining DAG: global orientation/chart and geometric coefficient comparison
→ actual whiskered group-ring identification and vanishing producer → C3
whole-corner collar/rounding and C2 manifold-relative immersion → smooth
immersed/framed/embedded/disjoint Whitney disks → DET/Whitney moves → actual
geometric cancellation → same-W product → original theorem. This packet
closes the local coefficient interface and conditional boundary consumer only.
