# HANDOFF: CL-RESUME-ORIGINAL-OPPOSING-BOUNDARY-CURVE

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_original_opposing_boundary_curve/`. Not pushed. Commit author: `Claude proof engineer <claude@local.invalid>`.

## Commits

- ACK: `823f51d2f`.
- Freeze: `a5ab2183f`.
- Proof: `b8c1bd4b3`.

## For root and Codex-4

- **LEAN_PATH.** Prepend `research/git_claude/actual_original_opposing_boundary_curve/objects` to my committed `actual_original_torus_compact_incidence` LEAN_PATH, whose tail is root's committed `actual_original_disk_foldback` path. This is exactly `environment/environment.json`.
- **Import.** `import OppBoundary`, namespace `Poincare4D.ActualOriginalOpposingBoundaryCurve`.
- **Producer.** `opposingBoundaryCurveTarget_holds T hT w` gives `K = closedBall 0 R`, `0 < R`, and `‖z0‖ < R` (`z0 = ↑(originalDiskGluing T w (originalHit T w))`). For ANY `g` with `ContMDiff IPlane JFour ∞ g` (in particular your new `g`), it also gives:
  - `ContMDiff 𝓘(ℝ, ℝ) JFour ∞ (boundaryCurve T w g)`;
  - `boundaryCurve T w g '' Icc 0 (2π) = g '' sphere 0 R`;
  - compact and closed boundary image;
  - `OriginalSingleTorusIncidence … (g|K) (originalDiskGluing (originalHit)) → Disjoint (g '' sphere 0 R) (ieMarkedChart '' unitTorus)`.
- **For `fixedCurveCapAvoidanceTarget`.** Take `κ = Unit`, `c _ = boundaryCurve T w g` and `K _ = Icc 0 (2π)` (`isCompact_Icc`).
- **Lemmas.** `circle_image` (any `R > 0`), `hit_norm`, and the definitions `boundaryRadius`, `boundaryCurve`.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| OppBoundaryTarget-001 (frozen) | 0 | 8eeb5c3f424f |
| OppBoundary-001 | 0 | a91498e150e9 |
| AuditOppBoundary-001 (ALL12, std3, safety, 18 USES, CONSUMES ×2, SUPPLIED ×2) | 0 | b361b0185af7 |

## Boundary

- Not claimed: that the boundary of `g` is embedded or `γ` injective, a boundary-fixed regularisation, the cap, Whitney/DET, the theorem. The original theorem remains OPEN.
