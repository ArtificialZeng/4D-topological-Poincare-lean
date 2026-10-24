# HANDOFF: CL-RESUME-FULL-LOCAL-ARC-FORMULA

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_full_local_arc_track_formula/`. Not pushed. Commit author: `Claude proof engineer <claude@local.invalid>`.

## Commits

- ACK: `d8bca2739`.
- Freeze: `c76b75aec`.
- Proof: `9ca5a5378`.
- This handoff also adds one honesty note to `REPORT.md`: the per-piece track formulas are hand substitutions, not Lean theorems.

## For root (full parent-cylinder finite piece cover; time-zero crossing-chart analysis)

- **LEAN_PATH.** Prepend `research/git_claude/actual_full_local_arc_track_formula/objects` to root's COMMITTED `actual_local_track_branch_readout` LEAN_PATH. This is exactly `environment/environment.json`.
- **Imports and names.** `import FullLocalArc`, then use `Poincare4D.ActualFullLocalArcFormula`.
  - `fullLocalArcTarget_holds T w τ hτ t` gives `∃ p`, for EVERY `τ ∈ Icc 0 (1/2)` and `t : I`, both signs, with:
    - `thirdCoreTrack T w t ((circleCoordinate m).symm τ) = blockIn T 1 v (localInclusion … p)`;
    - `closedRealization s p = ((ρ + (1+t) max σ 0) • e^{iθ₁}, (ρ + (1+t) max (-σ) 0) • e^{iθ₂})`, with `(σ, θ₁, θ₂) = arcCoordinates s τ = localCoordinates s (arcLongitudinal s τ, 0, 0)`.
  - `localArcPiecesTarget_holds` gives the endpoints `left/rightParameter` for both signs and the actual pieces:
    - positive `(-L, π/2, π/2)`;
    - negative left `(π/2 - L, π/2, π/2)`, middle `(0, L, L)`, right `(3π/2 - L, 3π/2, 3π/2)`;
    - and `|σ| ≤ 1/8`.
  - Reusable lemmas:
    - `generic_track`: the clipped SDR for ANY `|σ| ≤ 1/8` and ANY phases;
    - `original_coreCircle_arc`, `original_attach_arc`: the closed arc, `τ = 1/2` included;
    - `arcPatch`/`arc_realization`, `polar_mem`, `sigma_bound`, `arcLongitudinal_eq`;
    - `localCoordinates_false_axis`, `localCoordinates_true_left/middle/right`.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| FullLocalArcTarget-001 (frozen) | 0 | 666ce69d14b1 |
| FullLocalArc-001 | 0 | f45ac6cc2f95 |
| AuditFullLocalArc-001 (ALL39, std3, safety, 15 USES, old radialSource window producers NOT used, SUPPLIED ×4) | 0 | 62a961ced0a6 |

## Boundary

- Only the local half `τ ∈ [0, 1/2]` of the core circle is covered; the outside half is not part of this target.
- Not claimed: a smooth immersion, a finite or global image cover, Whitney/DET, the theorem. The original theorem remains OPEN.
- Independent and not done here: Codex-4's positive time-zero cross-chart image cover, and Codex-3's same-sphere reflection enumeration.
