# HANDOFF: CL-RESUME-C3-TERMINAL-NEGATIVE-BOUNDARY

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_terminal_negative_boundary/`. Not pushed.

## Commits

- ACK: `5996638d0`.
- Freeze: `206ee58a7`.
- Proof: `560407abc`.

## For root

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_terminal_negative_boundary/objects` to root's committed `actual_c3_rounding_native` LEAN_PATH. This is exactly `environment/environment.json`.
- **Imports and names.** `import C3TerminalNegBoundary`, then use `Poincare4D.ActualC3TerminalNegativeBoundary`:
  - `terminalNegativeBoundaryTarget_holds`: the frozen type.
  - Data: `terminalSource`, `terminalBoundary` (the literal `truncC3Map` at `t₁`, `radialSource … true r`), `t₁_mem`.
  - Readout: `terminal_mem`, with no premise, from `leftPortOffSpineTarget_holds`. Also `terminal_reads_track`, and `terminal_readout` (`fMap` equality plus the actual `lChartDiffeo` inverse).
  - Derivatives:
    - `hasDerivWithinAt_left`: `(3/32, 3/32)` on `Iic (1/8)`;
    - `hasDerivWithinAt_right`: `(0, -(5/4 : ℂ) * I)` on `Ici (1/8)`;
    - `not_differentiableAt`, and `boundary_not_mdifferentiableAt` for `𝓘(ℝ, ℝ) → JFour`.
  - Helpers: `leftBranch`, `rightBranch`, `eqOn_left`, `eqOn_right`, `exp_three_pi_div_two`, `physical_fst_norm`, `physical_snd_norm`.
  - Gluing: `gluing_forces` (ANY `f` with the full gluing identity). The target's clause 3 adds the baseline `f` and the non-`MDifferentiableAt` composite.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| C3TerminalNegBoundaryTarget-001 (frozen) | 0 | 2184f8487505 |
| C3TerminalNegBoundary-001 | 0 | ca496c996609 |
| AuditC3TerminalNegBoundary-001 (ALL46, std3, safety, 17 USES, forbidden old readouts unused, SUPPLIED ×2) | 0 | 774d008c6211 |

## Consequence for the next specification

- The ACTUAL `t₁ = 1/4` boundary has a corner at `r = 1/8`. Any map satisfying the FULL original gluing identity carries that corner.
- So a controlled boundary replacement must be allowed to change boundary values near `terminalSource (1/8)`. It must still preserve the marked retained germ and reprove `OriginalSingleTorusIncidence` and the absence of new intersections.
- Disclosure: `chart_reads_track` appears in the closure only through the base-point witness in root's DEFINITION of `readoutIndex`.

## Boundary

- Not claimed: that the original theorem is false; that global smoothing is impossible; the replacement itself; general smoothing, Whitney or DET. The original theorem remains OPEN.
