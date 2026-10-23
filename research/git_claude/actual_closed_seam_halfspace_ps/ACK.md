# ACK — CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS

Contract: integration `f9c177a64`, `coord/lead/tasks/CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS/TASK.md`.
Author: Claude-Q, branch `agent/claude-q`, NEW exclusive scope `research/git_claude/actual_closed_seam_halfspace_ps/`.

Task: standard half-space boundary charts and regular physical readouts on the original closed ports with normal norm
`r`. This is the fourth family of root's finite boundary classification `6bbdd0c86`.

- Chart on `H = Ici 0 × ℝ × ℝ²`, with `w = (r − h) • exp(c + θ)` and `D = {h < r/2, θ ∈ (−π,π),
  R − 1/32 < ‖z‖ < R + 1/32}`.
- `e_c : D → ClosedSource` is an open embedding.
- `finiteClosedSeamMap ∘ e_c` is an open embedding into the SAME `FiniteKinkPlumbing.Space`, with boundary iff
  `h = 0`.
- Every original port with `‖p.2‖ = r` is hit at height = angle = 0.
- Exact low/high physical readouts: C∞, with injective derivative at every `d : D`, including `h = 0`.

Reuse:
- MY closed-normal seam `977e69632`/`3c1d312e9`; its full closed source is preserved, not shrunk;
- root's `OutsideSheetRank.physical_contDiff` and the global `physical_derivative_kernel` from
  `actual_finite_outside_sheet_ps` (`6bbdd0c86`), with no re-done polar derivative;
- canonical `radialWindow` and angle windows.

NOT claimed: global differentiability of the quotient, Stage PS transitions, framing, DET.
Order: ACK; read the suppliers; freeze Target/Raw; prove in an auto-archiving probe; official435 build; std3 gate
with `@exactRaw`; pins; proof commit; separate handoff. No push, no new agents or models.
