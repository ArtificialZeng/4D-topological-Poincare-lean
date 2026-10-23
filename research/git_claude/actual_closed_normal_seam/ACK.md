# ACK — CL-ACTUAL-CLOSED-NORMAL-SEAM

Contract: integration `ac13fb95e`, `coord/lead/tasks/CL-ACTUAL-CLOSED-NORMAL-SEAM/TASK.md`.
Author: Claude-Q, branch `agent/claude-q`, NEW exclusive scope `research/git_claude/actual_closed_normal_seam/`.

Task: the actual 4D port seam with the ENTIRE closed normal disk, in the SAME quotient. Neither the strict-normal
`GlobalPlumbingSeam` source nor the 3D `GlobalPlumbingBoundarySeam` is a substitute.

- Source `S = {(z,w) | R − 1/32 < ‖z‖ < R + 1/32, ‖w‖ ≤ r}`.
- `F` on `S`: the low tube inclusion for `‖z‖ ≤ R`, and `outsideInclusion (center b + z, w)` for `‖z‖ ≥ R`.
- Required for `F`:
  - continuity, injectivity, and `IsOpenEmbedding` for the inherited topology, with a NEW relative-openness proof;
  - literal low/high formulas on the closed pieces;
  - original boundary iff `‖w‖ = r`;
  - agreement with `localInclusion (localPorts (b,(z,w)))` on every port;
  - the strict and boundary seams are restrictions of `F`.
- Finite transport to every actual `sign`, `k`, `b` through the `FiniteKinkGeneratorTubes` common quotient:
  `IsOpenEmbedding`, literal representatives, physical boundary iff `‖w‖ = r`, coverage of every finite closed port.

Preserved:
- my closed-port transitions `5c0cb5b04` (consumed where useful);
- root's `actual_concave_collar_coverage` (not touched);
- all existing source and WIP.

Order: ACK; read the canonical `GlobalPlumbingSeam`/`Open`, `GlobalPlumbingBoundarySeam`, `FiniteSeamCharts` and
quotient criteria; freeze Target/Raw; prove in an auto-archiving probe; official435 build; std3 gate with
`@exactRaw`; pins; code commit; separate handoff.
No sorry/admit/new axioms, no new agents or models, no push.
