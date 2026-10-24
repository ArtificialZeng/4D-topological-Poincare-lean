# HANDOFF — CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS

Status: **DONE (author-compiled).**
- ACK `063a95d02`, freeze `4dbfa4151`, proof `057141356`, report `359b82c9d`.
- Accepted gate: Gate-001, ALL67, std3, `@exactRaw`, zero warnings.
- Receipts: `build/ClosedSeamHalfspaceTarget-001.json`, `build/ClosedSeamHalfspaceRaw-001.json`,
  `build/ClosedSeamHalfspace-001.json`, `build/GateClosedSeamHalfspace-001.json`.

## Consumer API

Module `ClosedSeamHalfspace`, namespace `Poincare4D.ActualClosedSeamHalfspaceProof`. For the `LEAN_PATH`, see
`environment/environment.json`.

- Frozen (`ActualClosedSeamHalfspaceNext`): `domain`, `zOf`, `wOf`, `seamPair`, `chartPoint c`,
  `halfspaceChart sign a c`, `lowPhysical sign a c`, `highPhysical a c`, and `closedSeamHalfspaceTarget`.
- `closedSeamHalfspaceTarget_holds`.
- Chart: `isOpen_domain`, `isOpenEmbedding_chartPoint`, `chartPoint_coe`, `sourceProduct`, `parameters`.
- Finite: `isOpenEmbedding_halfspaceChart`, `halfspaceChart_mem_boundary_iff` (iff `h = 0`), `port_hit`
  (every rim port at `h = θ = 0`, `c = arg p.2`).
- Readouts: `low_readout`, `high_readout`, `contDiff_lowPhysical`/`highPhysical`,
  `injective_fderiv_lowPhysical`/`highPhysical`, `lowPhysical_eq`/`highPhysical_eq` (root `physical 0 false`).

## For root

This supplies the fourth (closed-port, `‖w‖ = r`) family of your `every_original_boundary_point` cover with
half-space charts in the SAME quotient and literal full-rank physical branches.

Not done: full Stage PS transitions, quotient differentiability, K4 framing, DET, infinite Casson, the theorem. No
push. No new agents or models.
