# HANDOFF — CL-ACTUAL-CLOSED-NORMAL-SEAM

Status: **DONE (author-compiled).**
- ACK `32189b792`, freeze `46c9e9999`, proof `977e69632`, report `8390ac8ef`.
- Accepted gate: Gate-001, ALL106, std3, `@exactRaw`, zero warnings.

## Consumer API

Module `ClosedNormalSeam`, namespace `Poincare4D.ActualClosedNormalSeamProof`. For the `LEAN_PATH`, see
`environment/environment.json` (official435 only).

- Frozen (`ActualClosedNormalSeamNext`): `closedSource`, `lowPiece`/`highPiece`, `lowTube`, `highOutside`,
  `highCorridor`, `closedSeamMap negative b`, `finiteClosedSeamMap sign a`, and `closedNormalSeamTarget`.
- `closedNormalSeamTarget_holds`.
- One kink:
  - `isOpenEmbedding_closedSeamMap`, `continuous_/injective_closedSeamMap`, `isOpenMap_closedSeamMap`;
  - `closedSeamMap_low`/`_high`, `closedSeamMap_mem_boundary_iff`;
  - `portPoint`, `closedSeamMap_port`/`_port_outside`;
  - `closedSeamMap_strict`, `closedSeamMap_boundary`;
  - `localCoords`/`outsideCoords` with the recovery lemmas, `localCoords_second_le`;
  - `band`, `closedSource_eq`, `not_isOpen_closedSource`.
- Finite:
  - `closedLift`, `isOpenEmbedding_closedLift`, `oldMap_closedLift`, `closedLift_low`/`_high`;
  - `finite_low`/`_high`/`_eq_actual`, `isOpenEmbedding_finiteClosedSeamMap`;
  - `finite_high_coordinates`, `finite_mem_boundary_iff`, `finite_port`.

## For root

These charts supply the closed-normal seam neighbourhoods of the finite-block piecewise-regular boundary atlas. In
chart coordinates the boundary sheet is exactly `‖w‖ = r`. Your `actual_concave_collar_coverage` covers the remaining
local windows. My closed-port transitions (`5c0cb5b04`) give the affine change between the low and high
coordinates.

Not done: full Stage PS, framing/K4, DET, infinite Casson, the theorem. No push. No new agents or models.
