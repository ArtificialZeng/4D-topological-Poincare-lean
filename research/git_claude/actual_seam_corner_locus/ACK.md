# ACK — CL-ACTUAL-SEAM-CORNER-LOCUS

- Contract: integration `62e09bebb`, `coord/lead/tasks/CL-ACTUAL-SEAM-CORNER-LOCUS/TASK.md`.
- Predecessor: my spec `d64b094c4` (`NEXT_LEAF.md`, a proposal, not a theorem) is handed off (`4a5f63ece`).
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope `research/git_claude/actual_seam_corner_locus/`.
- Root's interior smooth atlas (`0464d6044`/`235286524`) is neither duplicated nor imported.

## Target (to freeze FIRST, full raw, after probing the actual formula path)

Same original objects: `ExplicitFiniteGeneratorTubes.tube sign k`, with the FULL CLOSED normal disk.
- `cornerTorus sign k := localInclusion sign k '' {p | ‖(closedRealization p).1‖ = normalRadius ∧
  ‖(closedRealization p).2‖ = normalRadius}`.
- `tubeCornerParams sign k := tube sign k ⁻¹' cornerTorus sign k`.
- `seamCornerLocusTarget`, for every `n` and `sign`:
  - clause 1: every other kink's corner is excluded;
  - clause 2: the exact preimage formula, in which `p.1` is the first-half phase `((t/2 : ℝ) : loopCircle)` and
    `σ := (localCoordinates (sign k) (longitudinal (sign k) t, Re p.2, Im p.2)).1 = 0`.

The ill-typed proposal notation is corrected to the actual `loopCircle` (= `UnitAddCircle`) coercion. The first-half
phase and the endpoint identifications are documented at freeze.

## Route (direct suppliers)

- Transfer through the injective `actualMap`/`oldMap` (`coordinateLift_spec`, `oldMap_local`, `actualMap_local`):
  the Σ-index forces `k' = k`, and the protected single-kink tube equals `localInclusion c`.
- Single-kink model:
  - `ExplicitProtectedTube.tube_apply` (`periodicFamily (z,(Re w, Im w))`), with the first and second halves of
    `periodicFamily` for EVERY transverse `q`;
  - the local half is `localInclusion` of `localBoundaryPoint (physicalPoint (localCoordinates …))`, whose
    `closedRealization` is `polarMap`. Its norms are `firstRadius σ`/`secondRadius σ`, both equal to `normalRadius`
    iff `σ = 0`;
  - the outside half is a corner point only through a port (`adjunction_cell_eq_lower_iff`), and port points have a
    coordinate of norm `portRadius`.

This is a corner LOCUS only. It is NOT piecewise smoothness or framing; sign-specific counts are not claimed unless
proved.
