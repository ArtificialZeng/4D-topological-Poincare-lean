# ACK — CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES

- Contract: integration `a899e9084`, `coord/lead/tasks/CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES/TASK.md`.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_terminal_attaching_circles/`.
- Root exclusively owns `actual_stage_boundary_layers` (general positive-time boundary layers and annuli of a supplied
  circle). It is not duplicated, read or imported.

## First package (to freeze FIRST, full raw)

For every original `T`, `N`, `v : Vertex T N` and `k : Fin (T.kinkCount N v)`, a `γ : C(loopCircle, PositiveBoundary T N)`
with:
1. `(γ z).val = stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z)` for every `z`;
2. `IsClosedEmbedding γ`;
3. every `(γ z).val` lies outside the WHOLE original `negativeFace T N`.

Also pairwise disjoint ranges for different terminal ports: the same vertex with different `k`, and different
vertices. Zero-kink vertices leave the port quantifier genuinely empty; the theorem is not replaced.

No supplied circle, chart or rebuilt tube.

## Route

- Membership: `coreCircle z = tube k (z, center)` is the value of the original `originalPositiveTube`. At the top
  level the local piece is the whole block positive boundary, so root's `localIn T N N v` gives the subtype lift.
- Closed embedding: a continuous injection from the compact `loopCircle` into a T2 space (`stageBlock` and the tube
  are injective).
- Whole-negative avoidance: classify the actual quotient collision with the root face.
  - Same level (`N = 0`): an injective `stageBlock`, then root's `originalTube_not_negative`.
  - Adjacent (`N = 1`): `adjacent_block_equal_iff` puts the tube point in the child's `correctedMark` range, again
    contradicting `originalTube_not_negative`.
  - Far: `far_levels`.
- Disjointness: `same_level`, an injective `stageBlock`, then `disjoint_tubes`.

## Second step (after the first proof commit)

Check whether the SAME `γ`'s zero-time curve `z ↦ actualProjection T N (γ z)` is injective, from the literal
definitions only. Either freeze and prove it, or report the exact collision or earliest unsupplied leaf. No circle
change, no ray change and no injection input.

Environment: owned objects, then root's COMMITTED sealed full-MC environment (`4634b3ec0`) verbatim.
