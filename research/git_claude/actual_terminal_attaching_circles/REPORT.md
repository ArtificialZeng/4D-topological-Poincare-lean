# REPORT — CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES

Contract: integration `a899e9084`, `coord/lead/tasks/CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES/TASK.md`. Author: Claude-Q,
branch `agent/claude-q`, exclusive scope `research/git_claude/actual_terminal_attaching_circles/`.

Commits:
- ACK `7c07cc7f6`;
- first package: freeze `16d017325`, proof `b543a9ca8`;
- second step: freeze `3ed454508`, proof `04813b84e`;
- then this report/handoff.

Environment `5b5137a7…`: own objects, then root's COMMITTED sealed full-MC environment `4634b3ec0` verbatim (49
entries). Root's `actual_stage_boundary_layers` is not imported; both gates check this.

## Part 1 — terminal attaching circles: PROVED

`Poincare4D.ActualTerminalAttachingCirclesProof.terminalAttachingCirclesTarget_holds` proves the frozen
`terminalAttachingCirclesTarget` (sha `d1cc833f`) with std3 axioms, through `@exactRaw`. For every original `T`, `N`,
`v : Vertex T N` and `k : Fin (T.kinkCount N v)`:
- `terminalCircle T N v k : C(loopCircle, PositiveBoundary T N)` has
  `(γ z).val = stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z)`, by `rfl`;
- `IsClosedEmbedding γ`;
- `(γ z).val ∉ negativeFace T N`, the WHOLE root solid torus;
- ports `k ≠ k'` of the same vertex have disjoint circles, and so do ports of different vertices.

Zero-kink vertices make the port quantifier empty; the theorem is not replaced.

Route:
- The lift: root's `localIn T N N v` at the top level, where the local piece is the whole block positive boundary; the
  canonical `originalTube_mem_positive` gives membership.
- The closed embedding: a continuous injection from compact `loopCircle` (injective `stageBlock`,
  `injective_coreCircle`) into a T2 space.
- Avoidance (`tube_ne_rootMark`, valid for an original tube point of ANY block), by the actual quotient classification:
  - same level: injective `stageBlock`, then root's `originalTube_not_negative`;
  - adjacent: `adjacent_block_equal_iff` makes the tube point a child `correctedMark`, which is impossible;
  - far: `far_levels`.
- Disjointness: `disjoint_tubes`, and `same_level`.

**Name resolution.** The contract's `GlobalSelfPlumbing.loopCircle` does not exist (probe 001-N). The domain of the
original `coreCircle` is `DifferentialGeometry.Topology.loopCircle` (= `UnitAddCircle`).

## Part 2 — the zero-time curve of the SAME γ: plain injectivity is FALSE (exact collision PROVED)

`Poincare4D.ActualTerminalZeroTimeProof.terminalZeroTimeCollisionTarget_holds` proves the frozen
`terminalZeroTimeCollisionTarget` (sha `c9c15346`) with std3 axioms, through `@exactRaw`.

For EVERY `T`, `N`, `v`, `k` with **`T.sign N v k = true`** (a negative kink), and EVERY `γ` with the literal values
above:
- `((1/8 : ℝ) : loopCircle) ≠ ((1/4 : ℝ) : loopCircle)`;
- `actualProjection T N (γ (1/8)) = actualProjection T N (γ (1/4))`;
- hence `¬ Injective (fun z => actualProjection T N (γ z))`.

Exact mechanism, all from literal canonical and root definitions:
1. `projection_val`: root's `actualProjection (γ z)` is `stageBlock N v (homotopyFun (T.sign N v) (1, coreCircle k z))`
   (`actualRay_zero`, `actualRay_local`, top `localRay = blockRay`, `blockRay (b,0) = homotopyFun (1,b)`).
2. With canonical `coreCircle_eq_original` and `coreProjection_first_half`, the point `z = t/2` gives
   `localInclusion k (localHomotopy (sign k) (1, oldLocalCore (sign k) t))`.
3. For sign `true`:
   - `oldLocalCore true t` has polar coordinates `polarMap (shear (s,0,0))` with
     `s = longitudinal true t = π/2 − 1/8 + t(π + 1/4)`;
   - for `t = 1/4` and `t = 1/2`, `s` is in `[π/2, 3π/2]`, so `shear (s,0,0) = (0,s,s)`. This is the corner torus
     `‖z‖ = ‖w‖ = normalRadius`, a whole arc, not a point;
   - there `retractionAmbient C` is exactly `0` (canonical `polar_equal_retraction_zero`), because both coefficients
     vanish when the two radii agree.
4. Since `closedPlumbingHomeomorph` is injective, both local points coincide. Equal block points give equal Stage
   points.

**Leaf.** The canonical local centre arc of a NEGATIVE kink lies on the corner torus for the whole middle phase, and
the original time-one axes retraction collapses that torus to the origin. The source file
(`LocalArcProjection.lean`, its header) already records this.

**Consequence for the annular-shadow specification.** The zero-time end of the literal circle's shadow is not an
embedded circle for negative-kink terminal ports. An embedded annulus to the spine therefore needs a changed
specification, for example a different original circle or retraction. That decision is root's; nothing was silently
replaced here.

**Positive-sign ports: OPEN (not claimed).** An unverified computation sketch, not a proof:
- `localCoordinates false (s,0,0) = (−s, π/2, π/2)` crosses the corner only at `s = 0`;
- with `C = 2` and `r = 1/8`, the retraction would be the monotone radial `(2a·i, 0)` / `(0, 2|a|·i)`;
- the outside half's base `translation k (gamma t 0)` is injective (canonical `injective_core`).

The leaves still to formalize:
- the sign-`false` local retraction formula, with injectivity;
- finite-block separation: `localInclusion k` axis points against `outsideInclusion` zero-section points meet only at
  ports;
- interior corridor points are not port points;
- translation injectivity.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| TerminalAttachingCirclesTarget | -001 exit 0, 0 warnings | d1cc833f | 403ae476 |
| TerminalAttachingCirclesRaw | -001 exit 0, 0 warnings | f81f1b3a | ce95568d |
| TerminalAttachingCircles | -001 exit 0, 0 warnings | 2a8caa98 | db1effb7 |
| GateTerminalAttachingCircles | -001 exit 0, 0 warnings | e199fd10 | 5b42d5ff |
| TerminalZeroTimeTarget | -001 exit 0, 0 warnings | c9c15346 | 8db138d7 |
| TerminalZeroTimeRaw | -001 exit 0, 0 warnings | e3c4090d | 0964bcc0 |
| TerminalZeroTime | -001 exit 0, 0 warnings | 8fc159b4 | 5b0b90a1 |
| GateTerminalZeroTime | -001 exit 0, 0 warnings | 056426a9 | a44c287b |

Gates:

| | Gate 1 | Gate 2 |
|---|---|---|
| owned declarations | ALL16 (private 0, generated 2) | ALL22 (private 0, generated 6) |
| producer closure | 82,216 constants | 82,562 constants |
| target collaring names | 0 | 168, via `nodeBlock` |
| upstream collaring names | 168, via `nodeBlock` | 168, via `nodeBlock` |

Both gates have zero owned direct references, transitive std3 axioms and safety checks, and both assert root's
boundary-layer modules NOT imported. Each USES list names the exact canonical and root lemmas.

`SUPPLIER_PINS.json`: 18 supplier objects. Every research-scope supplier object matches the olean sha of a receipt
committed at `4634b3ec0`.

## Remaining

- Positive-sign zero-time injectivity (above).
- The annular-shadow specification change for negative kinks (root decides).
- Boundary layers and annuli (root, `actual_stage_boundary_layers`).
- Smooth/locally-flat/Kirby structure, 4.3, CH and DET.

The original theorem is incomplete. There is no completion percentage.
