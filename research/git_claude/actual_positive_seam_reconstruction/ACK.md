# ACK — CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION

- Contract: integration `14ddde77c`, `coord/lead/tasks/CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION/TASK.md`.
- Predecessor: my CL-ACTUAL-PARAMETRIC-PORT-SEAM (proof `29618909f`, handoff `9efc1c34d`) is received; its forward
  formulas are REUSED, not redone.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_positive_seam_reconstruction/`.
- No root edits. Root's uncommitted `StageRay*` drafts are not imported.

## Target (to freeze FIRST, full raw)

The same `n`/`sign`/`count`/`W`/`R`/`hscope`/`hr`/`hRW` as my committed `ParametricPortSeamTarget`, with its
`radialMark` IMPORTED (not redefined). Four clauses, all parameters quantified:

1. Parent. `t ≠ 0` and `globalRay (b,t) = explicitAttachMap k a` imply some `c ∈ torusBoundary (count k)` with
   `b.val.val = explicitAttachMap k c` and `a = radialMark t c`.
2. Child, block ray. `t ≠ 0` and `blockRay (b,t) = correctedMark a` imply some `u ∈ torusBoundary c` with
   `b.val = correctedMark u` and `a = radialMark t u`.
3. Child, global ray. The same as 2 with `b : Cut sign`, `globalRay` and `b.val.val`, for every admissible `W`/`R`.
4. Clock uniqueness. For `u, v` on the rim and `s, t ≠ 0`: `radialMark s u = radialMark t v → s = t ∧ u = v`.

The hypotheses are only the actual point equalities. No normalized point, nonzero normal, embedding, saturation or
output is assumed.

## Planned route (direct references only)

- Nonzero normal `a.2`:
  - normalize: `c' = (a.1, (normalRadius/‖a.2‖) • a.2)` lies on the rim, the clock is `t' = ‖a.2‖/normalRadius`, and
    `a = radialMark t' c'`;
  - my forward formulas (`parent_seam`/`child_block_seam`/`child_global_seam`) at `(c',t')`;
  - then positive-time injectivity gives `(b,t) = (b',t')`: root's `globalRay_injOn_positive` (sealed GlobalPortCylinder)
    or the block MC's `positiveRay_injective` via `blockRay_positive`.
- Zero normal:
  - the hit point is an actual spine point: the core via `coreBoundary` ⊆ core, or the port spine at time 1 through
    `center = 0`;
  - this contradicts root's `globalRay_time_zero_of_core` or the block `positiveRay_away`.
- Clause 4: compare normal norms (`s·normalRadius = t·normalRadius`), then cancel the positive scalar.

Environment: owned objects, then my sealed `actual_parametric_port_seam` objects, then root's COMMITTED `fa183027d`
environment verbatim.
