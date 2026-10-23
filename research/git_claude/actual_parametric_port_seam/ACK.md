# ACK — CL-ACTUAL-PARAMETRIC-PORT-SEAM

- Contract: integration `9293b2ae5`, `coord/lead/tasks/CL-ACTUAL-PARAMETRIC-PORT-SEAM/TASK.md`.
- Predecessor: my CL-ACTUAL-STAGE-POSITIVE-BLOCK-COVER (proof `356d37626`, handoff `e09df33ed`) is received and is not
  redone.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_parametric_port_seam/`.
- No root edits. Root's Stage global pasting (`finiteStageMappingCylinderTarget`, freeze `1f97ff261`) is root's and is
  not built here.

## Target (to freeze FIRST, full raw)

The only new definition: `radialMark t a := (a.1, normalContraction (unitInterval.symm t) a.2)`, which scales the
ORIGINAL normal vector by `t`. Unchanged: `Block`, `Cut`, `blockRay`, `globalRay`, `explicitAttachMap`, `correctedMark`
and `torusBoundary`.

1. Parent. For every `sign : Fin n → Bool` (`n = 0` included), `count`, `k`, root's exact `hscope`/`hr`/`hRW`, and
   `a ∈ torusBoundary (count k)`: some `b : Cut sign` has `b.val.val = explicitAttachMap sign count k a` and, for all
   `t`, `globalRay … (b,t) = explicitAttachMap sign count k (radialMark t a)`.
2. Child, block ray. For every `sign : Fin c → Bool` and `a ∈ torusBoundary c`: some `b : PositiveBoundary sign` has
   `b.val = correctedMark sign a` and, for all `t`, `blockRay sign (b,t) = correctedMark sign (radialMark t a)`.
3. Child, global ray. The same for `b : Cut sign` and `globalRay`, for every admissible child `W`/`R`/`hscope`/`hr`/`hRW`.

There is no success input of any kind: no seam compatibility, marking equality, MC or embedding. Subtype membership is
PRODUCED in the proof.

## Planned route (direct references only)

- Parent:
  - `explicitAttachMap = tube ∘ torusCoordinates`, with normal part `(r_k/normalRadius) • a.2`, so the normal has norm
    `r_k` on the torus boundary.
  - `b = annularBase k (z,(q,0))`, with `q` the unit direction; then root's `globalRay_param`.
  - Root's `portRay_inner`: `tube k (z, seamNormal q t)`, and `seamNormal = (r_k t) • q`.
- Child:
  - the block corner `actualKinkyCornerTarget_holds` gives membership in the positive boundary;
  - `blockRay = homotopyFun ∘ symm`;
  - `homotopyFun_outerMark` and root's `markingTwist_contraction` (`50123c16d`).
- Child, global: my `negative_mem_exterior` (`260f2fa89`), `cut_eq` and root's `globalRay_exterior`.

Environment: owned objects FIRST, then root's COMMITTED `actual_finite_stage_mapping_cylinder` environment at
`fa183027d` verbatim (41 entries). Root's working copy is modified and uncommitted.
