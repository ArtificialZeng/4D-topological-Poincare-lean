# REPORT — CL-ACTUAL-GLOBAL-PORT-NEGATIVE

Contract: integration `9ab0d2ba5`, `coord/lead/tasks/CL-ACTUAL-GLOBAL-PORT-NEGATIVE/TASK.md`. Author: Claude-Q, branch
`agent/claude-q`, exclusive scope `research/git_claude/actual_global_port_negative/`.
Commits: ACK `7af3560fe`, freeze `cba2939bb`, proof `cd6042b6a`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualGlobalPortNegativeNext.globalPortNegativeTarget` (sha `ff074901`) is PROVED:
`Poincare4D.ActualGlobalPortNegativeProof.globalPortNegativeTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `b4fc1b60`).

It holds for ALL `n` (zero included), original `sign`, and admissible `W, R, hscope, hr, hRW`, on root's ACTUAL
glued `globalProjection`/`globalRealization` (checkpoint `a9d555fd3`):
- **`expandedEdge_image`**: `Subtype.val '' expandedEdge sign = edge sign`. Every original negative boundary base has
  an actual `Cut` lift, and nothing else lies in the expanded edge. There is no edge-lifting premise.
- **`globalProjection_edge`**: `MapsTo (globalProjection …) (expandedEdge sign) (expandedCoreEdge sign)`.
- **`globalRealization_negative`**: `globalRealization … '' expandedNegativeCylinder … = negativeFace sign`. This is
  the WHOLE original negative face, core circle and full normal disk included.

The literal frozen definitions are:
- `expandedEdge sign := {b : Cut sign | b.val.val ∈ negativeFace sign}`;
- `expandedCoreEdge sign := {c : allPortSpine sign | c.val ∈ coreBoundary sign}`;
- `expandedNegativeCylinder := product '' (expandedEdge ×ˢ univ) ∪ original '' expandedCoreEdge`, both for root's
  `globalProjection`.

## Route

- `negative_mem_cut`: a negative-face base is exterior (my `negative_mem_exterior`, `260f2fa89`), hence in `cut` (my
  annular `cut_eq`, `f8e988d4f`).
- `globalRay_edge`, my local negative-ray identity: on the expanded edge, `globalRay (b,t) = blockRay (b.val, t)` at
  every time, by root's `globalRay_exterior`. Root's uncompiled `globalRay_negative` is not a dependency.
- Projection-edge: at time 0 this is `blockProjection`, and then the old `blockProjection_edge`.
- Whole face:
  - `⊆`: the old `blockRay_edge` for edge rays; core-edge points are corrected-mark points.
  - `⊇`: the old `blockRealization_negative_surjective`. Each old edge ray `(a,t)` is realized as the product point
    `(⟨a, cut lift⟩, t)` with the SAME value. Each old core-boundary point `c` is realized as the expanded-spine point
    `⟨c.val, core part⟩` with the same value.

There is no assumed range, collar, global homeomorphism or positive injection.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| GlobalPortNegativeTarget | -001 exit 0, 0 warnings | ff074901 | 12a25610 |
| GlobalPortNegativeRaw | -001 exit 0, 0 warnings | b4fc1b60 | 4533df6f |
| GlobalPortNegative | -001 exit 0, 0 warnings | 9b3077ef | e7553c46 |
| GateGlobalPortNegative | -001 exit 0, 0 warnings | 3a5b182a | 8c1f54ee |

- Environment sha `1eee45a1…`, in order:
  - own objects;
  - root MC objects FIRST, then root's COMMITTED environment (`17b6454b8` = `a9d555fd3` = HEAD, 39 entries);
  - my exterior objects.
- Root receipts were checked against the live sources and objects (GlobalPortRayAnnulus-002, GlobalPortRayGlue-003,
  GlobalPortRayGeometry-002, GlobalPortRayTarget-002). Pins are in `SUPPLIER_PINS.json` (10 supplier objects).

Gate results:
- **ALL12** (private 0, generated 0): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 42,923 constants.
- **USES**: `globalRay`, `globalRay_exterior`, `globalProjection`, `globalRealization`,
  `blockRealization_negative_surjective`, `blockProjection_edge`, `blockRay_edge`, `negative_mem_exterior`, `cut_eq`.
- Root's in-development `GlobalPortRayPositive` is NOT imported.
- Collaring-type names: none.

Development: 2 probe runs, 1 failing (see `PROBE_PROVENANCE.md`).

## Remaining gaps (OPEN)

- Root: positive-time injection of `globalRay` and the global homeomorphism
  `MappingCylinder globalProjection ≃ₜ Block` (`GlobalPortRayPositive`, in development).
- The whole-face-compatible successor induction and the all-height Stage MC.
- Smooth/Kirby structure, Lemmas 4.3–5.1, infinite Casson, DET, the product.

The original theorem is incomplete. There is no completion percentage.
