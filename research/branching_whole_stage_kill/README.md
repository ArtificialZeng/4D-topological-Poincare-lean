# Actual branching-stage loop killing and infinite-limit simple connectivity

This batch proves simple connectivity of the actual infinite branching plumbing limit for every original `FiniteBranchingPlumbingTower.LevelTree`. The final theorem has no extra loop-killing assumption. The tree data remain purely combinatorial; no manifold, generation, framing or standardness field is added.

Frozen sources:

| Source | SHA-256 | Public declarations |
| --- | --- | ---: |
| `LimitLoopControl.lean` | `20265ad016254d4b868b9060c41ea4c4f38d5f4a4225b5f75347ae1ecbf9a5ed` | 3 |
| `WholeStageKill.lean` | `12f35a07198853d96d79d042eb2ad0019b79340d4ccce5ef1329b38638104272` | 7 |

Namespace: `Poincare4D.BranchingWholeStageKill`.

- `step_killsPi1 T d`: the actual successor map from the complete stage induces the zero fundamental-group map at every source basepoint.
- `step_loop_nullhomotopic T d x p`: every actual based loop becomes endpoint-fixed nullhomotopic after that actual successor map.
- `wholeInclusion_killsPi1 T d`: the actual complete-stage inclusion into the limit kills pi1.
- `loop_nullhomotopic_limit T x p`: every actual limit loop has an endpoint-fixed nullhomotopy.
- `simplyConnectedSpace_limit T`: the actual infinite branching limit is simply connected.

The finite induction starts with the proved nullhomotopy of the entire first step, whose source really is the single root block. At a successor, the preceding-stage statement kills the restriction to the actual parent after postcomposition. Each whole actual child is identified exactly with its next frontier node, whose actual child-core fillings already give a nullhomotopy at the following attachment. The proved ordinary finite-family Van Kampen consumer combines these restrictions. It uses the actual mapping-cylinder comparison, actual disjoint open stars, and actual connected middle overlaps, not a supplied generation assertion or an assumption that a disconnected frontier Sigma is connected. Empty child families, zero kink counts and leaves are included.

The infinite argument uses the already proved compact factorization of every actual based loop through a complete finite stage, with an exact pointwise/path equality. The whole-stage inclusion factors through the next actual successor map. The resulting loop homotopy is cast along the actual basepoint equality, keeping both endpoints fixed. The independently constructed limit paths supply path connectivity. No path connectivity of the open trace complements is assumed.

`LimitLoopControl` exposes three compositional helper statements with local step-killing premises. `WholeStageKill` proves those premises for every actual stage and discharges them in the final theorem; they are not additional hypotheses of `simplyConnectedSpace_limit`.

Official Lean 4.35.0 author verification is **PASS**: eleven frozen raw prerequisites and both own sources were recompiled to fresh objects, with all thirteen complete-source logs empty. All ten public declarations use only `propext`, `Classical.choice`, and `Quot.sound`; there are no forbidden proof tokens or unresolved imports. The 5,207 actual import-header sources and accompanying records give 5,251 unchanged hashes. See `evidence/verification.json`, `evidence/AxiomAudit.lean`, the source logs, and `source-freeze.json`. Independent root review is a separate gate and evidence directory.

This proves loop killing and simple connectivity, not whole-stage-map nullhomotopy, vanishing of every higher homotopy group, contractibility of the limit, preferred Casson framing, Casson-handle standardness, or the final Poincare theorem. No such conclusion is asserted by this batch. Canonical, previous frozen research sources, and historical delivery ZIPs are unchanged.

Replay the author gate from the workspace root with `python3 research/branching_whole_stage_kill/verify.py`.
