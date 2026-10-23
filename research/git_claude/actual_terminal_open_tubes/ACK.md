# ACK — CL-ACTUAL-TERMINAL-OPEN-TUBES

- Contract: integration `9703e6031`, `coord/lead/tasks/CL-ACTUAL-TERMINAL-OPEN-TUBES/TASK.md`.
- Predecessor: CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES is finished and handed off (`b543a9ca8`, `04813b84e`,
  `7c0b733c6`). Root consumed it in `actual_terminal_annular_shadows` (`1ea969c9a`/`083d11666`).
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_terminal_open_tubes/`.
- Root's `actual_positive_stage_collar` (the open collar of the positive ray) is neither duplicated nor imported.
- No original circle or ray is changed.

## Target (to freeze FIRST, full raw)

For every original `T`, `N`, `v : Vertex T N` and `k`, an
`E : C(loopCircle × ball (0:Plane) (radius (T.sign N v) k), PositiveBoundary T N)` with:
- `(E p).val = stageBlock T N N le_rfl v (tube (T.sign N v) k (p.1, ⟨p.2.val, ball_subset_closedBall p.2.property⟩))`
  for EVERY `p`, keeping every normal parameter;
- `IsOpenEmbedding E`;
- every `(E p).val` lies outside the WHOLE `negativeFace T N`;
- `E (z, ⟨0, _⟩) = terminalCircle T N v k z`, my SAME literal circle, with the actual zero-ball witness.

Also pairwise disjoint ranges for all distinct dependent ports `⟨v,k⟩ ≠ ⟨v',k'⟩`.

No supplied chart, open image, embedding, collar or separation premise.

## Route (reuse, no reproof)

- Canonical `isOpenEmbedding_interiorBoundaryTube`: the open disk interiors are open in the block's physical boundary.
- The whole terminal tube is off ALL other blocks (my `offSeamSet`):
  - same level: `same_level`;
  - incoming parent: `adjacent_block_equal_iff` together with root's `originalTube_not_negative`;
  - far: `far_levels`.

  The terminal level has no outgoing children.
- My `isOpenEmbedding_restrict` (stageBlock over the open off-seam set) and `offSeam_boundary_iff` (the retained Stage
  boundary there is the block's own boundary), with my `positiveBoundary_eq` (Stage positive boundary ⊆ retained):
  - an open `V` with `V ∩ boundarySet = range interiorBoundaryTube` is pushed into the Stage;
  - its trace on `PositiveBoundary T N` is exactly the tube image.
- Avoidance: my `tube_ne_rootMark`. Disjointness: `same_level` and `disjoint_tubes`.

Environment: owned objects, then root's COMMITTED terminal-annuli environment (`083d11666`) verbatim.
