# ACK — CL-ACTUAL-STAGE-POSITIVE-BLOCK-COVER

- Contract: integration `8adb7f8df`, `coord/lead/tasks/CL-ACTUAL-STAGE-POSITIVE-BLOCK-COVER/TASK.md`, as relayed by the
  user.
- Predecessor: CL-ACTUAL-GLOBAL-PORT-NEGATIVE is received (proof `cd6042b6a`, handoff `a6aa40d9f`) and is not redone.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_stage_positive_block_cover/`.
- Root semantic reading: see `ROOT_SEMANTIC_REVIEW.md`. It covers root `1ffbb2aa8`, finds no concrete defect, and
  states its independence limits.
- No root edits. Root's global ray gluing/relative MC (`GlobalPortRelative`, live) is not touched or imported.

## Target (to freeze FIRST, full raw), for EVERY original `T`, `N`, `d ≤ N`, `v`
`localPositivePiece T N d v := if d < N then Subtype.val '' cut (T.sign d v) else positiveBoundary (T.sign d v)`.
1. `stageBlock T N d hd v ⁻¹' positiveBoundary T N = localPositivePiece T N d v`.
2. `positiveBoundary T N = ⋃ d : Fin (N+1), ⋃ v, stageBlock … '' localPositivePiece T N d v`.
3. Every piece is compact and closed, and the restricted `stageBlock` into the SAME Stage positive boundary is a closed
   embedding.

`N = 0` and zero-kink nodes are included. No Stage MC, ray, atlas, covering or range input.

## Route
- My `positiveBoundary_eq`/`blockPositive_eq` (`277c1cada`) and root's `stageBlock_mem_iff`/`keptBlock`.
- The open-port identification: `parentMark (explicitAttachMap) '' traceInterior = ⋃ k, tube k '' {‖w‖ < r_k}`, with
  every parameter preserved. This links `keptParent` to the literal `cut`.
- The root face meets only the root block (my open off-seam root patch).
