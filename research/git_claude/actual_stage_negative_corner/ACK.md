# ACK — CL-ACTUAL-STAGE-NEGATIVE-CORNER

- Contract: integration `8a57af7d9`, `coord/lead/tasks/CL-ACTUAL-STAGE-NEGATIVE-CORNER/TASK.md`, as relayed by the user.
- Predecessor: CL-ACTUAL-FINITE-STAGE-ATLAS is sealed (proof `4f238add9`, handoff `3688f9a8a`). It is not redone or
  edited; its Gate-001 failure receipt stays in that scope.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_stage_negative_corner/`.
- Root's `actual_finite_stage_mapping_cylinder` (frozen target `81ac6b6de`; raw namespace fix `1f97ff261`, target
  bytes unchanged) and all suppliers are imported READ-ONLY as compiled objects. I do not touch root's full MC,
  finite spine or transport work.

## Target (to freeze FIRST, full raw), for EVERY original `T`, `N`, with NO new input
```
positiveBoundary T N ∩ negativeFace T N = stageRootMark T N '' torusBoundary (T.kinkCount 0 (rootVertex T))
∀ a, stageRootMark T N a ∈ positiveBoundary T N ↔ ‖(a.2 : Plane)‖ = normalRadius
```
- `positiveBoundary` is root's literal `closure (retainedStageBoundary T N \ negativeFace T N)` and `negativeFace` is
  root's `range (stageRootMark T N)`; neither is redefined.
- `N = 0` and zero-kink cases are included. The MC presentation and the corner equality are not assumed.

## Route
1. The whole root face is off every seam: an explicit outgoing port never meets a corrected mark (root's
   `explicit_ne_corrected`, the canonical adjacent-block relation).
2. So near the root face, `Stage` is my open off-seam patch of the root block (`StageOffSeam`, `4f238add9`), where the
   retained boundary is the block's physical boundary.
3. Transport the closure through that OPEN patch; a closed embedding alone is not used as if it were open.
4. Reduce to root's proved block-level corner `ActualKinkyBlockCorner.actualKinkyCornerTarget_holds`.

If a specific local fact is missing, I will state its exact typed obligation. Not claimed: full MC, smooth/Kirby
structure, Lemma 4.3, DET, the product. No push, no agents.
