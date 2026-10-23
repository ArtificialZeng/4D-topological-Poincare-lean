# ACK — CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR

- Contract: integration `6e7bb844f`, `coord/lead/tasks/CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR/TASK.md`, as
  relayed by the user.
- Predecessors are sealed and read-only:
  - corner: proof `1c05fca8c`, handoff `5a99abd90`;
  - finite Stage atlas: proof `4f238add9`, handoff `3688f9a8a`, with its kept Gate-001 failure.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_stage_positive_boundary_successor/`.
- Root's scopes are imported READ-ONLY as compiled objects:
  - MC target: freeze `81ac6b6de`, raw fix `1f97ff261`;
  - successor adjunction: `1ad4c5ef`, handoff `ba796c212`;
  - retained boundary: `d6dc3bf60`.
- No root edits and no ray construction.

## Target (to freeze FIRST, full raw), every original `T`, `n`, NO success/presentation/chart/closure input
With `newOpenMarks T n := {a : NewMarks T n | ‖a.2.2‖ < normalRadius}` and
`oldPositiveCut T n := positiveBoundary T n \ nextAttach T n '' newOpenMarks T n`:
1. `stageMap T (Nat.le_succ n) ⁻¹' positiveBoundary T (n+1) = oldPositiveCut T n`;
2. for every `w`, `stageBlock T (n+1) (n+1) le_rfl w ⁻¹' positiveBoundary T (n+1) =
   ActualReembeddingContract.positiveBoundary (T.sign (n+1) w)`;
3. the exact cover of `positiveBoundary T (n+1)` by the two families of images;
4. `IsClosed (oldPositiveCut T n)`, and its restricted map into `positiveBoundary T (n+1)` is a closed embedding.
   The same holds for every child's block positive boundary.

## Route
- `positiveBoundary T m = retainedStageBoundary T m \ stageRootMark '' (open normal interior)`, from my all-height
  corner rim iff. The single-block analogue follows from root's block corner.
- Old pieces: compare `keptBlock` between heights `n` and `n+1` per prefix representative. The only change is at
  level `n`, where `keptParent` removes exactly `nextAttach '' newOpenMarks`.
- New children: `keptBlock (n+1) (n+1) w = incomingKept`. The root face never meets a level ≥ 1 block (my open
  off-seam root patch).
- Cover: root's `surjective_fold`. Closedness: preimage of a closure, and closed embeddings.

No push, no agents, no new models.
