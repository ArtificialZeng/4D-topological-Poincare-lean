# ACK — CL-ACTUAL-FINITE-STAGE-ATLAS

- Contract: integration `762e8acee`, `coord/lead/tasks/CL-ACTUAL-FINITE-STAGE-ATLAS/TASK.md`, as relayed by the user.
- Start condition met: the previous task, CL-ACTUAL-CORRECTED-FINITE-ATLAS, is sealed (proof `23a1f4c23`, handoff
  `2825a374d`; seven receipts and ALL156 checked by the user).
- Owner: Claude-Q, same session. Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_finite_stage_atlas/`.
- Root's active `actual_stage_star_neighborhood` and every frozen supplier are imported READ-ONLY as compiled objects;
  nothing in them is edited.

## Division of work (from the contract)
- Root owns `starNeighborhoodTarget` (freeze `30dac370c`): `starMap`, `starOpenSet` openness, whole-seam
  openness and boundary transport. I do NOT duplicate any of it.
- I own:
  1. off-all-seams single-block OPEN patches, with exact agreement of the retained boundary with the block's physical
     boundary;
  2. the full `Stage T N` cover by those patches and root's star patches;
  3. transport of my corrected finite atlas (`23a1f4c23`) through the star input, and the atlas assembly.

## Final target (to freeze FIRST, full raw)
```
∀ T N (x : Stage T N), ∃ e : OpenPartialHomeomorph (Stage T N) (EuclideanHalfSpace 4),
  x ∈ e.source ∧ HalfSpaceBoundaryRestriction.Compatible e (retainedStageBoundary T N)
```
It covers all original `T`/`N`, including `N = 0` and zero-kink nodes. It takes no atlas, embedding, neighbourhood,
collar, boundary-correctness or success input.

Consequences: the chosen `ChartedSpace`, `IsManifold (𝓡∂ 4) 0`, boundary = the SAME `retainedStageBoundary`, and
second countability.

## Interim
A plainly CONDITIONAL assembly theorem whose only extra input is EXACTLY root's frozen `starNeighborhoodTarget`. It is
not final acceptance. The final theorem must call root's proved target with no extra input. If root's proof is not
available when my assembly is done, I commit the conditional theorem and record the exact pending call, without
relabelling anything as DONE.

Not claimed: smooth, Kirby or framing structure, Lemma 4.3/4.4, MC/annuli/reembedding, DET, the product. No push, no
new agent, model or account.
