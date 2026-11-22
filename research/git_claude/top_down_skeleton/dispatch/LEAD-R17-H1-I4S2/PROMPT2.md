# LEAD-R17-H1-I4S2 — continuation 2 (the first session was cut by a provider quota after 19 minutes)

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.
Then read the lane brief `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/LEAD-R17-H1-I4S2/PROMPT.md`.
It is still your task, unchanged: the same targets, gate roots and boundary conditions. This file only adds the state.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_stage2`
- Module prefix `I4T` as in the lane brief. HARD TIME BOX: 120 minutes from YOUR start; final message by minute 115.

## State you inherit

A session of ANOTHER model worked on this brief from 14:15Z to 14:35Z (2026-11-22) and was cut in mid-work by a quota
limit. It sent no final message. Everything it produced is on disk: `PROGRESS.md` (its log), `TRUTH.md`, `source/` with the
receipts in `build/`, the probes in `dev/probe/`. Treat all of it as the work of another author: you are also
its independent reviewer. Verify a claim before you build on it — a truth verdict above all (rule 3.1 of the common rules).

What the log says (NOT yet checked by the lead): T1 is finished with the verdict SURVIVES-WITH-CAVEATS — `TRUTH.md`
(85 lines): the residue `I4S.I4Stage2ControlledGeneratorStep` was not refuted on an actual tail, but (a) it is equivalent to a
global homological condition that none of its hypotheses implies ("G0 = ker ∂; the residue forces ∂ = 0", module
`I4TConnecting`), and (b) the frozen move predicate `i4AllowedR22` ignores the placement, so half-disk `.mixed s`
two-handles ARE allowed moves (`i4AllowedR22_mixed_two`, module `I4TRouteEvidence`) — route B of the lane brief is open.
`I4TRankStep` (official exit 0) states a NEW, weaker residue with its reduction to the frozen target. `I4TClassKill.lean` is
in `source/` WITHOUT a receipt. `TRUTH.md` refers to a `HANDOFF.md` that was never written.

Your order of work: (1) 20 minutes at most — check the two claims that decide the route: is "the residue forces ∂ = 0"
compiled as stated, and is ∂ ≠ 0 possible on a tail satisfying ALL hypotheses of the residue (then the residue is FALSE:
compile the refutation; an uncompiled geometric instance is not one)? Append to `TRUTH.md` under "Continuation 2".
(2) The new residue of `I4TRankStep`: it is UNREVIEWED — attack it (rule 3.1), give its non-vacuity fact, and name the
producer of every input. (3) T2 of the lane brief by route B: prove the frozen `I4C.I4Stage2ArchFreeR23 R` through `.mixed`
two-handle steps (or through the new residue, if it survived your attack): `I4T.i4Stage2ArchFreeR23_holds`. (4) T3.

## Rules of the continuation

- Append to `PROGRESS.md`; your first line says "continuation 2" and your model. Do not delete or rewrite the modules the
  first session built officially; if one is wrong, add a corrected module under a new name and record why. A module in
  `source/` without an official receipt is yours to finish or to move to `dev/` — `source/` must end with exit-0 receipts only.
- `HANDOFF.md` covers BOTH sessions' results, in the classes of rule 3.6 (PROVED / REDUCED / REFUTED / NOT BUILT).
- Final message, first line: `CLOSED` only if `I4T.i4Stage2ArchFreeR23_holds` has an official exit 0 with the exact frozen type.
