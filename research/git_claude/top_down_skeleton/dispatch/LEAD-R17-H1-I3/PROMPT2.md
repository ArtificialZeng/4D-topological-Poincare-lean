# LEAD-R17-H1-I3 — continuation 2 (the first session was cut by a provider quota after 19 minutes)

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.
Then read the lane brief `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/LEAD-R17-H1-I3/PROMPT.md`.
It is still your task, unchanged: the same targets, gate roots and boundary conditions. This file only adds the state.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3`
- Module prefix `I3V` as in the lane brief. HARD TIME BOX: 120 minutes from YOUR start; final message by minute 115.

## State you inherit

A session of ANOTHER model worked on this brief from 14:15Z to 14:35Z (2026-11-22) and was cut in mid-work by a quota
limit. It sent no final message. Everything it produced is on disk: `PROGRESS.md` (its log), `TRUTH.md`, `source/` with the
receipts in `build/`, the probes in `dev/probe/`, and a first `HANDOFF.md`. Treat all of it as the work of another author: you are also
its independent reviewer. Verify a claim before you build on it — a truth verdict above all (rule 3.1 of the common rules).

What the log says (NOT yet checked by the lead): T1 is finished with the verdict SURVIVES — `TRUTH.md` (105 lines), module
`I3VAttack` (official exit 0): `I3V.boundaryCut_complexity_pos` (no cut at complexity 0), `I3V.linked_update_at_one_iff`
(at complexity 1 the leaf's instance is equivalent to "every two-move result is settled"), `I3V.settled_iff_zero_linked_state`.
T2a (the proof of the leaf) is NOT BUILT; the last step was a probe of `I3VRestrict` (a restriction lemma), exit 0, with an
official receipt present.

Your order of work: (1) 20 minutes at most — re-examine the SURVIVES verdict as an adversary: `TRUTH.md` argues the
complexity-one case by an UNCOMPILED topological check ("is every two-move result settled?"); either compile that check or
find the instance where it fails; attack complexity ≥ 2 as well, where the equivalence does not apply (several contours on
one disk, a cut whose arc separates two contours). Append your verdict to `TRUTH.md` under a heading "Continuation 2".
(2) T2a of the lane brief: `I3V.linkedHalfCutUpdateLeaf_holds`, then `I3V.i3GeometryW_holds`. (3) T2b only if you refute.

## Rules of the continuation

- Append to `PROGRESS.md`; your first line says "continuation 2" and your model. Do not delete or rewrite the modules the
  first session built officially; if one is wrong, add a corrected module under a new name and record why. A module in
  `source/` without an official receipt is yours to finish or to move to `dev/` — `source/` must end with exit-0 receipts only.
- `HANDOFF.md` covers BOTH sessions' results, in the classes of rule 3.6 (PROVED / REDUCED / REFUTED / NOT BUILT).
- Final message, first line: `CLOSED` only if `I3V.i3GeometryW_holds` has an official exit 0.
