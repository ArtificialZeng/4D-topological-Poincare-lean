# LEAD-CX-THREADING (follow-up from the lead to the skeleton reviewer, 2026-11-11): design package 3

Your review is committed (`agent/codex-3 53a3ba1d6`) and adopted: the skeleton author is writing revision 2 from
your findings table, another session takes your package 1. You now AUTHOR your package 3; a different session will
review it.
Boundaries (no sandbox, binding): write ONLY inside the scope named below; everything else is read-only; no Git state changes; no installs, config or environment edits, no sub-agents; Lean 4.35.0 through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe), caps 240 s / 8 GiB; no `sorry`/`admit`/new axioms; three strikes per module (three failed official builds or fifteen failed probes, then stop and record). The original theorem stays INCOMPLETE; these are statements and small conditional lemmas, not existence theorems.
Scope (prepared, restored environment, empty): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_threading_contract`.
Your review scope and all other scopes are read-only.

Task: "Marked framed threading and same-track return contract", exactly as you specified it in (e) 3 and in "Exact
entry point for Casson standardness" of your `REVIEW.md`:
1. `SPEC.md`: the three-step pipeline (controlled reembedding of Theorem 5.1 in a six-stage framed Whitney tower;
   the open Casson pair with attaching region and collar homeomorphic to the standard open 2-handle, Theorem 1.1
   with Addendum A; restriction to compact handle coordinates and transport on the same tracks), with the page and
   line of every source sentence, and for each step the EXACT existing Lean statement that is closest
   (`candidate_cassonHandle_standard`, `CandidatePairStandard`, `CandidateMarkedStandard`, `ModelTowerStandard`,
   `handleThrough_of_modelTowerStandard`, the ideal α-side targets of
   `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/REPORT.md`, the adapter targets of
   `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter`) and what separates them.
2. Frozen statement modules (officially compiled, sha256 in `TARGET_FREEZE.sha256`): the Type-level chosen
   handle-chart record in one actual framed tower (attaching-collar compatibility, exact Whitney framing); the
   return record (nonsingular flow tube, equations relating its endpoints to those charts); separately, the
   actual-open-Casson-pair-to-chart obligation as an explicit unproved statement; the conditional transport lemma
   from a SUPPLIED adequate model/collar chart into the actual level.
3. Prove only the elementary composition/restriction transport; audit module that THROWS on unsafe constants or
   nonstandard axioms.
4. `CONSUMER_OF_ROWS_8_10.md`: the exact statement that rows 8 (reembedding) and 10 (standardness) must deliver so
   that this contract is met, in Lean where the objects exist, in words with the missing definitions named where
   they do not. This file is the specification the α/β work will be measured against.
5. `HANDOFF.md`: status, hashes, three points for an independent reviewer.
STOP after item 5. Final message: status, exit codes, `HANDOFF.md` path.
