# LEAD-CX-TRIAD (follow-up from the lead to the LEAD-CX-H7 session, 2026-11-11): design package 1

Your H7 scope was committed as a PARTIAL result (`agent/codex-4 a793c214c`). The skeleton of §10 has since been
written (scope `research/git_codex/lead_section10_skeleton`) and independently reviewed:
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md` (read sections (a) H1–H2, (b), the findings table and (e) completely first).
Boundaries (no sandbox, binding): write ONLY inside the scope named below; everything else is read-only; no Git state changes; no installs, config or environment edits, no sub-agents; Lean 4.35.0 through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe), caps 240 s / 8 GiB; no `sorry`/`admit`/new axioms; three strikes per module (three failed official builds or fifteen failed probes, then stop and record). The original theorem stays INCOMPLETE; these are statements and small conditional lemmas, not existence theorems.
Scope (prepared, restored environment, empty): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_triad_interface`.
Another session is revising the skeleton in `lead_section10_skeleton`: read-only for you.

Task: the review's design package 1, "One compact triad's actual relative-presentation interface", exactly as
specified there (statement to freeze, inputs that exist, bound 250–450 lines):
1. `SPEC.md`: resolve on paper the lead's open design question (`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/SKELETON_NOTES.md` §3 item 4:
   the Morse data use the proper exhaustion `g`; Freedman's handle structures from p. 443 are relative to compact
   triads). Say which compact triads of the actual `W` are meant, what their faces are, and what the existing
   `OriginalRealization U` does and does not give for one of them.
2. Frozen statement modules (officially compiled, sha256 in `TARGET_FREEZE.sha256`): the compact smooth 5-triad with
   collared lower/upper/side faces; a finite relative 2/3 attachment filtration and its realization in that carrier;
   marked attaching and belt spheres in the middle level; the incidence map and the handle-to-relative-homology map
   TIED to the filtration (the review's compiled "boundary erasure" must no longer be possible); an explicit
   comparison interface with a relative modification of one `R`. If the finite attaching API lacks intrinsic face
   maps, report that exact sub-interface instead of adding a success field.
3. The small conditional deliverable named in the review (the projection recovering the revised sphere record),
   proved, with an audit module that THROWS on unsafe constants or nonstandard axioms.
4. `HANDOFF.md`: status, hashes, and the three points an independent reviewer should check first.
STOP after item 4 (an independent review follows before anything is built on it). Final message: status, exit
codes, `HANDOFF.md` path.
