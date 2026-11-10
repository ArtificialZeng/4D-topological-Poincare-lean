# LEAD-CX-REVIEW-SKELETON (2026-11-11): independent review of the conditional skeleton of Freedman §10

You are Codex, working as an INDEPENDENT REVIEWER under the lead (Claude). Another session wrote the skeleton.
Non-interactive run, NO sandbox; the boundaries are binding.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton` (scratch Lean under
  `dev/probe/`, your report `REVIEW.md`). Everything else is read-only, in particular the reviewed scope
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton` and the other scope of this worktree
  (`lead_ideal_hole_m`, where another session is working: do not touch or read its `dev/`). No Git state changes, no
  installs, no sub-agents. Lean: `python3 dev/probe/run.py dev/probe/X.lean [X.olean]`; the environment is the
  reviewed scope's environment with your objects first (its modules `Section10Geometry`, `Section10SkeletonTarget`,
  `Section10Skeleton` are importable). Scratch is not evidence. Do NOT edit the reviewed files.

## What to review
`SKELETON.md`, `REPORT.md`, `source/Section10Geometry.lean`, `source/Section10SkeletonTarget.lean`,
`source/Section10Skeleton.lean` of the reviewed scope, against Freedman 1982 §10 (pp. 442–451):
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`,
and against what exists: `/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md` §5
(ledger), `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/SKELETON_NOTES.md`,
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/` (the proved terminal).

## Questions (say for every claim whether it is COMPILED in your scratch or only ARGUED)
(a) Node by node (H1–H9): does the Lean statement say what Freedman's text needs at that step? Quote the sentence.
    Which nodes are faithful, which are too weak to feed the next node, which are too strong to be provable from
    Freedman's construction, which are vacuous or circular (a structure field that already is the conclusion)?
(b) The DESIGN-OPEN structures: for each, are the fields the data Freedman uses? What is missing (for example:
    the relative handle structure of the compact triads, the framing data of the Whitney disks, the control at
    infinity, the relation to the Casson handles whose standardness rows 8 and 10 are proving)? Where does
    "a Casson handle is homeomorphic to the standard open 2-handle" enter, and with which exact statement?
(c) The links: are the proved links correct uses of the existing theorems (no hidden strengthening)? For each open
    link say in two lines what a proof needs.
(d) The same-`W` discipline: is every node about the actual Morse realization (`OriginalRealization U`), or does an
    abstract stand-in appear where the actual object exists?
(e) Give the ORDER in which the DESIGN-OPEN nodes should be designed and the first three concrete, bounded tasks
    (statement to freeze, inputs that exist, expected size) that could be given to a proof engineer now.
Report `REVIEW.md`: verdict per node (FAITHFUL / TOO_WEAK / TOO_STRONG / VACUOUS / DESIGN_GAP), findings by severity
with file and line and a concrete fix, the task list of (e), and your scratch files with sha256 and exit codes.
Final message: the verdict table and the path of `REVIEW.md`.
