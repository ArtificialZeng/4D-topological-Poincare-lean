# LEAD-CX-REVIEW-THREADING (2026-11-11): independent review of the threading contract and of the consumer
# specification for rows 8 and 10

You are Codex, working as an INDEPENDENT REVIEWER under the lead (Claude). Another session wrote the reviewed files.
Non-interactive run, NO sandbox; the boundaries are binding.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_threading` (scratch Lean under
  `dev/probe/`, your report `REVIEW.md`). Everything else is read-only (another session works in `lead_ideal_hole_m`
  of this worktree: do not touch it). No Git state changes, no installs, no sub-agents. Lean:
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (the reviewed modules are on the path). Scratch is not
  evidence. Do NOT edit the reviewed files.

## What to review
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_threading_contract`: `SPEC.md`, `CONSUMER_OF_ROWS_8_10.md`,
`source/ThreadingChartTarget.lean`, `ThreadingReturnTarget.lean`, `ThreadingTransport.lean` (check
`TARGET_FREEZE.sha256` first and at the end). Against Freedman 1982 (Theorem 1.1 and Addendum A, p. 361–362;
Theorem 5.1, p. 393; the Whitney tower definition, p. 438; §10 pp. 442–451):
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`; the first
skeleton review `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md`; the existing
candidates `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean`.

## Questions (say for every claim whether it is COMPILED in your scratch or only ARGUED)
(a) `RelativeOpenStandard P` (a homeomorphism of the whole retained open Casson space onto the open handle with
    the collar equation): is it exactly what the handle threading of §10 consumes, no more, no less? Is it
    PROVABLE from Theorem 1.1 with Addendum A, or does the prescribed collar parametrization ask for more than
    Freedman proves (framing, extendability)? State precisely the normalization lemma that bridges them and
    whether it is true.
(b) `OpenCassonPlacement` and the named missing `ControlledSBPlacement`: do they match Theorem 5.1 (same attaching
    region, six stages, first four spines, frontier control)? Anything missing that the later transport uses?
(c) Vacuity and strength: can the records be instantiated trivially (wrong tower, empty collar, identity return)?
    Compile the attempts. Is the proved transport a correct use of its hypotheses?
(d) The α/β program of the project produces (when finished) "the quotient map of the standard handle by `D(α)` and
    the quotient map of the Casson handle by `D(β)` are both approximable by homeomorphisms onto a common quotient".
    Write the exact chain of statements from that to `RelativeOpenStandard P`, and mark which links exist in Lean,
    which are being designed (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model/SPEC.md`,
    `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/SPEC.md`), and which have no owner.
(e) The three most valuable bounded tasks after this package, in order, with inputs that exist.
Report `REVIEW.md`: verdict per target (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER), findings by severity with file and
line and a concrete fix, the chain of (d) as a table, scratch files with sha256 and exit codes. Final message: the
verdict table and the path of `REVIEW.md`.
