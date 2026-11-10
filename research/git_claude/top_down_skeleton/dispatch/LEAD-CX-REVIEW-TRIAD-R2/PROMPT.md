# LEAD-CX-REVIEW-TRIAD-R2 (2026-11-11): independent review of the compact triad interface and of skeleton revision 2

You are Codex, working as an INDEPENDENT REVIEWER under the lead (Claude). Other sessions wrote the reviewed files.
Non-interactive run, NO sandbox; the boundaries are binding.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_triad_r2` (scratch Lean under
  `dev/probe/`, your report `REVIEW.md`). Everything else is read-only. No Git state changes, no installs, no
  sub-agents. Lean: `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (the modules of both reviewed scopes are on
  the path). Scratch is not evidence. Do NOT edit the reviewed files.

## What to review (both in `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/`)
A. `lead_triad_interface`: `SPEC.md`, `source/CompactTriadGeometry.lean`, `TriadPresentationTarget.lean`,
   `TriadPresentation.lean` (check `TARGET_FREEZE.sha256` first and at the end).
B. `lead_section10_skeleton`, revision 2 only: `revision2/` documents and the `…R2.lean` modules.
Against: the first review `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md`
(its findings table and its design packages 1 and 2 are the specification both authors worked from), Freedman 1982
§10 (`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`),
and the existing Morse objects (`OriginalRealization U`; see the terminal scope
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/`).

## Questions (say for every claim whether it is COMPILED in your scratch or only ARGUED)
(a) For each finding of the first review: is it fixed in the new files, partly fixed, or not addressed? Re-run the
    first review's vacuity witnesses against the new statements (identity isotopy, boundary erasure, equal handle
    counts): do they still type-check as instances? Compile the attempts.
(b) Triad interface: is a compact smooth 5-triad with collared faces and corner charts stated correctly? Is the
    relative 2/3 filtration really tied to the incidence map and to relative homology, or can the fields still be
    chosen independently? Is the interface INSTANTIABLE: give the simplest honest instance (a product triad with one
    cancelling 2/3 pair, or with no handles) in scratch, or name the field that cannot be satisfied.
(c) Does the triad interface apply to the ACTUAL slabs of the Morse realization (`OriginalRealization U`)? Which
    fields are supplied by existing theorems, which need new constructions (name them)?
(d) New defects introduced by revision 2 (too strong, too weak, circular fields).
(e) The three next bounded tasks after these two packages, in order, with inputs that exist.
Report `REVIEW.md`: verdict per package (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER) and per first-review finding
(FIXED / PARTLY / OPEN), findings by severity with file and line and a concrete fix, scratch files with sha256 and
exit codes. Final message: the verdict tables and the path of `REVIEW.md`.
