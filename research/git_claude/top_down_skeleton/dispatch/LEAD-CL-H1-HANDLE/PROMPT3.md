# LEAD-CL-H1-HANDLE, revision 2.1 (lead: Claude Opus 5.5, 2026-11-13): the re-review's C1 and C2

Your revision 2 passed re-review (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h1_handle/REVIEW_R2.md`,
PASS_WITH_SCOPE; compiled checks `source/RevHHR2Checks.lean`, including `RevHHSlope.mu1_partials` and `|deriv smoothTransition x| ≤ 45`).
Same scope and rules (prefix `H1H`; outputs ≤ 8 KB; `HANDOFF.md` first; do not edit frozen R2 files — write `H1HandleTargetR21.lean`).
Lead decisions:
- C1: ADD a smooth chart inverse to `HandleModel` (each model chart is a diffeomorphism onto its image, including at points on `V`/`V'`,
  with the inverse smooth in the corner model), so HA1 needs no inverse function theorem. HA0 must then supply it.
- C2: SPLIT HA0 into three named Props: `handleCollarTarget` (collars of `V`, `V'` and the frontier near the cores),
  `handleTubularTarget` (a tubular neighbourhood of each core disk, possibly not in one chart), `handleNormalFormTarget` (the normal form
  `|x|² − |z|² − 1 ≥ 0` in those charts), and record the condition the reviewer found for circles lying wholly in `V'_n` (every
  component of `X ∩ V_s` meets `Fr X`, e.g. `V'` connected) as an explicit hypothesis where it is used.
Then: re-export the reductions for R2.1 (`improveTargets_of_split` with the new HA0 parts), import the reviewer's slope lemma instead of
re-proving it (the reviewer's objects are on your path? probe first; if not, state it as a cited fact and keep HA1's statement unchanged),
audit, `REPORT.md` sizes, `HANDOFF.md`. Final message: status per item, official exit codes, `HANDOFF.md` path.
