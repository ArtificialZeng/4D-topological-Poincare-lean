# LEAD-CL-REVIEW-H1 (lead: Claude Opus 5.5, 2026-11-13): independent review of the frozen §10 H1 targets

You are Claude (Opus 5.5), an independent REVIEWER under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture (Freedman 1982, §10). Non-interactive run: nobody answers questions; when blocked, write
`HANDOFF.md` and stop. You did not write the reviewed package; judge it, do not repair it.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h1`. Everything else is read-only. No Git
  commands that change state, no installs, no network, no environment edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 dev/probe/run.py dev/probe/X.lean` (scratch; archived) and `python3 environment/build.py <Module>`
  (official check modules). Environment tested: `dev/probe/Imp.lean` imports `H1Target`, `H1NeatPiece`, `H1Assembly`, `H1Sanity` (run 001
  exit 0; unified environment revision 2 underneath, so the §10 skeleton, H6 and the R4 export are importable too). Caps 240 s / 8 GiB.
  Prefix modules with `RevH1`. Small tool outputs (no output above 8 KB). No `sorry`/`admit`/new axioms in compiled checks.
- Label every claim **COMPILED** or **ARGUED**. Write `HANDOFF.md` early.

## Reviewed package
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_exchanges` (author Claude Fable 5.2; committed `143a28da6` on
`agent/claude-q`; accepted by the lead's gate `AcceptH1Design` only for `h1Target_of_leaves` and `h1TargetR3_of_h1Target`): `SPEC.md`,
`PROOF_DAG.md`, `REPORT.md`, frozen `source/H1Target.lean` (`H1Output`, `H1Target`, `improveTarget R k`), `H1NeatPiece.lean`
(`NeatFrontier`, `neatLevelTarget`), `H1Band.lean`, `H1Thinning.lean` (`thin`), `H1Sanity.lean`. Context: §10 skeleton
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton` (`Section10ControlR2.ImprovedEndsR2`, `H1TargetR3`,
`RemainingGeometryR3.protected_exchanges`). Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

## Questions (verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER each)
1. Are the five `improveTarget R k` faithful to Freedman's five improvements of ends (page/line), including the author's two corrections
   (improvements allowed on a subsequence; parity preserved under every reindexing)? Too strong, too weak, trivially true/false?
2. Is `neatLevelTarget` true as stated (a smooth function regular on each stratum of the capped cylinder `W U`)? Check the bottom/top
   strata carefully: does the boundary regularity field give a descending direction inside `W U`? (A compiled counterexample if false.)
3. Is `H1Output R` what H2 (`BlueprintR4`/`ChunkProvenanceR4`, being revised to a triad with sides) and H6 T2 consume, and does the band
   provenance genuinely tie the tails to the SAME `R` (no conclusion in disguise)?
4. The author did NOT formalize the handle-level exchange; protection is through disjoint bands and cumulative invariants. Is that a
   legitimate interface for H1, or does it hide the content Freedman needs (the "one handle keeps a neat frontier" sub-leaf)?
Deliverables: `REVIEW.md` (verdict table first; findings with file:line and labels; required changes), `HANDOFF.md`.
Final message: overall verdict, `HANDOFF.md` path.
