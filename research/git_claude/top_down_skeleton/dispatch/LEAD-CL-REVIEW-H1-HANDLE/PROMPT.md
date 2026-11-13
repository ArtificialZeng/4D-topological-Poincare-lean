# LEAD-CL-REVIEW-H1-HANDLE (lead: Claude Opus 5.5, 2026-11-13): independent review of the frozen H1 handle sub-leaf and improvement-geometry statements

You are Claude (Opus 5.5), an independent REVIEWER under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture (Freedman 1982, §10). Non-interactive run: nobody answers questions; when blocked, write
`HANDOFF.md` and stop. You did not write the reviewed package (another Opus session did); judge it, do not repair it.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h1_handle`. Everything else is read-only. No Git
  commands that change state, no installs, no network, no environment edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 dev/probe/run.py dev/probe/X.lean` (scratch; archived) and `python3 environment/build.py <Module>`
  (official check modules). Environment tested: `dev/probe/Imp.lean` imports `H1HandleTarget`, `H1HandleReduce`, `H1HandleSanity`
  (run 001 exit 0). Caps 240 s / 8 GiB. Prefix modules with `RevHH`. Small tool outputs (≤ 8 KB). No `sorry` in compiled checks.
- Label every claim **COMPILED** or **ARGUED**. Write `HANDOFF.md` early.
- Freedman's text IS available (the author could not find it): `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`
  (OCR text; the five improvements of ends are around F:3462–3536; search with `grep -n`).

## Reviewed package
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf` (committed `be2972f3d` on `agent/claude-q`; accepted by the
lead's gate `AcceptH1HandleDesign` for its reductions only): `SPEC.md`, `REPORT.md`, `HANDOFF.md`, frozen `source/H1HandleTarget.lean`
(`handleNeatTarget U mode`, `AfterBatch`, `improvementGeometry`, `i2Geometry`, `i3Geometry`, `i4Geometry` (candidate), `i5Geometry`),
`H1HandleReduce.lean` (subtraction from attachment; `improveTarget R 1..4` from `handleNeatTarget` plus geometry; `improveTargets_of_handle`),
`H1HandleSanity.lean`. Context: the H1 package `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_exchanges` and its
review `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h1/REVIEW.md`. Lead decision already taken: framing is NOT a
hypothesis of `handleNeatTarget` (none of the five invariants depends on it).

## Questions (verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER each)
1. Is `handleNeatTarget` TRUE as stated (both modes, batches, the three placements: interior, half-handle along `V`, along `V'`)? Are the
   cocores and strata-preserving retractions genuinely produced by handle attachment in this capped setting? A COMPILED counterexample for
   any false clause.
2. Is each `iNGeometry` faithful to Freedman's improvement (page/line), and together with `handleNeatTarget` really sufficient (the proved
   reductions say so in Lean; check the statements are not vacuous: a COMPILED inhabited-input check where possible)?
3. The open question SPEC §4.3: in improvement 4 can Freedman's subtracted 2-handles attach along `V'` rather than the tail's frontier?
   Decide it from the text (quote at most one short phrase; give line numbers) and say whether `i4Geometry` is too narrow.
4. The proposed split HA1 (smooth neat-frontier part) / HA2 (retractions and cocores): are both pieces precisely stated enough for a Codex
   worker? List what must be frozen first.
Deliverables: `REVIEW.md` (verdict table first; findings with file:line and labels; required changes), `HANDOFF.md`.
Final message: overall verdict, `HANDOFF.md` path.
