# LEAD-CX-REVIEW-H3R3 (lead: Claude, 2026-11-14): independent review of §10 H3 revision 3

You are Codex, an independent REVIEWER under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture (Freedman 1982, §10, F:3740–3900). Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox; boundaries binding. You did not write the reviewed package: judge it, do not repair it.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_h3_r3`. Everything else is read-only. No Git commands that
  change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 dev/probe/run.py dev/probe/X.lean` and `python3 environment/build.py <Module>`. `dev/probe/Imp.lean` imports
  `H3TargetR3`, `H3AssemblyR3`, `H3SanityR3`, `H3AuditR3`, `OneChunkTarget` (run 001 exit 0). Caps 240 s / 8 GiB. Prefix `RevH3R3`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines. No `sorry` in compiled checks. Label every claim
  **COMPILED** (with the receipt) or **ARGUED** (with F: lines or file:line). Write `HANDOFF.md` early and after each question.
- Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (`grep -n`).

## Reviewed package and history
- Package: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design` revision 3 (author Claude Fable 5.2; commit `f318f7a81b`;
  lead gate `AcceptH3DesignR3`): `SPEC_R3.md`, `OWNER_EDITS_R3.md`, `PROOF_DAG.md` (revision-3 section), `REPORT.md`, `HANDOFF.md`, frozen
  `source/H3TargetR3.lean` (`H3StatementR3`, `FlowExportR3`, `CellularExportR3`, `OneMoveActionR3`), `H3AssemblyR3.lean`, `H3SanityR3.lean`.
- Earlier reviews (by another reviewer): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h3/REVIEW.md` (round 1),
  `REVIEW_R2.md` (round 2: required changes RR1–RR5) and its compiled checks `source/RevH3Check*.lean` (reuse their ideas).
- The lead's decisions D-RR1…D-RR5: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/LEAD-CL-H3-DESIGN/PROMPT3.md`.

## Questions (verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER each)
1. RR1–RR5 applied faithfully? Retry the round-2 tricks against R3: zero flow, sign flips, tower on a sheet, two returns to one tower (COMPILED).
2. Excision: the author says `Excision` is NOT derived from acyclicity plus the tail-homology fields, and a triangularity field is probably missing.
   Give a paper proof from Freedman (F:3633–3640, 3760–3770, 3860–3872) that the frozen fields suffice, or show they are insufficient
   (COMPILED counter-model if possible) and state exactly the missing hypothesis.
3. K⁺ transport field: is it satisfiable for a genuine Whitney motion (F:3878–3899)? After the move, should the K⁺ column be the honest push of
   `a_j`? Does H6 consume the K⁺ columns at all (check `OneChunkTarget` and the H2 port `H2R5PortOneChunk`)?
4. Chunk 0: towers of `B_0` have no K⁻ copy, so the K⁺ handle performs the move (lead decision). Consistent with Freedman and H6? Are the
   three-handles of `B_0` correctly outside every exchanged block?
5. Even-`i` transposition sign; cellular incidence tied to geometry only on the diagonal blocks: harmless or MAJOR?
6. `OWNER_EDITS_R3.md` complete and consistent for H2, the request bridge, H4, H5, H6 (spot-check H6, COMPILED if feasible)?
Deliverables: `REVIEW.md` (verdict table first; findings with file:line; required changes numbered RR3-1…), `HANDOFF.md`.
Final message (≤ 30 lines): overall verdict, the required changes, `HANDOFF.md` path.
