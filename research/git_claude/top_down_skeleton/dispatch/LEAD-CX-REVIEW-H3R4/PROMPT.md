# LEAD-CX-REVIEW-H3R4 (lead: Claude, 2026-11-14): independent review of §10 H3 revision 4, with the H5→H6 owner compile check

You are Codex, an independent REVIEWER under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture (Freedman 1982, §10, F:3740–3900). Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox; boundaries binding. You did not write the reviewed package: judge it, do not repair it.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_h3_r4`. Everything else is read-only. No Git commands that
  change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 dev/probe/run.py dev/probe/X.lean` and `python3 environment/build.py <Module>`. `dev/probe/Imp.lean` imports
  `H3TargetR4`, `H3AssemblyR4`, `H3SanityR4`, `H45Target`, `H45Assembly`, `OneChunkTarget` (run 001 exit 0). Caps 240 s / 8 GiB. Prefix
  `RevH3R4`. HARD OUTPUT CAP 8 KB per tool output. No `sorry` in compiled checks. Label every claim **COMPILED** (receipt) or **ARGUED**
  (F: lines or file:line). `HANDOFF.md` early and after each question.
- Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

## Reviewed package and history
- H3 revision 4: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design` (`SPEC_R4.md`, `OWNER_EDITS_R4.md`, `PROOF_DAG.md`
  revision-4 section, `REPORT.md`, `HANDOFF.md`, frozen `source/H3TargetR4.lean`, `H3AssemblyR4.lean`, `H3SanityR4.lean`; commit `dec1eb80d9`).
- The round-3 review and its compiled counter-models: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_h3_r3/REVIEW.md` (RR3-1…5),
  `source/RevH3R3*.lean`. The lead's decisions for R4: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/LEAD-CX-H3-R4/PROMPT.md`.
- Consumers: H4/H5 design `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h45_design` (built on R3), H6
  `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk`, H2 port `…/lead_h2_export_r5/source/H2R5PortOneChunk.lean`.

## Questions (verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER each)
1. RR3-1: is `Excision` really derived (`excisionR4`) from hypotheses that the round-3 counter-model VIOLATES (re-run the counter-model
   against `CellularExportR4`, COMPILED) and that honest Freedman data satisfies (ARGUED, F: lines)? Any new vacuity?
2. RR3-4: `JointExportR4` — flow and cellular complex of the SAME handle decomposition, oriented cross-incidence, chain comparison to `(W,V)`:
   adequate and non-vacuous? Is the even-direction sign convention proved or a field, and is that sound?
3. RR3-2: the final belt sphere as the honest push of `a_j` (H5 owner obligation): consistent with F:3878–3899 and with H6's consumption of every
   augmented column? Is the relation to the complex-based pairing proved or a named obligation?
4. RR3-3: `initialEmpty` — is "B₀ has no three-handles" true for Freedman's construction (cite F: lines, the improved end, `selectedIndex`), so
   that it is an honest H2 obligation rather than a vacuity? Consequences (no B₀ towers, `formula0` empty) compiled?
5. Owner compile check (the author could not import H4/H5): with `H45Target`/`H45Assembly` imported here, COMPILE the action-to-H6 interface the
   author states in `OWNER_EDITS_R4.md` (or state precisely why it fails), and list the H4/H5 edits needed to move from H3 R3 to R4.
Deliverables: `REVIEW.md` (verdict table first; findings with file:line; required changes RR4-1…), `HANDOFF.md`.
Final message (≤ 30 lines): overall verdict, required changes, `HANDOFF.md` path.
