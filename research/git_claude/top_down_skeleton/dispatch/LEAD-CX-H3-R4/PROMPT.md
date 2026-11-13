# LEAD-CX-H3-R4 (lead: Claude, 2026-11-14): §10 H3 revision 4 — the round-3 review's RR3-1…RR3-5 with the lead's decisions

You are Codex, a design author and proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture (Freedman 1982, §10, F:3740–3900). Authority:
`/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding. Nobody answers questions;
when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design` (the H3 design scope; revisions 1–3 were written by
  Claude Fable 5.2). Do NOT edit `H3Target.lean`, `H3TargetR2.lean`, `H3TargetR3.lean` or any file with an exit-0 receipt: write `H3TargetR4.lean`,
  `H3AssemblyR4.lean`, `H3SanityR4.lean`, `H3AuditR4.lean`, `SPEC_R4.md`, `OWNER_EDITS_R4.md` (keep every older file). Everything outside the
  scope is read-only. No Git commands that change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean`; caps 240 s / 8 GiB; prefix `H3`.
  PROBE before every official build; strikes count official builds only (three per module). HARD OUTPUT CAP 8 KB per tool output
  (`grep -n`/`sed -n` ≤ 60 lines; never `cat` whole Lean files). `HANDOFF.md` FIRST and after every deliverable.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. Throwing audit (constant-closure walk; unknown constants throw).
- Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (`grep -n`).
- The original theorem is INCOMPLETE. DESIGN task: frozen statements, compiled reductions and sanity checks, a proof DAG.

## Read (only what you need)
- The review: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_h3_r3/REVIEW.md` (verdicts, Q2 support law, Q3–Q5, RR3-1…5) and
  its compiled checks `source/RevH3R3Model.lean` (the singular-block counter-model), `RevH3R3Edge.lean` (B₀), `RevH3R3Consumers.lean` (H6).
- This scope: `SPEC_R3.md`, `OWNER_EDITS_R3.md`, `PROOF_DAG.md`, `source/H3TargetR3.lean` (l. 182–202 K⁺ transport, 239–296 cellular/excision,
  255–271 initial region), `H3AssemblyR3.lean`.
- Consumers: the H4/H5 design (accepted, built on R3) `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h45_design`
  (`source/H45Target.lean`, `OWNER_EDITS_H45.md`); H6 `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk`
  (`OneChunkTarget`) and the H2 port `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h2_export_r5/source/H2R5PortOneChunk.lean`,
  `H2R5PortAction.lean`.

## Lead decisions (binding unless you prove one wrong with F: lines and a COMPILED check; then freeze the alternative and say so in §0)
- **RR3-1.** Strengthen the cellular interface by the Diagram 10.6 incidence/relative-pair compatibility (the support law of REVIEW Q2 is one
  sufficient form) and DERIVE `Excision` from the strengthened inputs, compiled. COMPILED: the review's reduced model violates the new hypothesis.
- **RR3-4.** One JOINT export owned by H2: `JointExportR4` = the gradient-like flow AND the cellular complex of the SAME handle decomposition,
  with oriented cross-chunk incidences and a chain-level comparison to `(W, V)`; it replaces the separate `FlowExportR3`/`CellularExportR3`
  (give the forgetful maps to the R3 interfaces). The even-direction sign convention used by `Identified` is either proved from the joint export
  or a field of it with a COMPILED consistency check; say which.
- **RR3-2.** Drop the K⁺ flow-transport field. Instead: the retained B two-handle's final belt sphere is the honest push of `a_j` — a field of the
  H5 Whitney action (owner obligation for H5, written into `OWNER_EDITS_R4.md` against `H45Target.lean`), together with its relation to the
  complex-based pairing (prove it from the field if bounded, else freeze it as a named obligation). Account for the post-Casson input phase
  (`Bmove` = Casson on `[0,1/2]`, Whitney on `[1/2,1]`) and the full-motion endpoint.
- **RR3-3.** First decide from the text (cite F: lines) whether the selected blueprint has NO three-handles in `B₀` (e.g. by H2's
  `selectedIndex` convention at the improved end). If yes: an explicit H2 export field `initialEmpty` (owner obligation) and its consequences in
  H3 (no `B₀` towers, `formula0` trivial, H6's `removed 0` consistent). If no: refreeze the initial exchange to include `B₀`'s boundary
  contribution. Never leave it as a silent restriction of the export.
- **RR3-5.** `OWNER_EDITS_R4.md`: the H5/H6 edits consuming the final belt-sphere data (both H6 versions), the initial condition, the joint
  export. Then COMPILE the action-to-H6 interface against `H45Target.lean` (its `H5Output.portH5` and `toPort_*` lemmas) — import it if the
  environment allows (probe first); otherwise state the exact compile check for the owner.
- Keep the H3→H4 outputs (request family, `MinusReturned`, `OneMoveActionR3` shape) unchanged where possible; list every change H4/H5 must absorb.

## Deliverables (in order; `HANDOFF.md` after each)
1. `SPEC_R4.md` (§0: decisions applied or overridden with evidence; then one section per RR3 item with F: lines).
2. `H3TargetR4.lean` (official compile; `STATEMENT_FREEZE_R4.sha256`), `H3AssemblyR4.lean` (re-prove the assembly and `Excision`),
   `H3SanityR4.lean` (the review's counter-model rejected; the zero-flow and two-returns tricks still rejected; trivial instance), COMPILED.
3. `OWNER_EDITS_R4.md`, `PROOF_DAG.md` (revision-4 section: leaves, sizes, weaker-prover suitability), `H3AuditR4`, `REPORT.md`, `HANDOFF.md`.
Final message (≤ 30 lines): status per deliverable, official exit codes, any overridden decision, `HANDOFF.md` path.
