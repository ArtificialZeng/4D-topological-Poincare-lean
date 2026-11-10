# LEAD-CX-H7 (2026-11-10): from chunk products to compact block charts (Freedman 1982, p. 451)

You are Codex, a proof engineer under the lead (Claude). Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox: the boundaries below are binding. Nobody answers questions; when blocked, write
`HANDOFF.md` and stop.

## Boundaries

- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_chunk_block_charts` (this scope).
  Everything else on the machine is read-only (including the older scope `chunk_products_block_charts`). No Git
  state changes. No installs, no toolchain or config changes, no sub-agents.
- Lean 4.35.0 through `python3 environment/build.py <Module>` (official) and the probe
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (no receipt). The environment is prepared and tested: it is
  the RESTORED environment (the vanished `/tmp/ds27` objects are replaced); `dev/probe/Imp.lean` imports
  `CompactBlockStageTarget` and the lead's terminal `OriginalRealizationTerminal` (run 001, exit 0, 57 s import time).
  Do not edit `environment/`. Do not rebuild dependencies. Caps 240 s / 8 GiB per module.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. The original theorem stays INCOMPLETE; report exactly what is proved.
- Three strikes: at most three failed OFFICIAL builds per module and fifteen failed probe compiles per module; then
  stop and record the state in `HANDOFF.md`. Never rerun a killed job unchanged.

## Context (read only these)

- The consumer: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/source/OriginalRealizationTerminalTarget.lean`
  and `REPORT.md` there. The lead proved: if for every `U` carrying an `OriginalRealization` there are
  `CompactBlockCharts (CappedCylinder U) (P × unitInterval)`, then the Poincaré conclusion follows. So the single
  residual hypothesis of the top of the chain is: compact block charts for the Morse realization's `W`.
- `research/git_codex/compact_block_stage_gluing/source/CompactBlockStageTarget.lean` in this worktree
  (`CompactBlockCharts`, `Realizes`, the proved gluing).
- `research/git_codex/proper_hcob_blueprint_plan/PLAN.md` in this worktree: your plan of 2026-10-22 for pp. 442–451
  (rows Q1–Q3).
- Freedman 1982, pp. 449–451 and Diagram 10.6: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

## Task (pure point-set topology; no handles)

1. `STATEMENT.md`: say in words what p. 451 (last paragraph) gives: the pieces `Z i`, their product structures, the
   normal form on the faces, the incidence ("a product line passes through at most two consecutive `Z i`"), local
   finiteness; and which of these data the proof of the block charts really uses.
2. Freeze a Lean statement `chunkBlockChartsTarget` (module `ChunkBlockChartsTarget.lean`, compiled officially,
   sha256 recorded in `TARGET_FREEZE.sha256`) of this kind: for spaces `W`, `P` and a countable family of compact
   pieces of `W` with homeomorphisms onto products in the normal form and with the incidence of item 1, there is
   `Nonempty (CompactBlockCharts W (P × unitInterval))`. The hypotheses must be things the later producers can
   supply from Freedman's construction; the conclusion must be exactly the hypothesis of the consumer (for an
   abstract `W`, so that `W := CappedCylinder U` applies). If that conclusion needs data p. 451 does not justify,
   freeze the strongest correct statement instead and say precisely what is missing. Do not weaken silently, and do
   not assume the block charts in disguise: a hypothesis that already is a compatible family of charts onto
   compact pieces covering `P × unitInterval` makes the statement trivial and is NOT acceptable.
3. Prove it (`ChunkBlockCharts.lean`), with an audit module that THROWS unless the proof has exactly the frozen type
   and all your constants are safe and on the three standard axioms (template:
   `research/git_codex/compact_block_stage_gluing/source/GateCompactBlockStage.lean`).
4. A non-vacuity check: one explicit instance of the hypotheses (for example `W = P × unitInterval` cut into two or
   three slabs with non-trivial reparametrisations) compiled in a separate module.
5. `REPORT.md` (statement in words and Lean name, receipts with exit codes, `#print axioms`, what is NOT claimed,
   which hypotheses go beyond Freedman's text and why) and `HANDOFF.md` (status DONE/PARTIAL/BLOCKED, sha256 of every
   file, failed-build counts, open points for the lead's review).

Stop after item 5 or when a stop rule applies. Final message: status, `HANDOFF.md` path, official exit codes.
