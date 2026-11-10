# LEAD-CX-TOPCHAIN (2026-11-10)

Dispatched by the lead (Claude) after the human's instruction of 2026-11-10 to use the Codex CLI
(model gpt-6.1-sol, reasoning ultra). You are Codex, working as a proof engineer under the lead. Authority is
recorded in `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json` and
`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md`. You do not dispatch,
re-plan or control other sessions. This is a non-interactive run: nobody can answer questions; when blocked, record
the obstruction and stop.

## Workspace and rules

- Work ONLY in this worktree: `/Users/zeng/Lean4D-worktrees/codex-4` (branch `agent/codex-4`). Create new scope
  directories under `research/git_codex/`. Do not edit existing files outside your new scopes. Every other
  worktree is read-only for you.
- Do NOT run `git commit`, `push`, `reset`, `clean`, `checkout`, `stash`, `rebase`, `merge` or any other command that
  changes Git state. The lead reviews and commits your files.
- Official Lean 4.35.0 only: the toolchain of `research/git_codex/compact_block_stage_gluing/environment`. No
  dependency rebuilds: reuse existing `.olean` objects of other scopes and worktrees through `LEAN_PATH` (read-only)
  and build only your own modules into your scope's `objects/`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted
  axioms: `propext`, `Classical.choice`, `Quot.sound`. A conditional reduction is never reported as the original
  theorem. The original theorem is INCOMPLETE and stays so after this task.
- Freeze each target BEFORE its proof: the statement file compiled by the official build, its sha256 recorded.
  Keep the log and receipt of every build attempt (follow the `build.py` pattern of `compact_block_stage_gluing`).
- Run Lean under a watchdog (time and memory caps) as the existing `build.py` does. Never rerun a killed job
  unchanged.

## Context: read first, in this order; do not read the whole repository

1. `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/SKELETON_DRAFT-20261110.md`: a
   read-only survey of what exists for Freedman 1982 §10 (nodes H0–H9). Treat it as leads to check, not as facts.
   The lead's checked notes are in `SKELETON_NOTES.md` next to it.
2. `research/git_codex/compact_block_stage_gluing/` in this worktree (`CompactBlockStageTarget`, `Core`,
   `Consumer`): the proved top of the chain, in the `∀ U` form.
3. `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean`:
   `OriginalRealization U` and `exists_original_countable_morse_decomposition` (existential `U`).
4. `research/git_codex/proper_hcob_blueprint_plan/PLAN.md` in this worktree: your plan of 2026-10-22 for
   pp. 442–451.

## Tasks, in order. Finish and record each one before starting the next. Stop after C, or when blocked.

### A. H9: a terminal theorem that consumes a product for the realization's own `U`

Problem. The frozen endpoints `poincare_of_actual_bare_proper_product` and
`poincare_of_actual_compact_block_charts_core` have the binder `∀ U c, … → product`. Every producer on the actual
`W` gives an existential `U` (`∃ c hc U, Nonempty (OriginalRealization U)`). So a product proved from the Morse
realization cannot be fed to the frozen endpoint.

Deliver a theorem of the shape

    (solve : for the punctured space and every `U` that carries an `OriginalRealization`,
             Nonempty (CappedCylinder U ≃ₜ P × unitInterval))
      → (h : M ≃ₕ Sphere4) → Nonempty (M ≃ₜ Sphere4)

at the universe generality of the existing terminal (use the existing universe lift if the realization exists in
`Type 0` only). You design the exact binders from the actual definitions. `solve` must be as weak as the existing
producers allow: it may assume everything that `OriginalRealization U` and the producer's other outputs provide, and
nothing else. The report names every existing theorem that the proof consumes (candidates from the draft:
`poincare4d_of_type0`, `endRespectingProduct_of_unmarked`, `capToBaseOfProduct`, `R.cap_euclidean`,
`nonempty_homeomorph_sphere_of_euclidean_puncture`).

### B. One consolidated conditional endpoint

Compose A with the proved block-chart step. Deliver a theorem of the shape

    (charts : for every `U` that carries an `OriginalRealization`,
              Nonempty (CompactBlockCharts (CappedCylinder U) (P × unitInterval)))
      → (h : M ≃ₕ Sphere4) → Nonempty (M ≃ₜ Sphere4)

so that the single residual hypothesis of the whole project reads: compact block charts for the Morse realization's
`W`. Gate: the proof consumes `compactBlockStageTarget_holds` (or the exhaustion product theorem) and your theorem
A; check it with a consumption gate that follows generated auxiliary declarations.

### C. H7: from chunk products to compact block charts (Freedman 1982, p. 451, last paragraph)

Pure point-set topology; no handles. Design a statement of this kind: a locally finite countable family of compact
pieces `Z i` covering a space `W`, each with a homeomorphism `Z i ≃ₜ L i × unitInterval` in a normal form on its
lower face, with the incidence Freedman uses (a product line passes through at most two consecutive `Z i`;
Diagram 10.6; rows Q1–Q3 of your plan), gives `Nonempty (CompactBlockCharts W (P × unitInterval))`. If that
conclusion needs data that p. 451 does not justify, state and prove the strongest correct intermediate statement
instead. Freeze the statement, then prove it. The report says exactly which hypotheses you added beyond Freedman's
text and why. If you find no correct statement, write the obstruction instead of a proof. Do not weaken silently.

## Report

For each task write `REPORT.md` in its scope: the frozen statement (in words, and the Lean name), the files, the
receipts with exit codes, the `#print axioms` output, what is NOT claimed, and anything in the draft that you found
to be wrong. End your final message with a summary of at most ten lines: for each task DONE, PARTIAL or BLOCKED,
the Lean theorem names and the paths.
