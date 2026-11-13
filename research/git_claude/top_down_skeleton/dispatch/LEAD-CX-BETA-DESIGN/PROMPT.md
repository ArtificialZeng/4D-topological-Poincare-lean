# LEAD-CX-BETA-DESIGN, phase 1 (lead: Claude, 2026-11-13): the β side — the decomposition D(β) of the compactified
# Casson handle and its recognition

You wrote the threading review (the chain of 13 links to `RelativeOpenStandard P`, `lead_review_threading/REVIEW.md`
section (d)) and the placement contract. Link 7 of your chain, "whole actual β recognition", has no owner: you are
now its AUTHOR, phase 1 (statements and a plan; NO proofs of the frozen statements; sanity lemmas and non-vacuity
instances welcome).

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state (add, commit, push, reset, clean, checkout, switch, stash, rebase, merge, worktree). No installs, no
  toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe, no receipt; iterate there first). The environment of the
  scope is prepared and tested by the lead: `dev/probe/Imp.lean` passed (run 001 or later, exit 0). Do not edit
  `environment/`. Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module,
  write the last error and your diagnosis into `HANDOFF.md`, and finish whatever does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE and stays so. Report exactly what is proved; a
  conditional statement is never reported as unconditional.
- Keep `HANDOFF.md` current after every finished item (status DONE / PARTIAL / BLOCKED, sha256 of every file you
  created, official receipts with exit codes, failed-build counts), so an interrupted run is usable.
Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_design` (a scope in the worktree `claude-q`; the lead launched you
from `codex-3`, but write ONLY in this scope). Its environment is the actual-design/terminal side: `dev/probe/Imp.lean`
imports `CollarEndpoint`, `CommonQuotientTarget`, `ThreadingChartTarget` (run 001 exit 0). The ideal α side
(`IdealTheorem81`) is in a different Mathlib overlay and cannot be imported here: refer to it by name.

## Context
- The α side for ideal path designs is PROVED: `idealTheorem81_holds` (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_final`).
  Another session designs the α side for the actual tree in parallel (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_actual_alpha_design`,
  read-only for you; read its `SPEC.md` when it exists).
- Existing actual-side objects (find them; names from your own `ROW8_STATE.md` and the threading review):
  `CoreCassonTarget.CandidateCassonSpace`, `StandardOpenHandle`, `attachingMap` (`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean`),
  `ArbitraryTree.actualRegions`, `region_nested`, `rootOuter_not_mem_limit`, `ArbitraryTree.InfiniteCorrected`,
  `CassonDecompositionEnds` (`Regions.setoid`, `endHomeomorph`, `extensionHomeomorph`), `CassonGeometricControl`,
  the Theorem 9.1 shrinking tools of ledger row 9 (`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/`:
  `RelativeBing`, `NullStarLikeRel`, `StarLikeChart`, `FlatCellStar`, the countable null criteria), and the collar
  endpoint `CommonQuotientTarget` (what link 8 consumes from both sides).

## Deliverables (in order; stop after item 4)
1. `SPEC.md`: Freedman 1982 (source `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`;
   the β side is in the proof of Theorem 1.1 and §§7–9; quote page and line for every statement): the compactification
   of the Casson handle, the decomposition D(β) (the gaps, gaps⁺, the elements and their frontier behaviour), the
   theorem that its quotient map is approximable by homeomorphisms relative to the attaching collar, and which
   Theorem 9.1 tool proves it. Then, for each datum, the EXISTING Lean object that carries it or "missing".
   Finally the β-side description of the quotient in terms of the tree `T` alone, so that it can meet the α side
   (link 5), and what link 8 (`CommonQuotientTarget`) needs from the β side.
2. Frozen statement modules (officially compiled, sha256 in `TARGET_FREEZE.sha256`), at most three: the decomposition
   D(β) of the actual compactified Casson handle as an explicit relation on existing objects; `actualBetaRecognitionTarget`
   (its quotient map is proper and approximable by homeomorphisms relative to the collar, in the form link 8 consumes);
   if needed the β half of the design-quotient identification. No hypothesis may be a conclusion in disguise.
3. `PROOF_DAG.md` (lemmas, existing suppliers with names and modules, honest sizes) and `HANDOFF.md` (status, hashes, three
   points for an independent reviewer).
4. Stop. Final message: status, official exit codes, `HANDOFF.md` path.
