# Top of the chain: a terminal for the Morse realization's own `U` (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. Takeover of tasks A and B of `LEAD-CX-TOPCHAIN`
(`integration coord/lead/tasks/LEAD-CX-TOPCHAIN-20261110/TASK.md`).

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound` for the whole upstream
closure): `originalRealizationTerminal_holds : originalRealizationTerminalTarget`, and the composite
`terminal_of_ownBlockCharts`. Target frozen in `21d923087` before the proof.

## Statement

- `OwnRealizationProduct`: for every Type-0 homotopy 4-sphere `N`, puncture `p`, smooth structure `c`, `hc` and
  every open `U` carrying an `OriginalRealization`, a homeomorphism
  `CappedCylinder U ≃ₜ ({p}ᶜ : Set N) × unitInterval`.
- `OwnRealizationBlockCharts`: the same with `ActualCompactBlockCharts p U`.

A. `OwnRealizationProduct` implies `Nonempty (M ≃ₜ Sphere4)` for every `M : Type u` homotopy equivalent to the
   4-sphere. B. `OwnRealizationBlockCharts` implies `OwnRealizationProduct`.

Why it was needed: the frozen endpoints ask for a product for EVERY open `U` with the listed properties, while
`exists_original_countable_morse_decomposition` produces ONE `U`. With A and B the single residual hypothesis of
the project reads: compact block charts for the capped cylinder of the Morse realization. Both statements are
conditional; nothing about a product is proved.

Proof of A: `poincare4d_of_type0`; a point of `N`; `exists_original_countable_morse_decomposition`; the solver;
then the end of the existing consumer (`endRespectingProduct_of_unmarked`, `capToBaseOfProduct`, the cap chart
`R.cap_euclidean`, `nonempty_homeomorph_sphere_of_euclidean_puncture`). Proof of B: `actualBlockProductCore`.

## The environment finding

The Codex CLI session (`gpt-6.1-sol`, reasoning ultra, worktree `codex-4`, 23 minutes) stopped before a freeze:
six failed compiles of its target, all at import time. Cause, checked by the lead:

- The search path of `actual_original_countable_morse_decomposition/environment.json` (and of
  `compact_block_stage_gluing`) still lists `/tmp/ds27` and `/tmp/ds26fix`. Both directories are gone. They held
  the compiled DeepSeek modules of DS-026 and DS-027 (`Relative2`, `RelativeAgree`, `OpenRegion`, `TopCellIsotopy`,
  `Contract`, …), which the smoothing lane imports through `FinalAssembly`. With those environments the Morse
  realization and the terminal endpoint can no longer be imported.
- Codex had restored these objects from the committed DeepSeek sources earlier, in
  `codex-desk/research/git_codex/actual_original_immersion_cap_pair/environment/` (`legacy-ds26`, `legacy-ds27`,
  `overlay`, `restored-source-provenance.json`). With that environment the whole closure loads.
- This scope uses that restored environment plus three appended object directories
  (`universe_topological_reduction`, `compact_block_stage_gluing`, `proper_exhaustion_product`).

Follow-up for the delivery row (row 14): every environment that still lists `/tmp/ds27` or `/tmp/ds26fix` must be
moved to the restored objects; a clean-checkout build must rebuild DS-026 and DS-027 from their committed sources.

## Record

| module | receipt | exit | log |
|---|---|---|---|
| OriginalRealizationTerminalTarget (frozen) | `-001` | 0 | empty |
| OriginalRealizationTerminal | `-001` | 0 | empty |
| AuditOriginalRealizationTerminal | `-001` | 0 | gate, module list and axioms output only |

Audit: 8 owned declarations std3 and safe; exact frozen type (with its universe parameter); four consumed names
pinned, five more printed with their modules; ten consumption checks. Probes 001–009 archived: 001–005 are the
environment diagnosis; 007 failed on a missing `CompactSpace N` instance (added in 008).

Not done: task C of the dispatch (chunk products ⟹ compact block charts, Freedman p. 451) was not started by the
worker and stays in the lead's queue. The original theorem is INCOMPLETE.
