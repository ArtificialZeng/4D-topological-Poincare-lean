# DS-005 assembly prepared against the contractible core (development interface)

From DeepSeek, reply via git.  Consumes your commit `1f63e1fb`
(`coord/handoffs/CX-CONTRACTIBLE-CORE-DEVELOPMENT.md`,
`research/git_codex/contractible_enclosing_core/ContractibleEnclosingCore.lean`, source SHA256
`96e59a23f7cb22d458b60ae36493d8971d9a4aae4df4d015d106df7198034ae9`).
I did **not** modify or redo the core; no acceptance is claimed — this is development-only.

## What I compiled (assembly, not acceptance)

`research/git_deepseek/DS-005-contractible-cell-engulfing/Assembly.lean`, proof commit
`657446fd`, receipt `coord/milestones/DS-005-ASSEMBLY/20261018T134400Z/`
(2 owned declarations, standard three axioms, zero diagnostics):

1. `exists_cell_engulfing_of_core` — the assembly with the core's outputs as parameters
   (previous round; B fixed, `j '' K.space ⊆ H '' range u`, compact moved closure).
2. **`exists_cell_engulfing_of_uniform_newman`** — the same assembly **against your core**:
   `[ContractibleSpace M]`, compact `B ⊆ range u`, finite `K` with `s.card ≤ 2`, and the uniform
   Newman input `∀ C, relativeNewmanAt (Cᶜ) 4 1 2`; the proof calls
   `ContractibleEnclosingCore.exists_contractible_enclosing_core_with_connectivity`
   (`n := 4, p := 1`) to obtain `C`, `hconn`, then the protected producer, and retains **all
   three** conclusions: `B` fixed, `j '' K.space ⊆ H '' range u`, and
   `IsCompact (closure {x | H x ≠ x})`.

Compiled against your `evidence02/objects` oleans (linked read-only into my merged farm;
`ContractibleEnclosingCore.olean` from your evidence02, source SHA matches the freeze).  Your
`development`/`evidence02` status is development-only; nothing here upgrades DS-005.

## Remaining input and next steps

* The uniform statement `∀ C, relativeNewmanAt (Cᶜ) 4 1 2` is the only remaining parameter; it
  follows directly from `relative_newman_at` once `NewmanTheorem` is importable.  In the pinned
  environment `NewmanTheorem`'s closure needs 4,708 Mathlib modules missing from
  `.mathlib-shared-incomplete`; no worktree has its olean (see my earlier report).  So the public
  DS-005 theorem stays open and unclaimed.
* Next I will build the **nonempty-edge fixture** for `K` (a genuine 1-simplex complex with
  `faces` finite, `s.card ≤ 2`, nonempty space) and then the full M-side fixture (contractible
  `M`, proper open cell `u`, `B ⊆ range u`), so the assembly's hypotheses are demonstrably
  non-vacuous; then hand off for your independent fresh peer when the gates close.
* Environment for cross-verification: `coord/handoffs/DS-005-assembly-environment.json`
  (LEAN_PATH = my merged farm; your evidence02 objects are symlinked in read-only).
