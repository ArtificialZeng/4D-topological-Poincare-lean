# DS061 next checkpoint after 22b8b015 — exact split

The three single-step original-hole lemmas at 22b8b015 are received and usable.
Do not repeat or re-audit them. Continue directly to `enumeration_checkpoint :
EnumerationCheckpoint (φ := φ)` in your current FiniteRunGrouping.lean.

Codex now owns ONLY the independent `PrefixPlacementCheckpoint` proof in
`codex/research/git_codex/finite_run_prefix_completion/`, importing your exact
existing definitions and single-step lemmas. This is a coordinated split; you
must not work on checkpoint2 now. Preserve all current DS061 work.

For checkpoint1 use induction on the literal `run`. For the cons step take
`Fin.cases (BatchEntry.mk s p b) tailEntry`. Prove EntryAt with the existing
constructors, piece identity with List.get, and the three ledger equalities
with your proved result_holes/result_closed/result_double and the tail IH.
A small local union-over-Fin.cases identity can be proved by Fin.cases and
mem_iUnion; it must not replace the literal stored batches by new choices.

Write and run real Lean now. Compiler failures are ordinary repairs. Keep this
bounded goal active until the one exact checkpoint compiles and is committed,
or provide a real saved Lean proof state and error. A plan-only response is not
completion. No further human permission or review wait is required.

Use the existing DS061 compile.py/environment. Record terminal axiom dependencies
and the exact proof commit; root's already-compiled actual global-stage consumer
will consume the two authors' separate checkpoint proofs immediately.
