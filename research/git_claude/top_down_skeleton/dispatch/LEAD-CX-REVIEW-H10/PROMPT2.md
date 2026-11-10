# LEAD-CX-H10-PROOFS (follow-up from the lead to the reviewer of the whole-model statements, 2026-11-11)

Your review is committed (`agent/codex-2 d8f60adf9`) and adopted without change requests: (a) PASS, (c1) and (c2)
PASS_WITH_SCOPE, the whole-handle statement stays DESIGN-OPEN (its author is working on the missing definitions in
another scope: not your task). The targets are reviewed, so they may now be proved, and you know them best: you are
now the PROVER. The lead accepts the result by an exact-type gate.

Boundaries (no sandbox, binding): write ONLY inside the NEW scope
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model_proofs` (prepared; `dev/probe/Imp.lean`
imports the three frozen targets, `IdealAssembly`, the proved (C′) `IdealHoleC` and `IdealStepThreeReduce`; run 001
exit 0); everything else read-only, in particular the frozen scope `lead_ideal_whole_model`, your review scope and
`lead_ideal_handle_model`; no Git state changes; no environment edits; no `sorry`/`admit`/new axioms; three strikes
per module (three failed official builds or fifteen failed probes). Official: `python3 environment/build.py <Module>`;
probe: `python3 dev/probe/run.py dev/probe/X.lean [X.olean]`. Caps 240 s / 8 GiB: split modules.

Deliver, in this order, each officially compiled before the next, `HANDOFF.md` updated after each:
1. `idealCompactAssembly_holds : idealCompactAssemblyTarget` from the proved `idealAssembly_holds` (a few lines).
2. `idealAmbientRelation_holds : idealAmbientRelationTarget` (c1).
3. `idealAmbientLocalization_holds : idealAmbientLocalizationTarget` (c2). It carries Step 3 as an explicit
   hypothesis; keep it explicit (Step 3 is NOT proved yet: (M) is open). Consume item 1 and item 2; the
   compact-core theorem plus the localization argument you checked in your review.
4. One audit module that THROWS unless each proof has exactly its frozen type, the three targets come from the
   frozen modules of `lead_ideal_whole_model`, every constant of your modules is safe and on the three standard
   axioms, and item 3 consumes items 1 and 2 (follow your own auxiliary declarations). Then `REPORT.md` (exact
   statements proved; what is NOT claimed: no Theorem 8.1, no standard handle, no comparison with the actual
   Casson handle) and `HANDOFF.md` (status, receipts with exit codes, failures, sha256 of every file).
Do not end the run before the audit passes, unless a three-strikes rule applies or you find a concrete mathematical
obstruction to a frozen statement (then record it precisely, with the smallest counterexample or the missing
lemma, and finish every item that does not depend on it). Final message: status, exit codes, `HANDOFF.md` path.
