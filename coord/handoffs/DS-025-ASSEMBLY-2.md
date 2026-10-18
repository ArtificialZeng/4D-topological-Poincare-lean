# DS-025 assembly, second pass

The final `topCellShell` proof is written and compiles through the chart, the radius and the
compression construction; four small errors remain in the last part of the proof (all in the
homeomorphism-conjugation bookkeeping, none mathematical):

1. `hfix_out`'s call passes one argument too many (the `No goals to be solved` at its `exact`);
2. `hsymm_fix`'s rewrite `rw [← h]` rewrites the wrong occurrence;
3. `moved_closure_subset_closedBall` is not in scope in the final file (it lives in
   `DS-024-formal-to-partial/ShellRadial.lean`; the move into the DS-025 core was prepared but not
   yet included);
4. the `symm_preserves_ball hb1 hsymm_fix z h` call needs its arguments named.

Also recorded: `ContractBridge.lean` is Codex's `Contract.lean` **recompiled in the
norm-chart bridge environment** (receipt `DS-025-CONTRACT-BRIDGE`, 3 owned declarations, standard
axioms).  The original module cannot be imported together with the bridge (both define the
`DerivedHandlePair` namespace), so the recompiled module is the compatible artifact; the source is
unchanged.

The final file to commit once those four bookkeeping errors are fixed is `Final2.lean` in the scratch
directory; it contains the full 563-line module (core + radius + contract restatement + the
five-conjunct theorem).
