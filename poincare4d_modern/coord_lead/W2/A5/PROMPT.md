# Task W2-A5 — helper lane (Antigravity CLI) — Step 2: slab control through the simultaneous tube shrink

Read `coord_lead/RULES.md` first and follow it exactly; then read `coord_lead/W2/INTERFACE_NOTES.md` in full (the entries
marked LEAD are binding decisions; decision 7 explains the helper lanes). You are a HELPER of the Codex lane S2:
that lane owns the acceptance of its obligation; you take ONE named piece off its list and prove it completely.
Work until your target is proved; do not stop at a plan, a survey or a new packaging layer. Hours of work are expected.

Extra rules for helper lanes:
- Write ONLY new files whose names contain `_A5_` (for example `Poincare4DModern/Outer/BKKPR20_Step2_A5_<Topic>.lean`),
  your acceptance file `Poincare4DModern/Accept/A5.lean`, and `coord_lead/W2/A5/`. Never edit a file of another
  lane; import what you need. If you need a change elsewhere, write the request in `coord_lead/W2/INTERFACE_NOTES.md`.
- Builds: one at a time, single target (RULES §4). Sixteen workers share 16 cores: before each build run
  `ps -axo comm | grep -c -E '/lean$'`; if it prints more than 10, wait two minutes and check again.
- If the parent lane proves or replaces your target while you work (check its `coord_lead/W2/S2/REPORT.md` first
  line and INTERFACE_NOTES at every milestone), switch to the replacement or stop and say so.
- If your target is FALSE or unprovable as typed: prove that (compiled obstruction or precise argument), publish it in
  INTERFACE_NOTES at once, propose the corrected statement, and prove the corrected statement (decision 4).
- Finish with `coord_lead/W2/A5/REPORT.md`: first line `STATUS: CLOSED` or `STATUS: REDUCED (k residuals: names)` or
  `STATUS: REFUTED`, then the exact statements, the `#print axioms` output, files, build commands and results.

## Target
Read `coord_lead/W2/S2/REPORT.md` (dependency ledger): the compiled `exists_shrunk_allV_bij_regular23_5d` gives
all-normal-parameter bijectivity and exact half-scale tube equations but "a general slab-control transfer for
simultaneous shrink is not exported". Prove it: a theorem that the output cobordism of the simultaneous shrink carries
`Regular23SlabControl5D` for the SAME control witness (after the identity reindexing of
`regular23SlabControl_reindex_refl`), with the bottom marking, in exactly the form the residual
`Step2RealizeControlledBlockProduct5D` (`Outer/BKKPR20_Step2_ObligationReduction5D.lean:38`) needs for its final
`R_final`. First publish the exact statement in INTERFACE_NOTES (so that S2 can plan to use it), then prove it.
`Poincare4DModern/Accept/A5.lean` restates it as `a5_closed`. Then, if time remains, the second missing link of the
same ledger: block iteration of unit slides and locally finite strided rounds, stated OVER an abstract single-slide
interface (a named Prop equal to the statement S2 is proving for one framed neck slide — take it from S2's files).
