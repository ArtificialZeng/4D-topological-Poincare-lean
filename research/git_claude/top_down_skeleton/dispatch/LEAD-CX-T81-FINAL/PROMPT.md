# LEAD-CX-T81-FINAL (follow-up from the lead, 2026-11-12): the unconditional Theorem 8.1 for the ideal design

Your reduction `idealTheorem81ReductionR2_holds` and the conditional theorem `idealTheorem81_of_annularMajorant` were
accepted by the lead's gate `AcceptTheorem81Assembly` (commit `89b78550d` on `agent/codex-2`). The other session
proved `Poincare4D.IdealHandleModel.annularMajorant_holds : annularMajorantTarget` (module `AnnularMajorant`, scope
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_annular_majorant_proof`, accepted by the gate
`AcceptAnnularMajorant`, commit `eb16ca51a` on `agent/codex`). The independent review passed both frozen statements.
What is left is one application. The lead does not write Lean proofs, so this step is yours.

## Boundaries (no sandbox; binding)
- Write ONLY inside the NEW scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_final`
  (prepared and tested by the lead). Everything else is read-only, including your earlier scope
  `lead_theorem81_assembly` and the annular proof scope. No Git state changes, no installs, no config or environment
  edits, no sub-agents.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official; receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe). The lead's import probe `dev/probe/Imp.lean` passes
  (run `001-Imp`): `IdealTheorem81Conditional` and `AnnularMajorant` import together, and both theorems are on the
  three standard axioms. Run it once yourself first. Caps 240 s / 8 GiB; never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. No frozen statement may change.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop and write the
  last error and your diagnosis in `HANDOFF.md`.
- The original theorem `poincare_4d_topological` stays INCOMPLETE. This is link 4 of the chain in
  `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_threading/REVIEW.md` section (d).

## Deliver, in this order
1. Module `IdealTheorem81` (file `source/IdealTheorem81.lean`), namespace `Poincare4D.IdealHandleModel`:
   `idealTheorem81_holds : idealTheorem81Target`, obtained by applying `idealTheorem81_of_annularMajorant` to
   `annularMajorant_holds`. Imports: `IdealTheorem81Conditional`, `AnnularMajorant`. Nothing else belongs in this
   module.
2. Module `AuditIdealTheorem81`: a gate that THROWS unless
   - `idealTheorem81_holds` has exactly the type `mkConst` of `Poincare4D.IdealHandleModel.idealTheorem81Target`, and
     that target constant comes from module `IdealHandleTargets`;
   - every constant of module `IdealTheorem81` (generated auxiliary constants included) is safe (not an axiom, not
     unsafe, not partial, no `implemented_by`) and depends only on the three standard axioms;
   - `idealTheorem81_holds` consumes `Poincare4D.IdealHandleModel.idealTheorem81_of_annularMajorant` (origin module
     `IdealTheorem81Conditional`) and `Poincare4D.IdealHandleModel.annularMajorant_holds` (origin module
     `AnnularMajorant`); follow generated auxiliary constants, as in your `AuditTheorem81Assembly`.
   On success it prints the line `IDEAL_THEOREM81_EXACT_TYPE_STD3_CONSUMES_PASS`.
3. `REPORT.md`:
   - receipts with exit codes, line counts, failures;
   - a section "What `idealTheorem81Target` says", in plain mathematical words and with the exact Lean text of the
     target copied from `IdealHandleTargets.lean` (file and line numbers): which space, which decomposition, which
     quotient, what the two conjuncts assert, relative to which collar;
   - a section "What it does not say": the actual Casson design, the 4D heightwise branch comparison (link 5), the
     common quotient, the β side, the collar normalization, §10. One line each, no claims beyond the sources.
4. `HANDOFF.md`: status DONE / PARTIAL / BLOCKED, sha256 of every file of the scope, failed-build counts.

Continue until the audit passes; stop early only on three strikes. If anything in this brief is false, say so in
`HANDOFF.md`, repair and continue; the frozen targets may not be weakened.
Final message: status, exit codes, the path of `HANDOFF.md`.
