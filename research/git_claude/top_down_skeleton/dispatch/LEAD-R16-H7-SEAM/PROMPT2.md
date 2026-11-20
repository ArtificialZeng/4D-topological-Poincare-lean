# LEAD-R16-H7-SEAM, continuation 2 (time box: 15 minutes) — one fix so that the lead's gate can accept the packet

`COMMON_R16.md` stays binding; same scope. The lead's gate checked `Poincare4D.H7S.firstSeamAdapter_holds`: ROOT_OK, standard three
axioms, closure 19,675. It then REJECTED the packet because of an owned declaration of your audit module:
`_private.H7SAudit.0.resultHead._unsafe_rec` — the gate throws on every unsafe/partial/implemented_by constant among the owned
declarations, and a definition by well-founded recursion compiles to an `_unsafe_rec` auxiliary.
Fix: rewrite `resultHead` (and any similar helper) in `H7SAudit.lean` WITHOUT well-founded or `partial` recursion — structural
recursion on the `Expr`/`Name` by `match`, or a bounded `for`/`Nat.fold` loop — probe, then one official build of `H7SAudit`.
Check with `grep -n "_unsafe_rec\|partial \|unsafe " source/*.lean` and, in a probe, that no owned constant has an `_unsafe_rec`
companion (`#eval` over `env.constants` filtered by your module names). Change nothing else. Final message ≤ 6 lines.
