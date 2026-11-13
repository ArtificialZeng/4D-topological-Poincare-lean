# LEAD-CX-H1-I1 (lead: Claude, 2026-11-13): §10 H1 leaf I1 — `improveTarget R 0` (delete compact components) (M–L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead
  (unified environment revision 2 plus the H1 objects and the accepted neat-level proof): `dev/probe/Imp.lean` imports `H1Target`,
  `H1NeatPiece`, `H1NeatLevel`, `H1Band`, `H1Thinning` (run 001 exit 0); the review's module `RevH1Checks` (with `ofSandwich`,
  `improveTarget_of_stageFree`) is also importable (run 002 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB per module.
  Prefix modules with `H1I1`. Only official receipts in `build/` (other JSON goes to `dev/`).
- HARD OUTPUT CAP: no tool output above 8 KB. Never `cat` a whole Lean or Mathlib file; `grep -n` and `sed -n 'a,bp'` with at most 60
  lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module: three failed OFFICIAL builds or fifteen failed probes. An unresolved step is a reason to TRY the
  construction, not to end the run: stop a module only at its strike limit, then go on with what does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h1_improvement1`.

## The target (frozen, reviewed PASS_WITH_SCOPE)
`Poincare4D.H1.improveTarget R 0` in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_exchanges/source/H1Target.lean`
(lines ~120–145): for every `T : ProtectedTails R` with `T.Cumulative 0`, a `LocalImprovement T` (`sel` strict and parity-preserving,
new closed tails with `NeatFrontier`, agreeing with the old tails outside the band `band R (a n) (b n)`) whose tails satisfy
`InvUpTo 1` (invariant 1: no compact components). Read `ProtectedTails`, `Cumulative`, `InvUpTo`, `band`, `NeatFrontier` first.
The review (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h1/REVIEW.md` Q1, `source/RevH1Checks.lean`) proved the
input stage is bookkeeping only: `ofSandwich`, `improveTarget_of_stageFree` — a leaf can be met with any closed, neat, deep tails having the
required invariants, with `sel = id`. Use that reduction.

## Plan (PROOF_DAG I1 of the H1 scope)
I1a the compact components of a tail are finitely many and each is clopen in the tail (compact frontier, local connectedness);
I1b their union C is compact and `tail \ C` is closed; I1c a defining function for `tail \ C`: `ρ − M·χ`, χ a smooth cut-off equal to 1
near C and 0 near `tail \ C` (Mathlib `exists_contMDiff_zero_one_of_isClosed`), with `NeatFrontier` (regularity is unchanged near the
frontier because χ is locally constant there); I1d invariant 1 for `tail \ C`. Suppliers to reuse (grep the sources next to their objects):
`ActualClosedCompactComponentDeletion.original_closed_compact_component_deletion`, `retained_component_noncompact`
(scope `actual_closed_compact_component_deletion` in several worktrees; use the one on this environment's path),
`ActualClosedTailComponentBridge.*`.

## Items
1. `PLAN.md`: exact statements of I1a–I1d with the field names used.
2. `H1I1Components.lean` (I1a, I1b), `H1I1Defining.lean` (I1c), `H1I1Target.lean`: `improveTarget_zero_holds : ∀ R, improveTarget R 0`
   (exact frozen quantifier).
3. Throwing audit `H1I1Audit` (exact type; owned constants safe and std3; explicit constant-closure walk throwing on unknown constants),
   `REPORT.md`, `HANDOFF.md` after every module.
Final message: status per item, official exit codes, `HANDOFF.md` path.
