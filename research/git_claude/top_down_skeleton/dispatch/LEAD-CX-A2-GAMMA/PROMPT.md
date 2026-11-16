# LEAD-CX-A2-GAMMA (lead: Claude, 2026-11-16): planar injectivity of the outside curve family on a strip

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.
Rules: Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe); caps 240 s /
8 GiB; PROBE every module until `exit=0` BEFORE its official build; strikes = official builds (three per module); HARD OUTPUT CAP 8 KB per tool
output (`grep -n`/`sed -n` ≤ 60 lines); no `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; no
Git commands that change state, no installs, no environment edits, no sub-agents, no network; `HANDOFF.md` first and after every module; an
unresolved step is a reason to TRY, split, and try again. The original theorem is INCOMPLETE.

Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_a2_outside_gamma` (prefix `OGI`). Everything else is read-only.
`dev/probe/Imp.lean` imports `PCA2OutsideCase9` (the import resolves; fix the `#check` name of `gamma` by its full namespace).

## Target
`theorem outsideGammaInjective_holds : Poincare4D.ParentCollarLead.PCA2.OutsideGammaInjective`, i.e. (definition in
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2/source/PCA2OutsideCase9.lean` l. 30)
`InjOn (fun p : ℝ × ℝ => BoundaryPeriodicOutside.gamma p.1 p.2) (Icc 0 1 ×ˢ Ioo (−1/16) (1/16))`, where (library
`/Users/zeng/Lean4D-worktrees/integration/stable435/formal/Poincare4D/BoundaryPeriodicOutside.lean` l. 24–30)
`gammaX t u = (1 − 2t)·(1 + 2·hump t − (portRadius + 5·portRadius·hump t)·sin(u/2))`,
`gammaY t u = (portRadius + 3·portRadius·hump t)·cos(u/2) − 4u·(hump t)²`.
It is the last input of the "outside diagonal" case of the parent-collar injectivity (`outsideDiagonal_of_gamma`).

## Items
1. `PLAN.md` + numerics in `dev/num/` (Python) BEFORE Lean: read `hump`, `portRadius` and every proved bound on `hump` and its derivative in
   that library file (`injective_core` at l. 323 is the case `u = 0`; `exists_uniform_strip*`); sample the Jacobian of `(t,u) ↦ gamma t u` on
   the rectangle; decide the route:
   (a) strong monotonicity on the CONVEX rectangle: a constant 2×2 matrix `P` with the symmetric part of `P·J(t,u)` uniformly positive
       definite; then `⟨P(γ a − γ b), a − b⟩ ≥ μ‖a − b‖²` by integrating along the segment, hence injectivity (the junction scope
       `codex-desk/research/git_codex/lead_parent_collar_junction` has this pattern: `pcj_strong_mono_interior`, `pcj_strong_mono_closed`,
       read-only); or (b) if no single `P` works, finitely many `t`-subintervals each with its own `P`, plus separation between subintervals by
       a monotone quantity (e.g. `gammaX` is strictly decreasing in `t` for fixed small `u`: check); or (c) recover `t` then `u` explicitly.
   If the numerics show a COLLISION on the `±1/16` strip, stop and report the two points; then prove injectivity on the largest strip that
   works and state which bound on `|u|` the consumer really has (`‖ζ‖ < radius + ε ≤ outsideWidth`, see `PieceParameters.outside_width`).
2. Proof modules ≤ 300 lines (`OGIBounds`, `OGIMonotone`, `OGIMain`); throwing audit `OGIAudit`; `REPORT.md` (40–70-line Mathlib-level
   sub-lemmas for a weaker prover: exact statements and hints), `HANDOFF.md`.
Final message (≤ 15 lines): status, the route used, official exit codes, `HANDOFF.md` path.
