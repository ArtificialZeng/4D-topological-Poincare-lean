# LEAD-CX-H1-NEAT (lead: Claude, 2026-11-13): §10 H1 leaf `neatLevelTarget` (size S–M; no Freedman content)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead
  (unified environment revision 2 plus the H1 objects): `dev/probe/Imp.lean` imports `H1Target`, `H1NeatPiece`, `H1Assembly`, `H1Sanity`
  (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB per module. Prefix modules with `H1Neat`. Only receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB. Never `cat` a whole Lean or Mathlib file; `grep -n` and `sed -n 'a,bp'` with at most 60
  lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: three failed OFFICIAL builds or fifteen failed probes per module; then stop and record why.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h1_neat_level`.

## The target
`Poincare4D.H1.neatLevelTarget U : Prop := ∀ (A : Set (W U)) (N : NeatFrontier U A), frontier A = {x | N.ρ x = N.c}` in
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_exchanges/source/H1NeatPiece.lean` (frozen, `TARGET_FREEZE.sha256` of
that scope; its statement is under independent review right now). The easy inclusion `NeatFrontier.frontier_subset` is already proved there.
Read the structure `NeatFrontier` (grep `structure NeatFrontier`): `A = {y | c ≤ ρ y}`, `ρ` smooth on `W U`, regular at every point of the
level in the interior, `bottom_regular`, `top_regular` on the two boundary strata of the capped cylinder `W U`.

## Plan (the remaining inclusion `{ρ = c} ⊆ frontier A`)
Take `x` with `ρ x = c`. Show every neighbourhood of `x` contains a point with `ρ < c`: at an interior point use a chart and a nonzero
derivative (`mfderiv` ≠ 0 gives a direction `v` with `D ρ v < 0`; `ρ (x + t v) < c` for small `t > 0` by the first-order expansion,
`HasFDerivAt.lt_of...` / `hasDerivAt` of the composite along the line); at a bottom/top stratum point use the boundary regularity field in
its half-space chart, choosing the direction tangent to the stratum or pointing inward (state which the field gives). Then
`x ∈ closure Aᶜ` and `x ∈ closure A` (as `x ∈ A`), so `x ∈ frontier A`.

## Items
1. `PLAN.md` with the exact field names of `NeatFrontier` you use and the case split by stratum.
2. `H1NeatLevel.lean`: `neatLevelTarget_holds : ∀ U, neatLevelTarget U` (or for the exact quantifier of the frozen def).
3. Throwing audit `H1NeatAudit` (exact type; owned constants safe and std3; explicit constant-closure walk throwing on unknown
   constants), `REPORT.md`, `HANDOFF.md`.
Final message: status, official exit codes, `HANDOFF.md` path.
