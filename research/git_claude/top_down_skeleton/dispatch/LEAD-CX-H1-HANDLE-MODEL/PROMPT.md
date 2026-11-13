# LEAD-CX-H1-HANDLE-MODEL (lead: Claude, 2026-11-13): H1 handle leaves HA2a (model retractions), then HA1 (neat model tail) (M–L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe).
  Environment prepared and tested by the lead: `dev/probe/Imp.lean` imports `H1HandleTargetR2`, `H1HandleReduceR2` and resolves
  `Poincare4D.H1.Handle.modelRetractTarget`, `handleNeatModelTarget` (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB.
  Prefix modules with `HM`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module. An unresolved step is a reason to TRY, not to end the run; stop a module only at its strike limit.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

Scope: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_handle_model`.

## Inputs
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf` (revision 2, accepted by the lead's gate `AcceptH1HandleR2`;
its statements are being re-reviewed right now): `SPEC_R2.md`, `REPORT.md` (revision-2 sizes and order), frozen
`source/H1HandleTargetR2.lean`: `HandleModel` (model charts with normal form `chart w ∈ X ↔ |x|² − |z|² − 1 ≥ 0`; new tail the fixed set
`μ₁ ≥ 0` for a fixed cut-off), HA2a `modelRetractTarget` (retractions on Euclidean model sets), HA1 `handleNeatModelTarget` (the model tail
is closed and has a regular defining function).

## Items (in this order; one module each, officially compiled)
1. `HMRetract*.lean` — HA2a `modelRetractTarget` (exact frozen name and type): the strata-preserving deformation retractions on the
   Euclidean model sets (explicit straight-line or radial formulas; continuity; endpoint and fixed-set equations). Pure Euclidean
   point-set topology.
2. `HMSlope.lean` — FIRST check the analytic fact HA1 relies on: the bound on the slope of Mathlib's `smoothTransition` that makes `μ₁`
   regular (the author flags it unchecked). Prove it, or prove it FALSE (then stop item 3 and report the exact bound that fails).
3. `HMNeat*.lean` — HA1 `handleNeatModelTarget` (exact frozen name and type), if item 2 holds.
4. Throwing audit `HMAudit` (exact types; owned constants safe and std3; explicit constant-closure walk throwing on unknown constants),
   `REPORT.md`, `HANDOFF.md` after every module.
Final message: status per item, official exit codes, `HANDOFF.md` path.
