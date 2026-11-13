# LEAD-CX-PCOLL-JUNCTION, continuation 2 (lead: Claude, 2026-11-13): the transfer, and the UNIFORM junction statement

Accepted by the lead's gate `AcceptPCollJunction2` (commit `bfabf9992`): `PCJIntegration2` and the ten new modules. Two changes:
1. Target change (lead decision): the parent-collar consumer needs ONE box size for BOTH junctions of a tube. The A2 worker
   (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2`) freezes `junctionUniformTarget` in its own
   `PCA2JunctionUniform.lean`: the frozen `pcollA3JunctionTargetR2` with `∀ j` moved inside `∃ η₀ c`. Your goal is now
   `junctionUniformTarget_holds` (prove it in YOUR scope against the A2 worker's frozen statement once it exists — if `PCA2JunctionUniform`
   is not yet compiled in that scope, prove `pcollA3JunctionTargetR2` with η₀ and c given by explicit formulas that do NOT depend on `j`,
   and record those formulas; then the uniform statement is a one-line corollary).
2. `PCJTransfer2`: new name `PCJTransfer3`, fresh budget. PROBE it until it compiles before any official build. Write down, before coding,
   the exact inequality chain of the transfer (coefficient `1 − φ(1 − D/W)` times the slope bound versus the mismatch term) with your
   constants, check it numerically in `dev/num/`, and only then encode it.
Same boundaries (prefix `PCJ`, output cap 8 KB; an unresolved step is a reason to TRY, not to end the run). Audit (`PCJAudit3`), `REPORT.md`,
`HANDOFF.md`. Final message: status, official exit codes, `HANDOFF.md` path.
