# LEAD-CX-PCOLL-JUNCTION, continuation 3 (lead: Claude, 2026-11-14): the arbitrarily small junction scale

Accepted by the lead's gate `AcceptPCollJunctionUniform` (commit `f3be5c5ee`): `junctionUniformTarget_holds`, `pcollA3JunctionTargetR2_holds`.
Same scope, boundaries and prefix (`PCJ`). HARD OUTPUT CAP 8 KB. Strikes count OFFICIAL builds only. An unresolved step is a reason to TRY.

## Why
The consumer (parent collar A2) needs `η₀ < 0.0092` for the NEGATIVE sign (review `REVIEW_R2.md` F2: `jBase_tau` needs `2R|X| < gap/2`), and an
existential `η₀ ≤ 1/32` cannot be forced small. The A2 worker therefore froze `junctionSmallTarget`
(`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2/source/PCA2JunctionSmall.lean`, hash in that scope's
`STATEMENT_FREEZE_A2S.sha256`): the same body as `junctionUniformTarget`, but `∀ η₁ > 0, ∃ η₀ c, … η₀ ≤ η₁ ∧ η₀ ≤ 1/32 …`.
The lead staged the byte-identical object `objects/PCA2JunctionSmall.olean` in your scope (provenance `imports/PCA2JunctionSmall/PROVENANCE.json`);
`dev/probe/ImpSmall.lean` imports `PCJJunctionUniform3` and `PCA2JunctionSmall` together (run 069 exit 0). Do not edit staged objects.

## Items
1. `PLAN4.md`: go through `pcj_actual_uniform_packet3` (`PCJTransfer3.lean` ~l. 24) and every lemma it calls, and list each place where the
   scale `η` enters: an UPPER bound (`η ≤ …`, fine: take `min … η₁`) or a LOWER bound / a ratio that degenerates as `η → 0` (report the line).
   The profile constraints are already scale-relative (`L ≤ c`, `κ ≤ c η`); the box is `|X| < η`, `|im| < η`, `‖w‖ < ρ`. Expected: upper bounds
   only. If you find a genuine lower bound, write it with the numbers into `HANDOFF.md` and stop (the statement would then be false).
2. `PCJSmall4`: `pcj_actual_uniform_packet4 (negative) (hρ) (η₁) (hη₁ : 0 < η₁)`: the packet with `η ≤ η₁` (re-prove by calling the old
   lemmas with the smaller `η` wherever they are stated for general `η`; copy only what fixes `η` internally).
3. `PCJJunctionSmall4`: `theorem junctionSmallTarget_holds : junctionSmallTarget` (exact frozen type), and the one-line corollary
   `junctionUniformTarget_holds'` via `junctionUniformTarget_of_junctionSmall` as a consistency check.
4. Throwing audit `PCJAudit4`, `REPORT.md`, `HANDOFF.md`. Final message (≤ 20 lines): status, official exit codes, `HANDOFF.md` path.
