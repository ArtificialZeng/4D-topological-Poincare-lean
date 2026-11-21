# LEAD-R16-ROW34-R3, continuation 2 (time box: 100 minutes) — R3 leaves: the B4 block

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new modules with prefix `R3C`. The contract R3 is accepted
(gate AcceptRow34ContractR3); it will be reviewed by the other model, which may ask for changes — keep new proofs robust to a
change of the two A9 cap targets' chart-domain scope and of the root-thinning clause you flagged.
Another worker takes the A9 block (actual `Row3Geometry` inhabitant, cap smoothing, compatible geometry, Whitney pairing) in
`codex-4/research/git_codex/lead_row4_a9_r16_cx`. You take the B4 block of `theorem41Strong`:
T1. B4b support: `SimplePointChartsTarget`, `DualPointChartsTarget`, `DoublePointChartsTarget` (LOCAL size) — port and finish the
    drafts of `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_b4b_r16_agy` (`dev/drafts`, `B4AMeridian`,
    `B4AProof`); then `geometricDualNegligibleTarget` on R3 by `geometricDualNegligibleTarget_of_localCharts`. Say whether the
    result is VACUOUS (if `MovedCores` on R3 has no actual inhabitant yet, prove the leaf AND state in capitals that its input
    is still uninhabited; a model inhabitant is required so that the proof is exercised).
T2. B4a `lemma31MovesTarget`: `LANE_STATUS_B4A.md` with the exact chain from `r2_row3OutputTarget_holds` and the A9 dual
    conversion to moved cores on R3; freeze the missing statements; prove the compiled reduction and its riskiest step.
T3. B5 `towerNeighbourhoodTarget`: the same (status, reduction, riskiest step), reusing `smoothStageTarget_holds_nov18`.
Audit `R3CAudit2`. Final message ≤ 15 lines.
