# LEAD-R16-H1-FRONTIER-CLOSE (time box: 80 minutes) — H1: the frontier condition and the H1 assembly modulo I3, I4, I5

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_frontier_close_r16` (module prefix `H1FC`).

State: `i2GeometryW_holds` is unconditional (your previous run, lead gate AcceptH1I2Closed). `improveTargets_of_geometry`
(`lead_h1_i2_geometry`, namespace `Poincare4D.H1.Handle.H1I2`) needs `i2GeometryW R`, `i3GeometryW R`, `i4GeometryWR21 R`,
`i5GeometryW R` and `stagesMeetFrontier R`. On 2026-11-16 `stagesMeetFrontier` was reduced to `SideSublevelAnchors R`
(`lead_h1_stages_frontier`: `stagesMeetFrontier_of_sideSublevelAnchors`), which is NOT derivable from the fields of an arbitrary
`OriginalRealization` (`sideNonContainment_requires_topBelowFour`). On 2026-11-18 the integration tree gained
`H1F.exists_anchored_original_countable_morse_decomposition` and an H1 consumer (integration commit `2a2c0683ea`), which re-choose the
levels on the same capped cylinder so that the anchors hold.
Targets:
T1 (first 15 minutes). `LANE_STATUS.md`: the exact statement of the anchored-decomposition theorem and of its H1 consumer; whether
    `stagesMeetFrontier R` is now available with NO hypotheses for the realization that the downstream stages (H2, H6: `H1Output`,
    `H1Target`) actually use, or only for a re-chosen realization — and in the second case, the exact place where the downstream
    consumer fixes its realization (file, line), so that the lead can see whether "one chosen anchored realization throughout" is
    already enforced by the types.
T2. `h1Improve_of_i3_i4_i5`: for the anchored realization `R`, `i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
    ∀ k, k < 5 → improveTarget R k`, with the frontier condition and I2 discharged inside (no other hypotheses).
T3. The same one level up: the frozen `H1Target` (find it with `grep -rn "def H1Target"` in `integration/research`), as
    `h1Target_of_i3_i4_i5`, with every remaining hypothesis named. If `H1Target` quantifies over realizations in a way the anchored
    theorem does not serve, do not weaken it: prove the precise mismatch statement and report it as a decision for the lead.
Done = T1–T3 compiled officially plus the throwing audit module `H1FCAudit` (exact types, closure axioms).
