# LEAD-CX-PCOLL-A2, continuation (lead: Claude, 2026-11-13): new allocation for the ParentCollarR2 construction

Accepted by the lead's gate `AcceptPCollA2Support` (commit `bbdc1b594b`): `PCA2Profile`, `PCA2Formula`, `PCA2Width`, `PCA2Junction`
(`prepare_junctions`). `PCA2Candidate` is excluded (three failed builds; keep it as evidence, do not rebuild it).
New allocation: split the construction into NEW modules of ≤ 300 lines, one per obligation of your `HANDOFF.md` (items 1–6), each with its
own three-strike budget: `PCA2Coords` (fallback-free local/cone/outside coordinate membership; your last error was the name
`Metric.mem_closedBall_zero_iff` — use `mem_closedBall_zero_iff` / `Metric.mem_closedBall` + `dist_zero_right`), `PCA2Transition`
(the common-scale transition annulus: the junction hypothesis gives separate cutoff scales; choose ONE common `η₀` as the minimum and
re-apply the hypothesis at that scale — it is universally quantified over profiles with `L ≤ c`, `κ ≤ c·η₀` — instead of transporting a
map-dependent certificate), `PCA2Separation` (global/cross-piece separation, `boundary`, `off_tubes`, `off_outer`, periodic pinned formulas),
`PCA2Embedding` (phase-window open embeddings including the closed core), `PCA2Smooth` (negative-depth smooth compatibility from
`pcollCornerSmoothTarget_holds` and `pcollA3OutsideTarget_holds`), `PCA2Main` (`pcollA2TargetR2_of_junction`). Same boundaries (prefix
`PCA2`, output cap 8 KB; an unresolved step is a reason to TRY, not to end the run). Audit, `REPORT.md`, `HANDOFF.md` after every module.
Final message: status per module, the exact final theorem, official exit codes, `HANDOFF.md` path.
