# LEAD-R16-CX-H1-I5, continuation 4 (time box: 110 minutes) — stage the smooth planar provider and close the carrier leaf

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, prefix `I5X`. Run 3 is accepted (gate AcceptH1I5Planar).
LEAD DECISION on your question: take the SMALLER staging option — the smooth planar provider (`Topology/PlanarJordan/
SmoothSchoenflies.lean`, 70 absent modules, about 28,000 lines), not the 273-module sublevel recognition provider. The other I5
leaf, `I5C.TransverseDiskApproximationLeaf U`, is NOT yours: it is being proved as one common disk-embedding theorem in
`codex-2/research/git_codex/lead_h1_i3_chain_r16` (`DGPStatements`); do not touch that scope.
Targets, in this order; stop one only at its strike limit:
T1. Soundness of the provider BEFORE any build (15 minutes at most): list the 70 modules; grep their sources for `sorry`, `admit`,
    `axiom`, `unsafe`, `implemented_by`, `native_decide`; write the result to `STAGING.md`. If any is found, STOP staging, report
    the exact declarations, and go to T4.
T2. Stage: compile the 70 modules into an overlay INSIDE your scope (never write into the shared library or any environment
    outside the scope; never edit a library source — if a module fails for a version reason, fix a COPY in your scope and record
    the diff in `STAGING.md`). Same `lean` as the scope. The first `DifferentialGeometry` directory on LEAN_PATH wins, so build a
    UNION overlay (already built objects linked next to the staged ones). For staged LIBRARY modules only, the per-build limit is
    600 s and 8 GiB, at most two builds at a time; a killed build is not re-run unchanged. Record seconds and peak memory per
    module. Your own modules keep the 240 s limit.
T3. Close `regularSublevelDiskCarrierLeaf` from `smooth_schoenflies` (through your proved local smooth extension), then export
    `i5GeometryW_of_disk_approximation (R) (hDisks : I5C.TransverseDiskApproximationLeaf U) : i5GeometryW R`. Audit: a throwing
    audit whose constant-closure walk goes THROUGH the staged modules (only `propext`, `Classical.choice`, `Quot.sound`; no
    `sorryAx`; unknown constants are an error, not a skip). Non-vacuity: the carrier leaf exercised on `f x = ‖x‖² − 1`.
T4. Only if T1 or T2 fails: prove the carrier leaf directly as far as the box allows, by the route you judge shortest (for
    instance the Riemann map of the pinned Mathlib with boundary regularity replaced by a collar from your regular upper band),
    and say exactly which statement remains.
Final message ≤ 12 lines: modules staged (count, total seconds), what is PROVED non-vacuously, what is open, completion %.
