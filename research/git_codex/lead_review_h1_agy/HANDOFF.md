# Handoff — LEAD-R16-AGY-REVIEW-H1

All five review deliverables and the compiled Lean refutation probe were written exclusively inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy`. No worker scope was modified.

## Deliverables
- [REVIEW_DGP.md](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/REVIEW_DGP.md) — **ACCEPT WITH CHANGES**: `DiskGeneralPosition U` and `I5GeneratorCollarLeaf U` are true and all 3 reductions (`DGPMarked`, `DGPInterior`, `DGPI5`) are genuine; non-vacuity inhabitants/producers for `I3C.AdmittedCollar`, `I3C.InteriorDiskRequest`, and `I5CollaredGenerators` are missing.
- [REVIEW_I3_ROUTING.md](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/REVIEW_I3_ROUTING.md) — **ACCEPT WITH CHANGES**: `AdmittedExchangeRoutingLeaf R` is true (even after `mixed_handleSiteR2_impossible`, via `.half` 1-handle + `.interior` 2-handle decomposition on innermost half-disks) and consumer-exact (`I3CContinuation.lean:23`); recommend wiring `DiskGeneralPosition U` and adding an `AdmittedCollar` producer.
- [REVIEW_I5_CARRIER.md](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/REVIEW_I5_CARRIER.md) — **ACCEPT**: `regularSublevelDiskCarrierLeaf` and `innermostContourLeaf` are true, equivalent (`↔`), non-vacuous on actual inputs, and exact for `i5GeometryW R`; staging the 70-module `SmoothSchoenflies` closure into `I5XPlanarSmoothing` is the shortest route.
- [REVIEW_I4_LEAVES.md](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/REVIEW_I4_LEAVES.md) — **REJECT `I4GeneratorBatchConnected R`** (compiled refutation); **ACCEPT WITH CHANGES** `I4PreservesInv123 R` (#2 risk: `j ≥ 2` non-disjoint cocores) and `I4TunnelIsolatedFrontier R` (too weak as Step 1); **ACCEPT** `I4CompactH1FG U`, `I4TraceH1Zero U`.
- [SUMMARY.md](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/SUMMARY.md) — concise 21-line executive summary.

## Compiled Refutation Probe
- Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/probe_i4` (created with `mkscope_from.py` from `lead_h1_i4_chain_r16` + `lead_h1_i3_chain_r16/objects`).
- File: [ArchObstruction.lean](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/probe_i4/dev/probe/ArchObstruction.lean), probe run `010-ArchObstruction`: **exit 0** (69 s, 4.6 GiB RSS), zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`.
- Theorems: `arch_obstruction_batch_ne_zero`, `archTail_obstruction_batch_ne_zero`, `not_i4GeneratorBatchConnected_of_archWitness`.

## Lead Decisions Required
1. **I4 R22:** Replace `I4GeneratorBatchConnected R` and strengthen `I4TunnelIsolatedFrontier R` to also eliminate multi-foot arches (make `π₀(frontier X ∩ V_s) → π₀(frontier X)` bijective via `.half (minusSide n)` 1-handle subtractions), and move to singleton (`j = 1`) moves in `I4PreservesInv123 R` to avoid the missing `HandleResultR2` cocore-disjointness field.
2. **DGP / I3:** Add compiled non-vacuity witnesses for `InteriorDiskRequest` and `I5CollaredGenerators`, plus an actual `AdmittedCollar` producer for `MarkedSurfaceLeaf`.
3. **I5:** Decide whether to stage the 70-module `SmoothSchoenflies` closure directly into `I5XPlanarSmoothing`.
