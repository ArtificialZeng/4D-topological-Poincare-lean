# H1 Statements Review Summary (LEAD-R16-AGY-REVIEW-H1)

## Verdicts
1. **DGP** (`DGPStatements.lean` + `DGPMarked`/`DGPInterior`/`DGPI5`): **ACCEPT WITH CHANGES** — `DiskGeneralPosition` & `I5GeneratorCollarLeaf` are TRUE; all 3 reductions are real (zero smuggled hypotheses); non-vacuity producers missing.
2. **I3 Routing** (`AdmittedExchangeRoutingLeaf R`): **ACCEPT WITH CHANGES** — TRUE (innermost half-disks decompose into valid `.half` 1-handle + `.interior` 2-handle; consumer-exact); supplier premises under-powered.
3. **I5 Carrier** (`regularSublevelDiskCarrierLeaf`, `innermostContourLeaf`, `PLANAR.md`): **ACCEPT** — both TRUE for all inputs (equivalent via compiled `↔`, implied by smooth Schoenflies), non-vacuous on actual inputs, exact for consumer.
4. **I4 R22 Leaves**: `I4CompactH1FG` **ACCEPT**; `I4TraceH1Zero` **ACCEPT**; `I4TunnelIsolatedFrontier` **ACCEPT WITH CHANGES**; `I4PreservesInv123` **ACCEPT WITH CHANGES**; **`I4GeneratorBatchConnected` REJECT (FALSE — compiled refutation)**.

## Two Statements Most Likely False
1. **`I4GeneratorBatchConnected R`** (`I4CRepairR22.lean:143-156`) — **PROVEN FALSE** ([ArchObstruction.lean](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/probe_i4/dev/probe/ArchObstruction.lean), run `010`, exit 0, 3 standard axioms): an arch frontier component meeting `V_s` in two 3-spheres satisfies `FrontierComponentsMeetSide`, yet no `HandleSiteR2` batch kills its mixed 2-disk class (`mixed_handleSiteR2_impossible`); also premature `∃ b` before `∀ X`.
2. **`I4PreservesInv123 R`** (`I4CStatements.lean:165-170`) — quantifies over arbitrary batch size `j : ℕ` and `∀ Res : HandleResultR2` without `Pairwise Disjoint (Res.cocore i).set`, risking overlapping cocores for `j ≥ 2`.

## Mandatory Edits
- **I4 (`I4CRepairR22.lean:128-156`):** Strengthen Step 1 (`I4TunnelIsolatedFrontier`) to also subtract `.half (minusSide n)` 1-handles so `π₀(frontier X ∩ V_s) → π₀(frontier X)` is injective (killing arches), add that hypothesis to Step 2, and avoid `∃ b` before `∀ X` (or use `seqProg` of `j = 1` moves so `b` is chosen per stage/uniformly on `X`).
- **I4 (`I4CStatements.lean:165-170`):** Restrict `I4PreservesInv123` to `j = 1` (or require pairwise disjoint cocores).
- **DGP (`DGPWitness.lean:104+`, `DGP_PLAN.md`):** Add compiled non-vacuity inhabitants for `I3C.InteriorDiskRequest`, `I5CollaredGenerators`, and an actual producer for `I3C.AdmittedCollar M` (`I3CStatements.lean:98-106`).
- **I3 (`I3CAdmitted.lean:57-58`):** Supply `DGP.DiskGeneralPosition U` (multi-disk disjointness) instead of single-disk `MarkedSurfaceLeaf`/`AdmittedInteriorSiteLeaf`, plus an `AdmittedCollar` producer.
- **I5 (route note, no edit required):** Stage the 70-module `SmoothSchoenflies` closure directly into `I5XPlanarSmoothing` rather than proving `regularSublevelDiskCarrierLeaf` from scratch.
