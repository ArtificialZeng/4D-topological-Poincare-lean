# CHANGES_R23 — Revision of I4 Stage 1 & Stage 2 Statements (Continuation 4)

## Why R22 Stage 2 Leaves Were Replaced
Independent review (`lead_review_h1_agy/REVIEW_I4_LEAVES.md`) and our official continuation-4
refutations (`I4CArchObstruction.lean`) establish:
1. **`I4GeneratorBatchConnected R` is FALSE** (`not_i4GeneratorBatchConnected_of_archWitness`):
   an arch tail `archTail n Φ` satisfies `FrontierComponentsMeetSide`, yet its mixed 2-disk class
   cannot be killed by any `HandleSiteR2` batch (`I3C.mixed_handleSiteR2_impossible`). It also had
   a premature `∃ b` before `∀ X`.
2. **`I4RealizeRelDisk R` and `I4SingleKillConnected R` (Continuation 3) are ALSO FALSE as frozen**
   (`not_i4RealizeRelDisk_of_archWitness`, `not_i4SingleKillConnected_of_archWitness`): the exact
   same arch tail and mixed 2-disk defeat both single-handle leaves when `I4ArchFree` is omitted.
3. **`I4PreservesInv123 R` (`j ≥ 2` batches) is hazardous**: `HandleResultR2` does not require
   `Pairwise Disjoint (Res.cocore i).set`, so preservation must be stated for single moves (`j = 1`).
4. **Degree-2 relative Hurewicz (`I4RelHurewiczSurj U`) is unnecessary**: on arch-free tails,
   the commuting square `(Y, Y ∩ V_s) → (Y, ∂⁻ Y) ↪ (W U, K_Y ∪ V_s)` combined with
   `i4CollarExcisionTail_holds` and `sideSet_homotopyEquiv` yields an elementary isomorphism
   `H₂(Y, ∂⁻ Y) ≃ H₁(frontier Y, frontier Y ∩ V_s)` and surjection `H₁(frontier Y) ↠ H₂(Y, ∂⁻ Y)`
   using ONLY degree-1 Hurewicz (`hurewiczOne_surjective`, already proved) + `.half` 1-handles +
   `DGP.diskGeneralPosition_holds`.

## Exact Changes in `I4CStatementsR23.lean`
1. **Added `I4ArchFree s X`**: injectivity of `π₀(frontier X ∩ sideSet U s) → π₀(frontier X)`.
2. **Upgraded Stage 1 to `I4Stage1ArchFree R`**: extends `i4TunnelSeq_holds` with
   `.half (minusSide n)` 1-handle subtractions to establish both `FrontierComponentsMeetSide` and
   `I4ArchFree` in a band `band R m b₁` chosen AFTER `∀ X` (WIP draft in `dev/wip/`; open leaf).
3. **Restricted preservation to single moves (`I4SingleMovePreservesInv3 R`)**: `j = 1` only,
   covering `.interior` (`k ∈ {1, 2}`, proved in `I4CSingleInv3`) and `.half (minusSide n)` (`k = 1`,
   soup-can retract proved in `I4CSoupCan`; remaining path-lift draft in `dev/wip/I4CDiskLift.lean`).
4. **Replaced `I4GeneratorBatchConnected` / `I4RelHurewiczSurj` / `I4RealizeRelDisk` with
   `I4BandRelPi1Leaf R`, `I4Stage2ArchFreeR23 R`, and `I4NullLoopInteriorCollar U`**: explicit
   `I4ArchFree` hypothesis, NO `∃ b` before `∀ X`, single moves only, and zero degree-2 relative
   Hurewicz leaf (algebraic surjection `H₁(frontier Y) ↠ H₂(Y, ∂⁻_n Y)` + loop representation
   proved unconditionally in `I4CH0Injective` + `I4CH2ToFrontierH1`).
5. **Re-proved reduction `i4GeometryWR22_of_stage1_stage2_R23`** (`I4CReductionR23.lean`):
   assembles `i4GeometryWR22 R` from `I4Stage1ArchFree R`, `I4BandRelPi1Leaf R`, and
   `I4Stage2ArchFreeR23 R`, with compiled non-vacuity checks (`not_i4ArchFree_archTail`,
   `exists_anchored_r23_realization`).
