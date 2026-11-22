# Handoff: LEAD-R16-AGY-ROW4-REFREEZE (Row 4 Revision R2, Decisions D1 & D2)

- **Scope:** `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_row4_refreeze_r16_agy`
- **Module prefix:** `R4A` · **Namespace:** `Poincare4D.Row4Design.R2`
- **Elapsed:** `19:41:19 UTC` – `20:30:26 UTC` (49 min; time box 90 min)
- **Original frozen files untouched:** `integration/research/git_claude/lead_row4_design/source/R4DStatements.lean` and `R4DAssembly.lean` were not edited.

## Target Completion Summary

| Target | Deliverable | Status | Key declarations / evidence |
|---|---|---|---|
| **T1** | `source/R4AStatements.lean`, `STATEMENT_FREEZE.sha256`, `CHANGES.md` | **DONE** | Official build `R4AStatements-001` (exit 0, 118 lines). Frozen SHA-256 `0f394c3ae37a6595055fc59dc2631b2b1d9a099f7318f12333bcfb0015e66f3d`. Imports only `R4DStatements` (0 theorems). All 22 unchanged Row 4 targets are `abbrev`s verified `rfl`-equal to `Poincare4D.Row4Design.*`. Only the 6 declarations touching `SubTower`/`Graft` change (`SubTower`, `subTowerTarget`, `Graft`, `graftTarget`, `graftPi1Target`, `addendumSevenTarget`). |
| **T2** | `source/R4AAssembly.lean` | **DONE** | Official build `R4AAssembly-001` (exit 0, 116 lines). Re-proves `theorem42Strong_of`, `theorem42Target_of`, `theorem44Strong_of`, `theorem44Target_of`, `row4_of_leaves` with the **exact same conclusions** (`Row4Design.theorem42Strong`, `Row4Design.theorem44Strong`, and the six `Thm51Rows34.R2` Row 4 targets), plus `Graft.compressed`, `Graft.compressed_embedding`, `Graft.upper_sub`. |
| **T3** | `source/R4AInhabit.lean` | **DONE** | Official build `R4AInhabit-001` (exit 0, 264 lines). Proves `subTowerTarget_holds : R2.subTowerTarget` unconditionally (0 hypotheses) from `B7A.topologicalSubTower`, retains block-interior smoothness (`actualSubTower_block_interior_smooth` via `B7A.into_block_interior_smooth`), discharges B7a in `row4_of_remaining_leaves` (leaving 13 open Row 4 leaves), resolves Refutation #1 on `B7A.unaryCanonicalTower` (`refutation1_resolved`), inhabits `R2.Graft` with `AgreesUpTo 2` via `B7Theorem42Actual.placementOfCollars`/`actualPlacement` (`actualGraftOfCollars`, `actualGraft`, `actualGraft_agrees`), and resolves Refutation #2 on concrete pinned stage-3 host `unaryTower3` with certified depth-0 seam collar `unaryRootCollar` (`refutation2_resolved`). |
| **T4** | `LEAVES_AFTER.md`, `REVIEW_NOTE.md` | **DONE** | `LEAVES_AFTER.md` (27 lines ≤ 40) and `REVIEW_NOTE.md` (28 lines ≤ 40). |
| **Audit** | `source/R4AAudit.lean` | **DONE** | Official build `R4AAudit-001` (exit 0, 175 lines). Verifies all 22 `rfl` equalities, assembly/inhabitation types, statements-only check, 157 owned declarations, 76 theorems, 26 `Prop` target defs, `ASSEMBLY_CLOSURE_PASS` (83,751 constants), `ALL_OWNED_SAFE_PASS` (88,617 constants), axioms strictly `[propext, Quot.sound, Classical.choice]`. |

## Official Build Receipts (all exit 0, Lean 4.35.0, watchdog 240 s / 8 GiB)

| Module | Receipt | Exit | Wall (s) | Peak RSS (KiB) | Lines | Source SHA-256 (prefix) | Olean SHA-256 (prefix) |
|---|---|---:|---:|---:|---:|---|---|
| `R4AStatements` | `build/R4AStatements-001.json` | 0 | 78.2 | 4,136,448 | 118 | `0f394c3ae37a6595` | `0d992484636a1846` |
| `R4AAssembly` | `build/R4AAssembly-001.json` | 0 | 112.9 | 4,113,568 | 116 | `8585e6ca4ba4ca07` | `3479a7afee5c9512` |
| `R4AInhabit` | `build/R4AInhabit-001.json` | 0 | 133.0 | 4,496,032 | 264 | `5c6a288a5361addd` | `0b3b5fa5b65c3866` |
| `R4AAudit` | `build/R4AAudit-001.json` | 0 | 214.6 | 4,963,536 | 175 | `c689ecf750ac8b07` | `3d9c566b81de53e1` |

(Note: `R4AAudit-001` has one harmless unused-variable linter warning on an `example` binder `hsmooth` at line 69; two cosmetic re-runs timed out under host load average ~175, so `source/R4AAudit.lean` was restored verbatim to `build/R4AAudit-001.source.lean.txt` to preserve exact source/receipt hash parity.)

## Named Remaining Open Hypotheses

1. **In `R4AInhabit.lean` (for `R2.Graft` inhabitation via `B7Theorem42Actual.actualPlacement`):**
   - `h41 : Poincare4D.Row4Design.theorem41Strong` (produces the child reembeddings `actualJ`);
   - `hsmooth : Poincare4D.Row4Design.R2.actualPlacementSmoothHypothesis h41 G pin K` (relative smooth rounding `(placementOfCollars h41 G pin K).I.IsSmooth G.smoothStage (theorem42Tower h41 G pin).smoothStage`, still open; see DEFECT #8b).
2. **In Row 4 overall (`row4_of_remaining_leaves`):** 13 of 14 leaves remain open (`a9Target`, `lemma31MovesTarget`, `geometricDualNegligibleTarget`, `towerNeighbourhoodTarget`, `graftTarget`, `graftPi1Target`, `restrictTowerTarget`, `embeddedShadowStrong`, `collarCorrectionTarget`, `collarChainStepTarget`, `triangularStageTarget`, `addendumFiveTarget`, `addendumSevenTarget`), plus `terminalRow4Reduction`. Only `R2.subTowerTarget` is unconditionally proved.

## Items for Lead Decision

1. **Ratification of R2 `Graft` interface:** We kept `R2.Graft` purely geometric (branch embedding `collar`, `collar_embedding`, `collar_range_sub`, `collar_spine`, `collar_avoids_boundary`, `upper_eq`) matching frozen `R4DStatements.Graft`. Before dispatching `graftPi1Target` universally (`∀ W : Graft G P J`), decide whether to add an exterior-`π₁` field (already proved for all `m` in `B7ExteriorVanKampen.imageExterior_pi1`) and/or root-thinning fields to `Graft`, or bundle B7b+B7c on the constructed graft.
2. **Smooth rounding route for `actualPlacementSmoothHypothesis`:** As flagged in DEFECT #8b, adopt a smooth ambient collar isotopy rather than piecewise rim-splicing.
