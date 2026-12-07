# CLI_F3_SUB3_2 Progress & Compiled Closures (`SwarmP1AF3_R2B_*`)

## Verified Compiled Theorems (`exit 0`, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`)

### 1. Pass 1 (`f₀ → f₁`, Stage-1 `b_B`-Free Clearing) — CLOSED (`P₂` eliminated, `Sub3.2` `k: 3 → 2`)

- **File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4B2_Pass1Stage1Clear4D.lean`
  - `Poincare4DModern.Core.r2b_stepC_pass1_clear_one_stage1_nobB`
  - `Poincare4DModern.Core.r2b_stepC_pass1_clear_stage1_nobB`
  - `#print axioms`:
    ```
    'Poincare4DModern.Core.r2b_stepC_pass1_clear_one_stage1_nobB' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_stepC_pass1_clear_stage1_nobB' depends on axioms: [propext, Classical.choice, Quot.sound]
    ```
- **File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_R2B_06A_Sub32Piece2Close4D.lean`
  - `Poincare4DModern.Core.r2b_sub32Piece2_pass1Stage1Clear_uncond : Sub32Piece2_Pass1Stage1Clear`
  - `Poincare4DModern.Core.r2b_sub32V3_of_P1_P3 : Sub32Piece1_OwnBaseProbeClear → Sub32Piece3_Pass2Stage2Clear → V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred`
  - `Poincare4DModern.Core.r2b_sub3V3_of_P1_P3 : Sub32Piece1_OwnBaseProbeClear → Sub32Piece3_Pass2Stage2Clear → V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`
  - `#print axioms`:
    ```
    'Poincare4DModern.Core.r2b_sub32Piece2_pass1Stage1Clear_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub32V3_of_P1_P3' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub3V3_of_P1_P3' depends on axioms: [propext, Classical.choice, Quot.sound]
    ```

### 2. Pass 2B (`GB` Simultaneous One-Pass Vertical-Corridor Clearing) & Full `ownProbe`-Explicit `Sub3.2` / `F3-Sub3` — **CLOSED UNCONDITIONALLY (`k_own = 0`, strict `k: 2 → 1`)**!

- **File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_R2B_06B3_MultiStageOnePassCorridor4D.lean`
  - `Poincare4DModern.Core.r2b_multi_stage_onePass_corridor_clear`
  - `#print axioms`:
    ```
    'Poincare4DModern.Core.r2b_multi_stage_onePass_corridor_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
    ```
- **File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_R2B_06C_Sub32Piece3Close4D.lean`
  - `Poincare4DModern.Core.r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond : Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear`
  - `Poincare4DModern.Core.r2b_sub32Piece3B_pass2BGBClear_uncond : Sub32Piece3B_Pass2BGBClear`
  - `Poincare4DModern.Core.r2b_sub32Piece3_pass2Stage2Clear_uncond : Sub32Piece3_Pass2Stage2Clear`
  - **`Poincare4DModern.Core.r2b_sub32V3_withOwnProbe_uncond : Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred`** (**`k = 0`!**)
  - **`Poincare4DModern.Core.r2b_sub3V3_withOwnProbe_uncond : Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`** (**`k = 0`!**)
  - `Poincare4DModern.Core.r2b_sub32V3_of_P1 : Sub32Piece1_OwnBaseProbeClear → V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred` (`k = 1`)
  - `Poincare4DModern.Core.r2b_sub3V3_of_P1 : Sub32Piece1_OwnBaseProbeClear → V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` (`k = 1`)
  - `#print axioms` (exact compiler output):
    ```
    'Poincare4DModern.Core.r2b_pass2B_MB_shell_and_collar_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_K_GB_far_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub32Piece3B_pass2BGBClear_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub32Piece3_pass2Stage2Clear_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub32V3_withOwnProbe_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub3V3_withOwnProbe_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub32V3_of_P1' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub3V3_of_P1' depends on axioms: [propext, Classical.choice, Quot.sound]
    ```

### 3. Auto-Chain to Frontier #3 `Sub2.4` Step C (`R2B_07A_Sub24KeptBaseProbe4D.lean`) — **COMPILED (`exit 0`, zero warnings, zero `sorry`)**

- **File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_R2B_07A_Sub24KeptBaseProbe4D.lean`
  - **Formal Obstruction 17A**: `Poincare4DModern.Core.r2b_sub24_hLocSub_not_implied_by_chartOK` — deleting `z₀ = euc2ProdToEuc4 ((S1.C l).u j, 0)` from `(S1.B.base l).UF (S1.ρ l)` preserves all 8 clauses of `P1ABaseChartOK_piece_v5` while violating `S24CRound1StepCOracle.hLoc_sub` (`closedBall (u j) (δ j) ×ˢ closedBall 0 1 ⊆ UF`). Thus `hLoc_sub` is not derivable from `chartOK` and Pass 1 should consume an explicit regular injective open domain `U_loc` (provided unconditionally by `R2BKeptBaseProbe.hLoc_chart` below!).
  - **Formal Obstruction 17B**: `Poincare4DModern.Core.r2b_sub24_hLoc_disj_parShell_obstructed_of_mem` — if a `.localFill` puncture center `(S1.C l).u j` maps into own `(Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelParTorusShell` (permitted by `P1APreparedStage3Output_v5` + `SwarmP1AStage3ExtraFull`, since `choosePunctures` always includes `0` without constraining `(whitney l).core 0 ∉ s24cModelParTorusShell`), then `s24cPunctureClosedBall S1 l j` meets `s24cBaseObs Qv (s24cParTorusShellUnion Qv)`, directly refuting `S24CRound1StepCOracle.hLoc_disj_baseObs` at `K_par = s24cParTorusShellUnion Qv`.
    - **Repository-wide audit note**: `V0ValidCapBV2.hCoreDisjPar` is never called by any downstream module in `Sub2.5`, `Sub3.1`, `Sub3.2`, `Sub3.3`, or `Sub3.4` (`Sub24_05B2` line 899 is the sole consumer of `s24cParTorusShellUnion` in `Extra05Round1SeparatedCapsV2`).
  - **Generic Normal-Thinning Probe**: `Poincare4DModern.Core.r2b_exists_thinning_probe` — 1-point-per-`l` closed Whitney/collar-clear probe forcing both `(S1.ρ l).1 < ρ_want l` and `∀ u, ‖u‖ ≤ r₁ l → thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖u‖) < ρ_want l` covering all `g` puncture balls.
  - **Unconditional Kept-Base Probe**: `Poincare4DModern.Core.R2BKeptBaseProbe` & `Poincare4DModern.Core.r2b_exists_keptBaseProbe` — unconditional closed Whitney/collar-clear probe `Z_kept` discharging BOTH:
    1. `hLoc_chart`: explicit smooth regular injective open domain `U_loc` containing `closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ closedBall 0 1` (completely eliminating obstructed `hLoc_sub` + `hLoc_inj`), AND
    2. `hLoc_pw`: unconditional pairwise disjointness of ALL distinct **closed** `.localFill` balls `s24cPunctureClosedBall S1 l₁ j₁` and `s24cPunctureClosedBall S1 l₂ j₂`!
  - `#print axioms` (exact compiler output):
    ```
    'Poincare4DModern.Core.r2b_sub24_hLocSub_not_implied_by_chartOK' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_sub24_hLoc_disj_parShell_obstructed_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_exists_thinning_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Poincare4DModern.Core.r2b_exists_keptBaseProbe' depends on axioms: [propext, Classical.choice, Quot.sound]
    ```

### 4. Active Next Step (Auto-Chain)
- Building `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_R2B_07B_Sub24ParTorusStepCEmpty4D.lean`:
  1. Exact `b_A` wall IFF + two-wall-preserving (`b_A` AND `b_B` free!) parallel-torus clearing (`hParTor_step` at `K_par = ∅`),
  2. Kept-probe Pass 1 (`R2BKeptBaseProbe.hLoc_chart` + `hLoc_pw`) + full `S24CStepCClearedFills ... ∅` assembly with `Sub24_05C1`!
  3. Advisory note for `V0_03C2` / `Sub2.4`: `Sub24_05C1` + `S24C_04B1` Pass 2 need closed-`.localFill` disjointness (`hLoc_disj_ret`, `hLoc_disj_own_parTor`, `hLoc_disj_foreign_stage1`) which `V0_03C2A.hKept` already proves on closed `‖v‖ ≤ 1` balls (currently erased to `OpenD2` in `SwarmTorusStage1NeckHandoff`).
