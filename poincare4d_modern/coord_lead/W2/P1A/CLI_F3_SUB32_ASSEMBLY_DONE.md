# CLI_F3_SUB32_ASSEMBLY — Frontier #3 `Sub3.2` & `F3-Sub3` (`V3`) UNCONDITIONAL CLOSURE LEDGER (`k = 0`)

**Status:** **ATOMIC #2 (`F3-Sub3`: `V0BdyV2Sub32FinWhitneyV3_Own` + `V0Sub3_Round2ExactCoreUpdateV3`) 100% CLOSED UNCONDITIONALLY (`k = 0`)!**
- Every module in the self-contained `Sub32Asm_01`–`Sub32Asm_05` stack built cleanly (`exit 0`, **0 `sorry`**, **0 banned tokens**, all `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
- Exclusive write domain strictly respected (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_*.lean` and `coord_lead/W2/P1A/CLI_F3_SUB32_ASSEMBLY_DONE.md` ONLY).
- **Auto-chain active** under `Sub32Asm_*` to help close the remaining 2 Frontier #3 leaves (`Sub2.4_V3` / `Sub2.5_V3`, plus Obstruction-16 thinned-`b_B` audit/bridge).

---

## 1. Compiled Self-Contained `Sub32Asm_*` Stack (`k: 4 → 3 → 2 → 1 → 0`)

| Module | Role | Status |
| :--- | :--- | :--- |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_01_Assembly4D.lean` | Top-down assembly theorem (`k_own = 3`, strict `k = 4`) plugging in `Sub32V2_01B2` + `S31C_02A` + `S32C_01` + `S31C_02D` + `V0_03B` + `V0_02B` + `BdyV2_02` + `V0_01B` | **CLOSED** (`exit 0`, 0 `sorry`, 3 axioms) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_02_Pass1Close4D.lean` | Eliminates `P₂` (`Sub32AsmP2_Pass1Stage1Clear`) via `R2B_05B4B2` (`k_own: 3 → 2`) | **CLOSED** (`exit 0`, 0 `sorry`, 3 axioms) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_03_Pass2AGAClose4D.lean` | Eliminates `P₃` (`Sub32AsmP3_Pass2AGAClear`) via `BdyV2_06B1` (`k_own: 2 → 1`) + shared Stage-2 avoidance/shell helpers | **CLOSED** (`exit 0`, 0 `sorry`, 3 axioms) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04A_GBOnePassPrimitives4D.lean` | One-pass `GB` primitives: collar isolation, finite interior `M_B` hits, 4D transverse local pullback, `foldr` pushout invariants | **CLOSED** (`exit 0`, 0 `sorry`, 3 axioms) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B1_GBResmoothAndShear4D.lean` | Pass-2B `03D1B` re-smoothing + `R2B_05A` `distinct_x` shear (`sub32Asm_gb_resmooth_and_shear`) | **CLOSED** (`exit 0`, 0 `sorry`, 3 axioms) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2A_GBPushoutHelpers4D.lean` | Base & torus radial collar pushout parameter builders (`sub32Asm_base_collar_params`, `sub32Asm_torus_collar_params`) | **CLOSED** (`exit 0`, 0 `sorry`, 3 axioms) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2B_GBOnePassEngine4D.lean` | Acyclic ONE-PASS simultaneous Stage-2 `GB` vertical-corridor engine (`sub32Asm_onePass_GB_family_engine`) | **CLOSED** (`exit 0`, 35s, 0 warnings, 0 `sorry`, 3 axioms) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D.lean` | Eliminates `P₄` (`Sub32AsmP4_Pass2BGBOnePassClear`) unconditionally (`k_own = 0`!) using ONLY our `Sub32Asm_04B2B` + `Sub32Asm_03` + `BdyV2_06A` | **CLOSED** (`exit 0`, 0 `sorry`, 3 axioms) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_05_V3MasterClose4D.lean` | Unconditional closure of `V0_03C.V0BdyV2Sub32FinWhitneyV3_Own`, **`V0_03C.V0Sub3_Round2ExactCoreUpdateV3`** (ALL of Atomic #2 `F3-Sub3`!), AND 2-leaf reduction to untouched frozen **`Poincare4DModern.Core.hP1A_v3`**! | **CLOSED** (`exit 0`, 0 warnings, 0 `sorry`, 3 axioms) |

---

## 2. Headline Unconditional Theorems & Verbatim `#print axioms`

### A. Master `Sub3.2_V3`, `F3-Sub3`, and 2-Leaf `hP1A_v3` Closures (`Sub32Asm_05_V3MasterClose4D.lean`)
- `Poincare4DModern.Core.Sub32Asm.sub32Asm_v0BdyV2Sub32FinWhitneyV3_Own_uncond : V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`
- `Poincare4DModern.Core.Sub32Asm.sub32Asm_v0Sub3_round2ExactCoreUpdateV3_uncond : V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`
- `Poincare4DModern.Core.Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3 : V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 → Poincare4DModern.Core.hP1A_v3`
- `Poincare4DModern.Core.Sub32Asm.sub32Asm_hP1A_v3_of_2_v3_leaves_extraFull : V0Sub2_4_Round1CapSeparation_V3 → V0Sub2_5_Stage2GropeResolution_V3 → Poincare4DModern.Core.hP1A_v3`

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_05_V3MasterClose4D.lean:60:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_v0BdyV2Sub32FinWhitneyV3_Own_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_05_V3MasterClose4D.lean:61:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_v0Sub3_round2ExactCoreUpdateV3_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_05_V3MasterClose4D.lean:62:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_05_V3MasterClose4D.lean:63:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_hP1A_v3_of_2_v3_leaves_extraFull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### B. `Sub32Asm_04C_Pass2BClose4D.lean` (`P₄` & `ownProbe`-Explicit `Sub3.2` / `F3-Sub3`)
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D.lean:486:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_nearGB_corridor_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D.lean:487:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_P4_pass2BGBOnePassClear_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D.lean:488:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_sub32V3_withOwnProbe_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D.lean:489:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_f3_sub3_v3_withOwnProbe_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D.lean:490:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_sub32V3_of_P1_only' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D.lean:491:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_f3_sub3_v3_of_P1_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### C. `Sub32Asm_04B2B_GBOnePassEngine4D.lean` (Acyclic One-Pass Engine)
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2B_GBOnePassEngine4D.lean:1494:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_base_hit_local_data' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2B_GBOnePassEngine4D.lean:1495:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_torus_hit_local_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2B_GBOnePassEngine4D.lean:1496:0: 'Poincare4DModern.Core.Sub32Asm.sub32Asm_onePass_GB_family_engine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 3. Auto-Chain Status (Active under `Sub32Asm_*`)
- `Sub1` (`V0_03C2`) + `Sub3` (`Sub32Asm_05`) are now BOTH **100% CLOSED UNCONDITIONALLY**.
- Only 2 leaves remain for untouched frozen `Poincare4DModern.Core.hP1A_v3`: `Sub2.4_V3` (`V0Sub2_4_Round1CapSeparation_V3`) and `Sub2.5_V3` (`V0Sub2_5_Stage2GropeResolution_V3` / Obstruction-16 thinned-`b_B` bridge).
- Immediately inspecting `Sub24_05C*` and `S2B_04B2*` to auto-chain and help close `Sub2.4_V3` and/or `Sub2.5_V3`!
