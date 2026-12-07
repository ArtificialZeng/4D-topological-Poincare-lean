# AGY_F3_CLOSE — Frontier #3 (`3 → 2`): Direct `Sub2 + Sub3` Joint Witness Closer Report

**Target**: Untouched frozen `Poincare4DModern.Core.hP1A_v3` via `SwarmP1AExtra_03_Stage4Reduction4D` / `SwarmP1AExtra_04_Stage4FullWire4D`.
**Write Domain**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_*.lean` and `coord_lead/W2/P1A/SWARM_P1AF3_CLOSE_REPORT.md` only.
**Toolchain**: Lean 4.35.0 (`toolchains/lean-4.35.0-darwin_aarch64/bin`).

---

## 1. Current Verified Status (Modules `01`–`03`)

Three modules are compiled (`0` warnings, `0` forbidden code tokens) and **7/7 rooted `gate_file.sh` kernel gates PASSED** (`sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, axioms strictly `[propext, Quot.sound, Classical.choice]`):

| Module | Lines | Post-Build SHA-256 | Key Gated Declarations |
| :--- | ---: | :--- | :--- |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_01_Sub23Skeleton4D.lean` | 597 | `d39a0f82be281d960defe439aaff7f985843c1000c3aafc5fcf31a86ed809636` | `swarmP1AF3Close_sub3_round2ExactCore_uncond` (`visited=53781`), `swarmP1AF3Close_hP1A_v3_of_sublemmas` (`visited=67074`) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D.lean` | 530 | `a5d61c4b15962185077ca72c1cb929d3e4103814888f257176de5a7ef5dc8984` | `swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond` (`visited=52715`), `swarmP1AF3Close_sub2B_nativeScaleFill_uncond` (`visited=50285`), `swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D` (`visited=67529`) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_03_Sub2CSlabClearUncond4D.lean` | 324 | `0e9b08e45664454d782f734715c0d644aaef9219892ce4cb33c9370b7873026e` | `swarmP1AF3Close_sub2C_slabCupRetraction_uncond` (`visited=49939`), `swarmP1AF3Close_hP1A_v3_of_sub2D` (`visited=67600`) |

### Unconditional Discharges Completed in Modules `01`–`03`
- **`Sub3` (`P1AStage4Sub3_Round2ExactCoreUpdate Extra SwarmP1AF3CloseRound1Inv`)**: Unconditionally closed (`swarmP1AF3Close_sub3_round2ExactCore_uncond`, `visited=53781`) via `SwarmRound2ExactCoreUpdateData.ofExistingTopCaps`, keeping `M_B k` clean and avoiding Obstruction 9D.
- **`Sub2A` (`P1AF3CloseSub2A_CleanOutwardCaps`)**: Unconditionally closed (`visited=52715`).
- **`Sub2B` (`P1AF3CloseSub2B_NativeScaleFill`)**: Unconditionally closed (`visited=50285`) directly at native `stage4TwoRoundEta_v4 η_fill` (zero 54× `stage4LoopFillRadius_A3` weakening).
- **`Sub2C` (`P1AF3CloseSub2C_SlabCupRetraction`)**: Unconditionally closed (`visited=49939`) via continuous 5-face cup retraction `v6attack_disc_clear_all_slabs_bodyObs` (zero smooth/Lipschitz regularity assumed on raw `Z_fill` discs).

### Adversarial Seam Audit & Upgrade Plan for Module `04+`
Auditing `Close_01`'s `SwarmP1AF3CloseOutwardCaps` / `P1AF3CloseSub2D_WideShellPushedBranches` revealed an over-quantification seam:
1. `SwarmP1AF3CloseOutwardCaps` does not export inner-core agreement (`capA/B_inner_core_eq`), foreign-body clearance, or control-diameter bounds on `outCaps`, and was formulated before `SwarmP1AExtra_02_FullCleanExtra4D` (`SwarmP1AStage3ExtraFull`, exporting `cap_inner_disj_own_body`) and `SwarmP1AF3_S1_02_OutwardSpliceV54D` (`swarmP1AF3_S1_rebend_capA_outward_v5`, fixing `{‖u‖ ≤ 25/32}` pointwise with thin-collar injectivity) compiled on disk.
2. Universally quantifying `∀ outCaps : SwarmP1AF3CloseOutwardCaps` in `P1AF3CloseSub2D_WideShellPushedBranches` therefore over-quantifies over arbitrary cap families disconnected from `Qv.capSmooth`.
3. **Resolution (Module `04+`)**: Keep `Close_01`–`03` frozen as gated artifacts, and route directly through `SwarmP1AExtra_04_Stage4FullWire4D.swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull` (`SwarmP1AStage3ExtraFull`):
   - **Module `04`**: Unconditionally build full clean outward caps (`capB k := Qv.capSmooth k jB` unmodified via `hFull.cap_inner_disj_own_body`, `capA k := C_out k` via `swarmP1AF3_S1_rebend_capA_outward_v5`), wrap `swarmV5Close_assemble_wideShell_general` over closed `Z_ext k := v5cStage1ExtObstacle S1 k ∪ ⋃ m, swarmRound2ExactDualCore Qv m (M_B m)` (Obstruction-9D-free, zero radial stretch `Ψ`), and establish the clean non-over-quantified **Two-Engine Reduction** (`Engine I`: Simultaneous Zero-Cascade Cap Separation before `S1`; `Engine II`: Post-Separation Wide-Shell Punctured Routing after `S1`) → untouched frozen `Poincare4DModern.Core.hP1A_v3`.
   - **Modules `05+`**: Discharge Engine II and Engine I unconditionally toward `swarmP1AF3_close_hP1A_v3 : Poincare4DModern.Core.hP1A_v3`.

---

## 2. Forbidden-Token Scan (Modules `01`–`03`)

```text
$ grep -nE '\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b|^\s*(local |scoped )?instance\b' Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_0*.lean || echo "CLEAN_0_HITS"
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_01_Sub23Skeleton4D.lean:32:All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D.lean:23:All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_03_Sub2CSlabClearUncond4D.lean:24:All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
```
(`0` hits in Lean code; all 3 matches are module-header documentation prose.)

---

## 3. Verbatim `gate_file.sh` Logs (Modules `01`–`03`, 7/7 PASS)

### [01] `Close_01` — `swarmP1AF3Close_sub3_round2ExactCore_uncond`
```text
$ GATE_SCRATCH=/tmp/gate_f3_close coord_lead/tools/gate_file.sh Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_01_Sub23Skeleton4D.lean Poincare4DModern.Core.swarmP1AF3Close_sub3_round2ExactCore_uncond .lake/build/lib/lean
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_01_Sub23Skeleton4D.lean 04:43:24Z sha256=d39a0f82be281d960defe439aaff7f985843c1000c3aafc5fcf31a86ed809636
'Poincare4DModern.Core.swarmP1AF3Close_f2_extra_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_outwardCapA_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_inv_implies_cleanInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_sub3_round2ExactCore_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.SwarmP1AF3CloseOutwardCaps.stage1_torus_and_localFill_clear_exactDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_sub2_of_sublemmas' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_torus_of_sublemmas' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sublemmas' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmP1AF3Close_sub3_round2ExactCore_uncond visited=53781
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmP1AF3Close_sub3_round2ExactCore_uncond : ∀
  (Extra : Poincare4DModern.Core.P1AStage3ExtraPred),
  Poincare4DModern.Core.P1AStage4Sub3_Round2ExactCoreUpdate Extra Poincare4DModern.Core.SwarmP1AF3CloseRound1Inv
exit=0 04:43:35Z
```

### [02] `Close_01` — `swarmP1AF3Close_hP1A_v3_of_sublemmas`
```text
$ GATE_SCRATCH=/tmp/gate_f3_close coord_lead/tools/gate_file.sh Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_01_Sub23Skeleton4D.lean Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sublemmas .lake/build/lib/lean
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_01_Sub23Skeleton4D.lean 04:32:13Z sha256=d39a0f82be281d960defe439aaff7f985843c1000c3aafc5fcf31a86ed809636
'Poincare4DModern.Core.swarmP1AF3Close_f2_extra_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_outwardCapA_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_inv_implies_cleanInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_sub3_round2ExactCore_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.SwarmP1AF3CloseOutwardCaps.stage1_torus_and_localFill_clear_exactDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_sub2_of_sublemmas' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_torus_of_sublemmas' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sublemmas' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sublemmas visited=67074
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sublemmas : Poincare4DModern.Core.P1AF3CloseSub2A_CleanOutwardCaps →
  Poincare4DModern.Core.P1AF3CloseSub2B_NativeScaleFill →
    Poincare4DModern.Core.P1AF3CloseSub2C_SlabCupRetraction →
      Poincare4DModern.Core.P1AF3CloseSub2D_WideShellPushedBranches → Poincare4DModern.Core.hP1A_v3
exit=0 04:32:31Z
```

### [03] `Close_02` — `swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond`
```text
$ GATE_SCRATCH=/tmp/gate_f3_close coord_lead/tools/gate_file.sh Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D.lean Poincare4DModern.Core.swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond .lake/build/lib/lean
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D.lean 04:43:24Z sha256=a5d61c4b15962185077ca72c1cb929d3e4103814888f257176de5a7ef5dc8984
'Poincare4DModern.Core.swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_native_preSlab_filled_union_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_sub2B_nativeScaleFill_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond visited=52715
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond : Poincare4DModern.Core.P1AF3CloseSub2A_CleanOutwardCaps
exit=0 04:43:32Z
```

### [04] `Close_02` — `swarmP1AF3Close_sub2B_nativeScaleFill_uncond`
```text
$ GATE_SCRATCH=/tmp/gate_f3_close coord_lead/tools/gate_file.sh Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D.lean Poincare4DModern.Core.swarmP1AF3Close_sub2B_nativeScaleFill_uncond .lake/build/lib/lean
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D.lean 04:43:24Z sha256=a5d61c4b15962185077ca72c1cb929d3e4103814888f257176de5a7ef5dc8984
'Poincare4DModern.Core.swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_native_preSlab_filled_union_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_sub2B_nativeScaleFill_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmP1AF3Close_sub2B_nativeScaleFill_uncond visited=50285
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmP1AF3Close_sub2B_nativeScaleFill_uncond : Poincare4DModern.Core.P1AF3CloseSub2B_NativeScaleFill
exit=0 04:43:31Z
```

### [05] `Close_02` — `swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D`
```text
$ GATE_SCRATCH=/tmp/gate_f3_close coord_lead/tools/gate_file.sh Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D.lean Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D .lake/build/lib/lean
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D.lean 04:32:13Z sha256=a5d61c4b15962185077ca72c1cb929d3e4103814888f257176de5a7ef5dc8984
'Poincare4DModern.Core.swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_native_preSlab_filled_union_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_sub2B_nativeScaleFill_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D visited=67529
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D : Poincare4DModern.Core.P1AF3CloseSub2C_SlabCupRetraction →
  Poincare4DModern.Core.P1AF3CloseSub2D_WideShellPushedBranches → Poincare4DModern.Core.hP1A_v3
exit=0 04:32:28Z
```

### [06] `Close_03` — `swarmP1AF3Close_sub2C_slabCupRetraction_uncond`
```text
$ GATE_SCRATCH=/tmp/gate_f3_close coord_lead/tools/gate_file.sh Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_03_Sub2CSlabClearUncond4D.lean Poincare4DModern.Core.swarmP1AF3Close_sub2C_slabCupRetraction_uncond .lake/build/lib/lean
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_03_Sub2CSlabClearUncond4D.lean 04:32:13Z sha256=0e9b08e45664454d782f734715c0d644aaef9219892ce4cb33c9370b7873026e
'Poincare4DModern.Core.swarmP1AF3Close_sub2C_slabCupRetraction_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2D' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmP1AF3Close_sub2C_slabCupRetraction_uncond visited=49939
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmP1AF3Close_sub2C_slabCupRetraction_uncond : Poincare4DModern.Core.P1AF3CloseSub2C_SlabCupRetraction
exit=0 04:32:20Z
```

### [07] `Close_03` — `swarmP1AF3Close_hP1A_v3_of_sub2D`
```text
$ GATE_SCRATCH=/tmp/gate_f3_close coord_lead/tools/gate_file.sh Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_03_Sub2CSlabClearUncond4D.lean Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2D .lake/build/lib/lean
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Close_03_Sub2CSlabClearUncond4D.lean 04:32:13Z sha256=0e9b08e45664454d782f734715c0d644aaef9219892ce4cb33c9370b7873026e
'Poincare4DModern.Core.swarmP1AF3Close_sub2C_slabCupRetraction_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2D' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2D visited=67600
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmP1AF3Close_hP1A_v3_of_sub2D : Poincare4DModern.Core.P1AF3CloseSub2D_WideShellPushedBranches →
  Poincare4DModern.Core.hP1A_v3
exit=0 04:32:28Z
```
