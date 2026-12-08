# `CLI_F3_SUB24_S24C` — Frontier #3 `Sub2.4` / `Frontier_Swarm_V15` Slot-1 Unconditional Closure (`k = 1 → 0`)

- **Status**: **CLOSED (`k = 0`)** — `exit 0`, **0 target warnings**, **0 banned tokens** (`sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`/`implemented_by`/`extern`), every exported theorem strictly `[propext, Classical.choice, Quot.sound]`, **0 frozen-file edits** (`Inv2 = V0CanonicalInv2V3` and `V0Sub2_5_Stage2GropeResolution_V3` strictly untouched).
- **Timestamp**: `2026-12-08 07:49 GMT+8` (`2026-12-07T23:49Z`).
- **Build Command**:
  ```zsh
  zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_07_CloseSub24HP1A_4D Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_07A_CloseV15Slot1_4D
  ```
  (`Build completed successfully (4574 jobs).`)

## Headline Closure Theorems

1. **`Poincare4DModern.Core.s24c_07a_slot1_existential_closure`**
   - File: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_07A_CloseV15Slot1_4D.lean`
   - Type: **`Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred`** (unconditional `k = 0` closure of `Frontier_Swarm_V15` / `GPT35` Slot 1 for arbitrary prescribed `(oc, probe, ε)`).
2. **`Poincare4DModern.Core.s24c_07a_hP1A_v3_of_v15_slots23`**
   - File: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_07A_CloseV15Slot1_4D.lean`
   - Type: **`V0D03StageAwareCaseAChoice_ClosedLoc → V0D04JointCaseAR2BV3AndChildB → Poincare4DModern.Core.hP1A_v3`** (eliminates Slot 1 directly into untouched frozen `Poincare4DModern.Core.hP1A_v3`, leaving ONLY V15 Slots 2 & 3).
3. **`Poincare4DModern.Core.s24c_07_hP1A_v3_of_sub25V3`** (and **`s24c_07a_hP1A_v3_of_sub25V3`**)
   - Files: `S24C_07_CloseSub24HP1A_4D.lean` / `S24C_07A_CloseV15Slot1_4D.lean`
   - Type: **`V0Sub2_5_Stage2GropeResolution_V3 → Poincare4DModern.Core.hP1A_v3`** (eliminates `Sub2.4` unconditionally into untouched frozen `Poincare4DModern.Core.hP1A_v3`, leaving ONLY frozen `V0Sub2_5_Stage2GropeResolution_V3`).
4. **`Poincare4DModern.Core.s24c_07_exists_sub24_stage1_and_sep`**
   - File: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_07_CloseSub24HP1A_4D.lean`
   - Produces `(oc, probe, ε, hε_bounds, hε_capA, S1)` with `V0Stage1ClearV3_ClosedLoc` and literal `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)` directly from `Sub24ProtStage3Extra`.
5. **`Poincare4DModern.Core.s24c_06c7b_exists_monotone_S1_and_exact_sep`**
   - File: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7B_MonotoneCompactGuardSep4D.lean`
   - Core geometric engine combining:
     - `Sub24Prot_02C2.sub24Prot_exists_monotone_stage1_handoff_V3` (monotone two-shell halfway Stage-1 handoff),
     - `Cdx24P2_69/72/74` (compact annular radial guards, Pass 0, guard-preserving Pass 1),
     - `Sub24_06C2.sub24_pass2A_rawFamily_narrowShell` (opaque-puncture-proof Pass 2A at `c_out = 1 / 256`),
     - `S24C_06C7A.s24c_06c7a_pass2B_rawFamily_to_exact_sep_cIn` (`c_in = 1 / 512`-guarded Pass 2B),
     - `s24c_06c7b_parTorus_not_mem_guard512` (convexity + IVT seam-exclusion lemma discharging `hPar_disj` at `c_in = 1 / 512` directly from `Sub24ProtStage1HalfwayNeck.firstHalf_avoid_512`).
6. **`K_par = ∅` (`NoPar`) Closure + Obstruction 19**:
   - `S24C_06C3_CloseSub24NoPar4D.lean`: unconditional closure of `K_par = ∅` (`Extra05Round1SeparatedCapsV2_NoPar`).
   - `S24C_06C4_ParShellObstructionAndPostGuard4D.lean`: formal proof of Obstruction 19 (`s24c_06c4_exists_S1_not_fullTorProtected_of_predeclared`) showing predeclared `K_par ⊆ Z_extra` fails full-torus protection.

## Compiled Files & SHA-256 Checksums

All 12 compiled `.lean` modules below have matching fresh `.olean` artifacts in `.lake/build/lib/lean/Poincare4DModern/Core/` and `0` banned tokens in code:

| Module (`Poincare4DModern/Core/...`) | `.olean` Size | Source SHA-256 |
| :--- | :---: | :--- |
| `BKKPR15_16Stage4_SwarmP1AF3_S24C_06C1_CornerClearCapBdyFree4D.lean` | 7.9M | `7c7503305f6d62fa6c6c51f0d6f119c9e2f931ce6f5135d56991e0908a5c31e5` |
| `BKKPR15_16Stage4_SwarmP1AF3_S24C_06C2_TwoWallStripClear4D.lean` | 8.0M | `e6bf03355df95fd91853086755256771dca8436847d69799f400300c438d2bcd` |
| `BKKPR15_16Stage4_SwarmP1AF3_S24C_06C3_CloseSub24NoPar4D.lean` | 4.0M | `25ac2a8e451ac3d54493633cf1bba3063a87fd8da950385a9657f03ab025e09e` |
| `BKKPR15_16Stage4_SwarmP1AF3_S24C_06C4_ParShellObstructionAndPostGuard4D.lean` | 4.0M | `3549db336fc2de17221efe94b425ac110c6649516ae2d342b1b45c00acfb9832` |
| `BKKPR15_16Stage4_SwarmP1AF3_S24C_06C5A_TubeNeckDisjMono4D.lean` | 13M | `7fd74e98f5bd17aa64299ac542d943328d4b226f3a0fd37c4b9758606e91cc4c` |
| `BKKPR15_16Stage4_SwarmP1AF3_S24C_06C5B_ParShellConvexAndDiffPush4D.lean` | 5.6M | `4a9799da5c5fbfc0bb4116972e85b653b064ad1a0e5683b0512beff1f0c39d95` |
| `BKKPR15_16Stage4_SwarmP1AF3_S24C_06C5C_GluedNeckMonoExt4D.lean` | 7.4M | `de6301ee559633a727e014b4354e82e4511ab638fd85354f254d9be5f13b26ee` |
| `BKKPR15_16Stage4_SwarmP1AF3_S24C_06C6A_MonoGuideStrips4D.lean` | 4.5M | `2f1e34d737eb6344ff9e5d7f163b7f81c249bf949995adcccce676b97df7f11a` |
| **`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7A_Pass2BCInAndSlabDisc4D.lean`** | 7.9M | `de2dda5cb1c86b160557f901d413886667a268dec48cb31abd2b6198f45433b2` |
| **`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7B_MonotoneCompactGuardSep4D.lean`** | 11M | `e5fd0162e6ac3b69081e26a03a32f827c79d4bc8cc8c2f9ca6d5f846d125d4ea` |
| **`BKKPR15_16Stage4_SwarmP1AF3_S24C_07_CloseSub24HP1A_4D.lean`** | 1.3M | `bb146e778a17a0bd452a0226d62e3784f0857c6f86233a166be57437cbe82095` |
| **`BKKPR15_16Stage4_SwarmP1AF3_S24C_07A_CloseV15Slot1_4D.lean`** | 665K | `2588240afd2ac479fdb771dfa2bc0e69909e4fa01992006c3d5307300ed59c5a` |

*(Honesty note: `BKKPR15_16Stage4_SwarmP1AF3_S24C_06C6B_MonoCurvesAssembly4D.lean` [SHA-256 `b9cab5c88f841025774ac6b182ab7bc8470c37a8edd82db300e9f22deb0f6eed`] is an uncompiled superseded draft off the critical path and is NOT imported by any closure module.)*

## Verbatim `#print axioms` Output

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7A_Pass2BCInAndSlabDisc4D.lean:1057:0: 'Poincare4DModern.Core.s24c_06c7a_exists_narrowSlab_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7A_Pass2BCInAndSlabDisc4D.lean:1058:0: 'Poincare4DModern.Core.s24c_06c7a_rotated_slab_subset_thickening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7A_Pass2BCInAndSlabDisc4D.lean:1059:0: 'Poincare4DModern.Core.s24c_06c7a_pass2B_clear_all_necks_cIn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7A_Pass2BCInAndSlabDisc4D.lean:1060:0: 'Poincare4DModern.Core.s24c_06c7a_pass2B_rawFamily_to_exact_sep_cIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7B_MonotoneCompactGuardSep4D.lean:1445:0: 'Poincare4DModern.Core.s24c_narrowShell512_core_contact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7B_MonotoneCompactGuardSep4D.lean:1446:0: 'Poincare4DModern.Core.s24c_06c7b_parTorus_not_mem_guard512' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7B_MonotoneCompactGuardSep4D.lean:1447:0: 'Poincare4DModern.Core.s24c_06c7b_halfway_hLo_hHi' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7B_MonotoneCompactGuardSep4D.lean:1448:0: 'Poincare4DModern.Core.s24c_06c7b_exists_monotone_S1_and_exact_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_07_CloseSub24HP1A_4D.lean:161:0: 'Poincare4DModern.Core.s24c_07_exists_sub24_stage1_and_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_07_CloseSub24HP1A_4D.lean:162:0: 'Poincare4DModern.Core.s24c_07_hP1A_v3_of_sub25V3' depends on axioms: [propext, Classical.choice, Quot.sound]

info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_07A_CloseV15Slot1_4D.lean:140:0: 'Poincare4DModern.Core.s24c_07a_slot1_existential_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_07A_CloseV15Slot1_4D.lean:141:0: 'Poincare4DModern.Core.s24c_07a_hP1A_v3_of_v15_slots23' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_07A_CloseV15Slot1_4D.lean:142:0: 'Poincare4DModern.Core.s24c_07a_hP1A_v3_of_sub25V3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Auto-Chain Status

`Sub2.4` / V15 Slot 1 is closed (`k = 0`). Proceeding immediately to auto-chain into `Sub2.5` strictly under the `S24C_07*` prefix.
