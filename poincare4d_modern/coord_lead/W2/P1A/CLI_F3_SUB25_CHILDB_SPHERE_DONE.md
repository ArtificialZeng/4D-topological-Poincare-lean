# `CLI_F3_SUB25_CHILDB_SPHERE` — DONE (`S31CSub25DualSpherePieceV2` Unconditionally Closed, `k = 0`)

- **Lane ID**: `CLI_F3_SUB25_CHILDB_SPHERE` (`S31S_*`)
- **Status**: **CLOSED** (`exit 0`, **0** target warnings across all 20 `S31S_*` modules, **0** banned tokens across all 20 `S31S_*` modules, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` for every exported theorem)
- **Headline Closure**: Unconditionally proves **`S31CSub25DualSpherePieceV2`** (`S31C_04B1_MerTubeV2InterfaceAndSeam4D.lean`), closing `Sub2.5` `ChildB` Piece 1 of 2 (`k = 0`), reducing `S31C_04B1.s31c_sub25_childB_v2_of_pieces` from **`k = 2 → 1`**, and eliminating `hDualV2` all the way into literal untouched `hF3_sub2` and frozen `Poincare4DModern.Core.hP1A_v3` via `Sub25Seal_02`.
- **Frozen / Exclusive Ownership Verified**: Zero edits to `V0CanonicalInv2V3`, `S31C_*`, `Cdx25B_*`, `05E_*`, `V0_03*`, `Sub25Seal_*`, `lakefile.toml`, or any sibling/frozen files. Only `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_*.lean` and `coord_lead/W2/P1A/CLI_F3_SUB25_CHILDB_SPHERE_DONE.md` were created/written.

---

## 1. Transparent Interface Note (`S31C_04B0.S31CSub25DualSpherePiece` vs `S31C_04B1.S31CSub25DualSpherePieceV2`)

- `S31C_04B0_Sub25ChildBAssembly4D.S31CSub25DualSpherePiece` omitted the foreign neck-slab clearance hypothesis:
  ```lean
  hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  ```
  (needed so the punctured dual sphere constructed around `x_hit k` on `S1.B.swarmRetainedBase S1.ρ k` clears every foreign `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`, `m ≠ k`).
- Every compiled downstream assembly (`S31C_04B1_MerTubeV2InterfaceAndSeam4D`, `Cdx25B_09`, `Cdx25B_13`, `CdxUltra25_35Child`, `Sub25Seal_01`, `Sub25Seal_02 → hF3_sub2 / hP1A_v3`) therefore uses **`S31CSub25DualSpherePieceV2`**, which includes `hRetNS` (discharged unconditionally upstream by `Sub24ForeignBaseProbe` + `V0Stage1ClearV3`) together with the 5 V2 collar/arrival/clearance fields (`hCollar_inj`, `hCore_half_disj`, `hArr_sub_cball`, `hArr_disj_obs`, `hNeck_avoid_x_hit`).
- `S31S_02_CloseDualSpherePiece4D.lean` exports BOTH:
  1. **`s31s_sub25_dualSpherePieceV2_uncond : S31CSub25DualSpherePieceV2`** (unconditional `k = 0` closure of V2 Piece 1), and
  2. **`s31s_sub25_puncturedDualSphere_of_hRetNS`** (direct projection to `S31C_04B0.S31CSub25PuncturedDualSphere` given `hRetNS`).

---

## 2. Exported Headline Theorems (`S31S_01` & `S31S_02`)

### `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D.lean`
1. `Poincare4DModern.Core.s31s_sub25_dualSpherePieceV2_uncond : S31CSub25DualSpherePieceV2`
   - Unconditional closure of `Sub2.5` `ChildB` V2 Piece 1 (`k = 0`).
2. `Poincare4DModern.Core.s31s_sub25_puncturedDualSphere_of_hRetNS`
   - Projects `s31s_build_puncturedDualSphereV2` to `Nonempty (S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)` given `hRetNS`.
3. `Poincare4DModern.Core.s31s_sub25_childB_v2_of_merTubeV2`
   - Plugs `s31s_sub25_dualSpherePieceV2_uncond` into `S31C_04B1.s31c_sub25_childB_v2_of_pieces`, reducing `ChildB V2` from `k = 2 → 1` (requiring only `hP2 : S31CSub25MeridianTubePieceV2`).
4. `Poincare4DModern.Core.s31s_hF3_sub2_of_normalFaces_restore_outCorAnnulus`
   - Eliminates `hDualV2` from `Sub25Seal_02.sub25Seal_hF3_sub2_of_normalFaces_restore_outCorAnnulus` into literal untouched `V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`.
5. `Poincare4DModern.Core.s31s_hP1A_v3_of_restore_outCorAnnulus`
   - Eliminates `hDualV2` from `Sub25Seal_02.sub25Seal_hP1A_v3_of_restore_outCorAnnulus` into untouched frozen `Poincare4DModern.Core.hP1A_v3`.
6. `Poincare4DModern.Core.s31s_hP1A_v3_of_restore_s31cV2Annulus`
   - Eliminates `hDualV2` from `Sub25Seal_02.sub25Seal_hP1A_v3_of_restore_s31cV2Annulus` into untouched frozen `Poincare4DModern.Core.hP1A_v3`.

### `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_01_PuncturedDualSphere4D.lean`
- `Poincare4DModern.Core.s31s_build_puncturedSpherePreV2_gen`: Free-radii core assembly of `S31SPuncturedSpherePreV2` (exact meridian attaching circle, global `C^∞` framed cap `D_sph : SmoothCap4D b_punc`, finite double points, all global/Stage-1/`Z_body`/local-fill/collar/cap-boundary/neck-slab clearances, all 5 V2 collar/arrival certificates, and `S31STwoBallSheetData`).
- `Poincare4DModern.Core.s31s_build_puncturedDualSphereV2`: Instantiates `s31s_build_locRawSphere`, `s31s_build_puncturedSpherePreV2_gen`, and `s31s_twoBall_pairing_transport` at `extra05_r1CapRadius η_fill` to produce `Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k)`.

---

## 3. Complete `S31S_*` Module Manifest (20 Compiled Files, 10,971 Lines)

| Module (`Poincare4DModern/Core/...`) | Lines | SHA256 | Role |
| :--- | ---: | :--- | :--- |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00A1_SheetThresh4D.lean` | 597 | `75d6cc596ffca25d88015d66b37446ac43a5e37c661820932523765bb591c347` | Offset sheet-pairing threshold (`S31SSheetPairingThresh`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00A2_TwoBallPairing4D.lean` | 496 | `f66fa1d526af7874e2cade787ac08326681e4f7e7c7e802c53656ab5a178bd79` | Two-ball exact-sheet `SwarmFilledPairing` transport (`s31s_twoBall_pairing_transport`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00B1_LocalPush4D.lean` | 487 | `35931aeaab9be0e6a603921e0183d424d8b94c4995d0274a5bc359572b3c2fc0` | Local chart push & normal-shrink cutoff helpers |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00B2_ConstInnerThin4D.lean` | 596 | `4b9a07e4e44f287d9d74a67b5af45f3eefb1ee5f7b5524d67e507f56ed9adc0e` | Constant-inner thin cap-B thickening (`s31s_exists_capB_constInner_thin`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00C1_ShiftedGraphPullback4D.lean` | 572 | `42bdcc0458f4eb318a7ccd6c2ac2389e40584efa409b0675ecaa09f6c63d34d9` | Shifted retained-base graph pullback & local inverse |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00C2_StraightenAndNeckMap4D.lean` | 499 | `777aeb2facd253fcd4d4788a91e95dc8d78e9f5f827627e4eb59d88a8e2ca2f6` | Retained-base straightening & neck immersion pullback |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00C3_StraightenShiftedNeck4D.lean` | 488 | `5d6f217db2d4326d285fac32eb7b0cc485051d18abd7e3473c41808d9fe56c7e` | Straightened shifted-neck bundle (`s31s_exists_straightened_shifted_neck`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00D1_ObstaclePack4D.lean` | 522 | `fb591cfc38b67dbe4aed98877e30e5ca645618e603d40647a5aa9ef81b547ed9` | Closed global/Stage-1/local-fill/body obstacle package (`s31s_build_obstaclePack`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2A_RawSphereHelpers4D.lean` | 425 | `8659ea64d64480391edf6ef0fc67971107af868d1f8786f2150d1cd3be1371cf` | Dual-model sphere case splits, inner-cap openness, Whitney hit pole |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2B1_PushedSphereClear4D.lean` | 296 | `b3007770e1830a5a8a0e05cdf4d3edbca033c975db75b021641336653f5627a6` | Pushed dual sphere clearance vs `Z_ns` and sheet-hit localization |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2B_LocalizedRawSphere4D.lean` | 597 | `17dc90cc5af8fbc9cc98b28b89901f6c2d28b50041665a4a1f2806c10ae79a38` | Localized raw `C^∞` dual sphere (`s31s_build_locRawSphere`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00E1A_StereoCharts4D.lean` | 373 | `37d06284a329caa3f0fab8cc7de41055037cc443cde8907117532df378944f79` | Inverse stereographic charts on `S²` & immersion/reflection lemmas |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00E1B_CapBallsAndGL2Path4D.lean` | 476 | `b35f3724c60df312c0564d9e3044ae7eab54f702c1456dbcf4f75671d8dd4036` | Stereographic cap balls & smooth `GL₂⁺(ℝ)` path construction |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00E2_TinyStereoPuncture4D.lean` | 761 | `ba1a2386d04876f1ae7b03dbd95073b5b5138e7fa70330ded628d083f6d91722` | Tiny stereographic puncture diffeomorphism (`s31s_exists_tiny_stereo_puncture`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_00E3_MasterStereoPuncture4D.lean` | 700 | `a816caeb58905b06d4901156f9052f384e18fb38b9d3e1ec88fa5555574ada8f` | Master equatorial sphere-puncturing diffeomorphism (`s31s_exists_sphere_stereo_puncture`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_01A1_ClampAndTubularPullback4D.lean` | 552 | `fc1ca8047b3660d482047a6f9e6226c898262e98d8db079e26d767f0374be2fc` | Smooth radial clamp & 4D tubular pullback (`s31s_exists_tubular_pullback`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_01A2_NormalFrameBlend4D.lean` | 655 | `810fe83f75433c489f48bffbdb719bec53ad130cd24e8906d3fd0b80cb4e1f9a` | Annulus normal-frame blend bijectivity & injectivity (`s31s_annulus_blend_bij_and_inj`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_01A3_NormalMatchedFamily4D.lean` | 1019 | `f9f0258fc2aa351d2877ee8c2dabe02230eb5fe4af2f9d514fea240eedc40178` | Global 1-parameter normal-matched family (`s31s_build_normal_matched_family`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_01_PuncturedDualSphere4D.lean` | 727 | `6afc0f19aaded3492ca4fd4cc6cf30f48976d1d1af671c30caa864962bad7d26` | Punctured dual sphere V2 builder (`s31s_build_puncturedDualSphereV2`) |
| `BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D.lean` | 133 | `c8f9f8ff093b0f8e778ab37bd3da23d6f0097d77db96fab9daaf3a07893ec35f` | Unconditional V2 Piece-1 closure & `ChildB`/`hF3_sub2`/`hP1A_v3` bridges |

---

## 4. Verification Record (Build, Banned-Token Scan, Verbatim `#print axioms`)

### Build Command & Result
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D
```
- **Exit code**: `0` (`Build completed successfully (4297 jobs).`)
- **Target warnings across all `S31S_*.lean`**: `0`
- **Banned-token scan (`\b(sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide)\b` across all `S31S_*.lean`)**: `0` matches

### Verbatim `#print axioms` Output (`S31S_01` & `S31S_02`, from `exit 0` build log)
```text
ℹ [4199/4245] Replayed Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_01_PuncturedDualSphere4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_01_PuncturedDualSphere4D.lean:724:0: 'Poincare4DModern.Core.s31s_build_puncturedSpherePreV2_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_01_PuncturedDualSphere4D.lean:725:0: 'Poincare4DModern.Core.s31s_build_puncturedDualSphereV2' depends on axioms: [propext, Classical.choice, Quot.sound]
...
ℹ [4297/4297] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D.lean:126:0: 'Poincare4DModern.Core.s31s_sub25_dualSpherePieceV2_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D.lean:127:0: 'Poincare4DModern.Core.s31s_sub25_puncturedDualSphere_of_hRetNS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D.lean:128:0: 'Poincare4DModern.Core.s31s_sub25_childB_v2_of_merTubeV2' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D.lean:129:0: 'Poincare4DModern.Core.s31s_hF3_sub2_of_normalFaces_restore_outCorAnnulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D.lean:130:0: 'Poincare4DModern.Core.s31s_hP1A_v3_of_restore_outCorAnnulus' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D.lean:131:0: 'Poincare4DModern.Core.s31s_hP1A_v3_of_restore_s31cV2Annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (4297 jobs).
```

### Verbatim `#print axioms` Summary (Lower `S31S_00*` / `S31S_01A*` Stack)
Every `#print axioms` declaration across all 18 lower modules (`00A1`, `00A2`, `00B1`, `00B2`, `00C1`, `00C2`, `00C3`, `00D1`, `00D2A`, `00D2B1`, `00D2B`, `00E1A`, `00E1B`, `00E2`, `00E3`, `01A1`, `01A2`, `01A3`) also replayed cleanly in the same `exit 0` build with axioms strictly `[propext, Classical.choice, Quot.sound]`.
