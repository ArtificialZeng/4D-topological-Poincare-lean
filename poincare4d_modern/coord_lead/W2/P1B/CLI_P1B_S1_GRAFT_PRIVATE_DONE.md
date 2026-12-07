# CLI_P1B_S1_GRAFT_PRIVATE — UNCONDITIONAL CLOSURE OF `CdxUltra3AGraftEnvOfReady` AND `Poincare4DModern.Core.hP1B_v3`

- **Status**: **CLOSED & COMPILED INTO `.direct` (UNCONDITIONAL `CdxUltra3AGraftEnvOfReady` + UNCONDITIONAL `Poincare4DModern.Core.hP1B_v3`)**
- **Exclusive Ownership**:
  - Lean modules written: `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_P1Graft_*.lean` (5 modular `<600`-line files, 2013 lines total)
  - Report written: `coord_lead/W2/P1B/CLI_P1B_S1_GRAFT_PRIVATE_DONE.md`
  - Zero edits to `CdxUltra3A_*`, `CdxS1_*`, `CdxS2P2_*`, `P181S3_*`, `UniDrv_*`, `P2Slide_*`, `lakefile.toml`, or any frozen file.
- **Mandatory Single-Target `.direct` Build Queue** (used for every module):
  ```zsh
  zsh ../tmp/lean_slot_exec.sh zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/<Mod>.lean
  ```
- **Closure Verification**:
  - Exit status: `0` across all 5 modules
  - Compiler warnings: `0` across all 5 modules
  - Banned-token scan (`sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern`, excluding `#print axioms`): `CLEAN: 0 banned tokens`
  - `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]` on all 16 printed declarations, including `p1Graft_graftEnvOfReady_uncond` and unconditional `p1Graft_hP1B_v3_uncond : Poincare4DModern.Core.hP1B_v3`.

---

## 1. Delivered Modules, Line Counts & SHA256 Ledger

| Module (`Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_...`) | Lines | Exit | Warnings | Source SHA256 | `.direct` Olean SHA256 |
|---|---:|---:|---:|---|---|
| `P1Graft_01A_Body5AndProjClear4D.lean` | 304 | 0 | 0 | `cf71c838f80312e67a5a81519b90e269600b46f83965133cdf2d85d863795d8c` | `18b091173c9d3245257adc5f261746e5fad0f1b2a238309ffbedc0afda437888` |
| `P1Graft_01B_SubGropeFactory4D.lean` | 380 | 0 | 0 | `2b20f7d4e18a22c634d5e857184d7786962822cf33057f440758ed339a93be3b` | `08b25f8a866a3146d5fdab35bbe9741f7a2b69866eca6bab78186ae685bbf1db` |
| `P1Graft_02_ResolveSingleHandle4D.lean` | 582 | 0 | 0 | `c12479fa5c2aa26005f7f1a4d56d901e8d4a8c77640766d382e2be708416cfcb` | `60467225b780b6bad9a41e72640dcfb7f646de445f488b97a2dafc905a01bda8` |
| `P1Graft_03_PostGraftEnvTransport4D.lean` | 514 | 0 | 0 | `67c76032035a4666fbdbfab7fd8a2a5a54bd34a48982a37bb4450d0e54d78689` | `23fa6d153145b70065edcde516529eceef85bda9899db6a196e44d9406845498` |
| `P1Graft_CloseReadyGraftEnv4D.lean` | 233 | 0 | 0 | `18d6078327d404a68531ffcdaeab4fe818bd0dcadf8d18cb9a03a00efddc7120` | `2cab9f04c7408454a8d482bfb80c131a6542477093c652cc1c62cdaa2081cc7e` |

Imported already-compiled `Piece2Rich` endpoint (read-only):
- `OAI_SwarmP1BDirect_Step3_CdxS2P2_43_CloseRichPiece2_4D.lean`
  - Source SHA256: `fb713067d5bb359b04156eddf4e34278440d5e2f8b1e1f172540d8f03b30bcaf`
  - `.direct` Olean SHA256: `ec1270ee97cae71424dbe139217a804395c61fc7f2a616c1187296efecc1baa4`
  - Export used: `Poincare4DModern.Core.cdxS2P2_step1_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich`

---

## 2. Architecture & Key Exported Theorems

1. **`P1Graft_01A_Body5AndProjClear4D.lean`**:
   - `p1Graft_body5_props`: localizes `routeB07C1_h2Body5` and replacement Stage-6 supports against `V_priv_raw` and `B.V_room`.
   - `p1Graft_Zcore_disj_proj`: proves post-replacement `Z_core` avoids the exterior linking-annulus projection `K_proj` (deriving `1 - B.η₃d < ‖z_d‖` directly from `hKhdin_split` bounds without requiring an extra `hη₃d_pos` field).
2. **`P1Graft_01B_SubGropeFactory4D.lean`**:
   - `p1Graft_subGropeFactory`: constructs the rotated shifted height-2 sub-grope pair `(G_subNeg, G_subPos)` avoiding `Z_core` with mutually body-disjoint open caps inside `E_open_sh`, feeding `p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory`.
3. **`P1Graft_02_ResolveSingleHandle4D.lean`**:
   - `P1GraftResolvedHandlePkg` & `p1Graft_resolve_single_handle`: resolves any guarded `UniEngStage2BaseLiftPkg` into balanced `(-)`-side Stage-6 replacements (`V_priv`, `stage_new`, `W_new`, `Φ_new`, `D_st`) plus a height-3 exterior `(+)`-dual `(T_ext, D_ext)` raised via `p1bStep3_uniEng_raise_height2_to_height3_local`, avoiding `K_priv`, `Z_Sraw_core`, `r₂`, `r₃⁺`, and all replaced Stage-6 supports, with `V_priv` shrunk off `T_ext.carrier ∪ range D_ext.disc.framing`.
4. **`P1Graft_03_PostGraftEnvTransport4D.lean`**:
   - `p1Graft_axisCircles_sub_iUnion_h3`
   - `p1Graft_transport_resolvedHandle_to_roomTMinus`
   - `p1Graft_transport_resolvedHandle_to_env`: transports each pre-graft `P1GraftResolvedHandlePkg` across simultaneous localized Stage-6 grafting into live `P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂ (U_room \ Z_Sraw_core)`.
5. **`P1Graft_CloseReadyGraftEnv4D.lean`**:
   - **`Poincare4DModern.Core.p1Graft_graftEnvOfReady_uncond : CdxUltra3AGraftEnvOfReady`**
   - **`Poincare4DModern.Core.p1Graft_step1_of_piece2Rich_only : P1BStep3P181S3_S1_Piece2Rich → P1BStep3Prop181_Step1_Half1Height2AndR6Minus`**
   - **`Poincare4DModern.Core.p1Graft_hP1B_3A_of_piece2Rich_only`**
   - **`Poincare4DModern.Core.p1Graft_hP1B_v3_of_piece2Rich_only : P1BStep3P181S3_S1_Piece2Rich → Poincare4DModern.Core.hP1B_v3`**
   - **`Poincare4DModern.Core.p1Graft_step1_uncond : P1BStep3Prop181_Step1_Half1Height2AndR6Minus`**
   - **`Poincare4DModern.Core.p1Graft_hP1B_3A_uncond`**
   - **`Poincare4DModern.Core.p1Graft_hP1B_v3_uncond : Poincare4DModern.Core.hP1B_v3`**

---

## 3. Verbatim `#print axioms` Output

### `P1Graft_01A_Body5AndProjClear4D.lean`
```text
'Poincare4DModern.Core.p1Graft_body5_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_Zcore_disj_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `P1Graft_01B_SubGropeFactory4D.lean`
```text
'Poincare4DModern.Core.p1Graft_subGropeFactory' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `P1Graft_02_ResolveSingleHandle4D.lean`
```text
'Poincare4DModern.Core.p1Graft_resolve_single_handle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `P1Graft_03_PostGraftEnvTransport4D.lean`
```text
'Poincare4DModern.Core.p1Graft_axisCircles_sub_iUnion_h3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_transport_resolvedHandle_to_roomTMinus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.p1Graft_transport_resolvedHandle_to_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `P1Graft_CloseReadyGraftEnv4D.lean`
```text
'Poincare4DModern.Core.p1Graft_resolve_ready_handles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_tower_graft_and_envs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_graftEnvOfReady_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_step1_of_piece2Rich_only' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_hP1B_3A_of_piece2Rich_only' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_hP1B_v3_of_piece2Rich_only' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_step1_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_hP1B_3A_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1Graft_hP1B_v3_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
```
