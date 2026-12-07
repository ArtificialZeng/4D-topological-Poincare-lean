# AGY_P1B_1B — Pillar B Step 1B Report (`P1BDirectV2Step1Sub2_Contract7To5`)

**Timestamp:** `2026-12-07T04:11Z` (`12:11 GMT+8`, ahead of `04:25Z` scan cutoff)  
**Lane:** `p1b-1B`  
**Unique Named Target:** `Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5`  
**Verdict:** **UNCONDITIONALLY CLOSED (0 remaining hypotheses)** by `Poincare4DModern.Core.swarm_p1b_1B_contract7To5` (`visited=53169`, strictly `[propext, Quot.sound, Classical.choice]`, `sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`, `0` warnings, `0` forbidden tokens).

---

## 1. Audit of `P1BDirectHeight7PreData` & Component Integration

- **`P1BDirectHeight7PreData D` completeness:** No fields are missing and no `IsEmpty` obstruction exists for `7 → 5`. Because `H7.U k ⊆ OG.obstacleWExtᶜ` are already pairwise disjoint (`H7.U_pw`) and contain `(H7.G7 k).carrier \ range (OG.b_W k).map`, contraction `7 → 5` decouples completely per Whitney label `k : OG.κ` inside the open set `H7.U k \ p1bStep1B_dualAll D`, where `p1bStep1B_dualAll D := ⋃ l, range (D.Q.dual l).framing` is closed (`p1bStep1B_isClosed_dualAll`, proved unconditionally from `D.hNlf` + `D.Q.dual_sub` + compactness of `SphereS2 × ClosedD2`).
- **2nd-Level Top-Down Reduction (`01_Skeleton4D`):**
  `swarm_p1b_1B_contract7To5_of_sublemmas : P1BDirectV2Step1Sub2SublemmasHyp → P1BDirectV2Step1Sub2_Contract7To5` decomposes `7 → 5` into 4 named 2nd-level sublemmas, all 4 now unconditionally proved:
  1. `P1BStep1B_Sub1_Depth5Extraction` (`p1bStep1B_sub1_depth5Extraction_proved`, `02_Depth5TreeAndGraft4D`): extracts the finite family of pairwise body-disjoint depth-5 height-2 sub-gropes of `H7.G7 k` strictly inside `H7.U k \ p1bStep1B_dualAll D` with exact seam against compact `p1bStep1B_truncBody 2 5 (H7.G7 k)`.
  2. `P1BStep1B_Sub2_Stage7SeqContract` (`p1bStep1B_sub2_stage7SeqContract_proved`, `03_Contract765AndClose4D`): contracts all Stage-7 height-1 A-side sub-gropes sequentially (`7 → 6`) via compiled `p1bStep3_symContract_seq_pushOff_4d` (`OAI_SwarmP1BDirect_Step3_SymSeqContract4D`) into pairwise full-framing-disjoint, self-transverse, finite-DP, triple-free Stage-6 A-caps `Δ7A i j`.
  3. `P1BStep1B_Sub3_Stage6BalancedContract` (`p1bStep1B_sub3_stage6BalancedContract_proved`, `03_Contract765AndClose4D`): separates the compact Stage-6 packages `S6 i ∪ ⋃ j, range (Δ7A i j).disc.framing` into pairwise-disjoint open sets inside `H7.U k \ p1bStep1B_dualAll D` via `exists_pairwise_disjoint_open_nhds_of_compact` and applies compiled `asymmetricContractSurfaceStageA_balanced` (`OAI_SwarmSep_AsymBalance4D`) (`6 → 5`) to emit pairwise full-framing-disjoint, `body5`-open-clear, self-transverse, finite-DP, triple-free, **balanced** (`discSelfInterSignSum P.orient = 0`) Stage-5 caps `C5 i`.
  4. `P1BStep1B_Sub4_Height5GraftAndClearance` (`p1bStep1B_sub4_height5GraftAndClearance_proved`, `02_Depth5TreeAndGraft4D`): grafts `C5 k` onto the untouched levels 1–5 body of `H7.G7 k` via cast-free `p1bStep1B_exists_graftCaps` / `p1bStep1B_graftStep` (paralleling `SmoothModelGrope4D.replaceLeaves` from gated `OAI_SwarmP1BDirect_Step1_Depth1Prep4D`), verifying all 17 fields of `P1BDirectHeight5GropeFamily D` (including `stage1_eq`, `U`, all 3 `D.Q.dual` clearances, global `cap_pw`, global `cap_open_body`, `cap_self_transverse`, `cap_self_finite`, `cap_no_triple`, `cap_balanced`).
- **Reference to already-gated Step 1 components:** The 3 already-gated Step 1 component lemmas (`step1_exterior_parallelCopies` in `Step1_Depth1Prep4D`, `step1_handle_build_matched_necks` in `Step1_BaseTube4D`, `step1_caps_align_transverse_to_SB_family` in `Step1_L17_4_BaseAlign4D`) are BKKPR Lemmas 17.4–17.5 height-raising primitives for **Step 1A (`2 → 7`)**; `Step1_Depth1Prep4D` and `Step1_SymPushOff_Grope4D` (`step1_isCompact_bdy`, `step1_isCompact_surfaceThickening`, `step1_isCompact_capRange`, `step1_cap_range_subset_open_union_bdy`, `step1_torus_disjoint_bdy`) are imported and used directly in `01`/`02`/`03`.

---

## 2. Finalized Files, Post-Build SHA-256 Checksums, & Timestamps

All files are strictly within the exclusive write domain (`git diff --name-only` is empty; no frozen or out-of-domain files touched). Every `.lean` mtime strictly precedes its `.direct` `.olean` mtime, and forbidden-token grep returned `CLEAN` (0 matches).

| File | Lines | Post-Build `shasum -a 256` | `.lean` mtime (GMT+8) | `.direct/.olean` mtime (GMT+8) |
| :--- | --: | :--- | :--- | :--- |
| `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_01_Skeleton4D.lean` | 362 | `b2c3a5c53f8f03b750b0269d3a26e8c184a54fba74f5636d407d79fcf863e60e` | `2026-12-07 12:07:48` | `2026-12-07 12:08:05` |
| `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_02_Depth5TreeAndGraft4D.lean` | 625 | `e100263179803d5b1ea3329e02e36dcbfd2754dc1d1d276bd97961e59def4519` | `2026-12-07 12:07:48` | `2026-12-07 12:08:56` |
| `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_03_Contract765AndClose4D.lean` | 410 | `fe642879f4ebb93ae3d58cb801bce9660df911d7d7c1682e85a929d5631d57e4` | `2026-12-07 12:07:48` | `2026-12-07 12:09:00` |

---

## 3. Verbatim `gate_file.sh` Outputs (Post-Final-Build)

### 3.1 `01_Skeleton4D` — `swarm_p1b_1B_contract7To5_of_sublemmas`

```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_01_Skeleton4D.lean 04:09:25Z sha256=b2c3a5c53f8f03b750b0269d3a26e8c184a54fba74f5636d407d79fcf863e60e
'Poincare4DModern.Core.p1bStep1B_isClosed_dualAll' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarm_p1b_1B_contract7To5_of_sublemmas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALK root=Poincare4DModern.Core.swarm_p1b_1B_contract7To5_of_sublemmas visited=47375
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_1B_contract7To5_of_sublemmas : Poincare4DModern.Core.P1BDirectV2Step1Sub2SublemmasHyp →
  Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5
exit=0 04:09:39Z
```

### 3.2 `02_Depth5TreeAndGraft4D` — `p1bStep1B_sub1_depth5Extraction_proved` & `p1bStep1B_sub4_height5GraftAndClearance_proved`

```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_02_Depth5TreeAndGraft4D.lean 04:09:25Z sha256=e100263179803d5b1ea3329e02e36dcbfd2754dc1d1d276bd97961e59def4519
'Poincare4DModern.Core.p1bStep1B_sub1_depth5Extraction_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.p1bStep1B_sub4_height5GraftAndClearance_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALK root=Poincare4DModern.Core.p1bStep1B_sub1_depth5Extraction_proved visited=47419
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.p1bStep1B_sub1_depth5Extraction_proved : Poincare4DModern.Core.P1BStep1B_Sub1_Depth5Extraction
exit=0 04:10:32Z
```

```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_02_Depth5TreeAndGraft4D.lean 04:09:25Z sha256=e100263179803d5b1ea3329e02e36dcbfd2754dc1d1d276bd97961e59def4519
'Poincare4DModern.Core.p1bStep1B_sub1_depth5Extraction_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.p1bStep1B_sub4_height5GraftAndClearance_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALK root=Poincare4DModern.Core.p1bStep1B_sub4_height5GraftAndClearance_proved visited=47417
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.p1bStep1B_sub4_height5GraftAndClearance_proved : Poincare4DModern.Core.P1BStep1B_Sub4_Height5GraftAndClearance
exit=0 04:10:32Z
```

### 3.3 `03_Contract765AndClose4D` — `p1bStep1B_sub2_stage7SeqContract_proved`, `p1bStep1B_sub3_stage6BalancedContract_proved`, & `swarm_p1b_1B_contract7To5`

```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_03_Contract765AndClose4D.lean 04:09:25Z sha256=fe642879f4ebb93ae3d58cb801bce9660df911d7d7c1682e85a929d5631d57e4
'Poincare4DModern.Core.p1bStep1B_sub2_stage7SeqContract_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.p1bStep1B_sub3_stage6BalancedContract_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarm_p1b_1B_contract7To5' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.p1bStep1B_sub2_stage7SeqContract_proved visited=52894
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.p1bStep1B_sub2_stage7SeqContract_proved : Poincare4DModern.Core.P1BStep1B_Sub2_Stage7SeqContract
exit=0 04:09:42Z
```

```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_03_Contract765AndClose4D.lean 04:09:25Z sha256=fe642879f4ebb93ae3d58cb801bce9660df911d7d7c1682e85a929d5631d57e4
'Poincare4DModern.Core.p1bStep1B_sub2_stage7SeqContract_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.p1bStep1B_sub3_stage6BalancedContract_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarm_p1b_1B_contract7To5' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.p1bStep1B_sub3_stage6BalancedContract_proved visited=50102
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.p1bStep1B_sub3_stage6BalancedContract_proved : Poincare4DModern.Core.P1BStep1B_Sub3_Stage6BalancedContract
exit=0 04:09:41Z
```

```text
== gate_file Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_03_Contract765AndClose4D.lean 04:09:25Z sha256=fe642879f4ebb93ae3d58cb801bce9660df911d7d7c1682e85a929d5631d57e4
'Poincare4DModern.Core.p1bStep1B_sub2_stage7SeqContract_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.p1bStep1B_sub3_stage6BalancedContract_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.swarm_p1b_1B_contract7To5' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarm_p1b_1B_contract7To5 visited=53169
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarm_p1b_1B_contract7To5 : Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5
exit=0 04:09:42Z
```

---

## 4. Ready-to-Submit Gate Request Lines (for Coordinator)

*(Not written directly to `CLAUDE_GATE_REQUESTS.md` per exclusive write-domain rules.)*

```text
2026-12-07T12:11+08:00 | Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_01_Skeleton4D.lean | Poincare4DModern.Core.swarm_p1b_1B_contract7To5_of_sublemmas | b2c3a5c53f8f03b750b0269d3a26e8c184a54fba74f5636d407d79fcf863e60e | [MSG 10 §3 p1b-1B 2ND-LEVEL REDUCTION, .direct overlay, local visited=47375] P1BDirectV2Step1Sub2SublemmasHyp → P1BDirectV2Step1Sub2_Contract7To5 (4 named 2nd-level sublemmas; 0 warnings, standard 3 axioms, sorryAx=false, unknown=0, unsafe_or_partial=0; .lean 12:07:48 < .olean 12:08:05)
2026-12-07T12:11+08:00 | Poincare4DModern/Core/OAI_SwarmP1BDirect_Step1B_Contract75_03_Contract765AndClose4D.lean | Poincare4DModern.Core.swarm_p1b_1B_contract7To5 | fe642879f4ebb93ae3d58cb801bce9660df911d7d7c1682e85a929d5631d57e4 | [MSG 10 §3 p1b-1B UNCONDITIONAL CLOSURE, .direct overlay, local visited=53169] 0-hypothesis unconditional proof of named Pillar B sublemma 1B Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5 (all 4 2nd-level sublemmas proved via p1bStep3_symContract_seq_pushOff_4d + asymmetricContractSurfaceStageA_balanced + cast-free depth-5 grafting; 0 warnings, standard 3 axioms, sorryAx=false, unknown=0, unsafe_or_partial=0; .lean 12:07:48 < .olean 12:09:00)
```
