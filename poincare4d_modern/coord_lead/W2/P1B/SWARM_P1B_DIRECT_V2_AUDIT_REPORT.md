# Pillar 1B Direct V2 — Adversarial Audit Report (`@p1b-auditor`, Part A)

**Timestamp:** `2026-12-07T03:42Z` (`11:42 GMT+8`)  
**Audited files (read-only):**
- [OAI_SwarmP1BDirect_SkeletonV2_4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_SkeletonV2_4D.lean) (`552` lines)
- [OAI_SwarmP1BDirectV2_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirectV2_Attack_Findings4D.lean) (`1,605` lines)
- [OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D.lean) (`420` lines, local visited `81,909`)

---

## 1-Line Audit Verdict

**NO `IsEmpty`/vacuity/framing/budget bugs in `SkeletonV2_4D` (`P1BDirectV2Step1..3` are all mathematically sound & non-vacuous under Corrected Route B `≤ 55` hops); `∀ H5` in Step 2 is NOT too strong (`Extra1 = True` suffices; Step 2 already builds `SixLevelRim` from arbitrary `H5`), `∀ (H5,C1)` in Step 3 is NOT too strong for Corrected Route B (`Extra2 = True`) but IS too strong for Route A (`v2_attack2_dual_clear_admits_2disk_tangency`; needs `Extra2 := T6_dual_L_clear ∧ T6_dual_stage1_slice`), AND `WitnessAndSublemmas4D` has a concrete internal seam defect in `P1BDirectV2Step2Sub2_Level7BalancedCaps` (quantifies over arbitrary `B6 : P1BDirectSixLevelBodyFamily` lacking positive Stage-1 `D.Q.dual` slice/rim fields, plus `step2Extra_of_sublemmas` hardcodes `Extra2 := True`, plus `P1BDirectHeight7PreData.U_pw` forces cross-index separation into `Step1Sub1`).**

---

## 1. Per-Structure & Per-Step Audit (`SkeletonV2_4D.lean`)

| Target | Verdict | Findings |
| :--- | :---: | :--- |
| **`P1BDirectHeight5GropeFamily`** (`L73–112`) / **`P1BDirectV2Step1`** (`L293–300`) | **SOUND / NON-VACUOUS** | Literal `stage1_eq : (G5 k).stage = (D.G_W k).stage1` preserves `D.Q.product_patch k` and positive genus; `SmoothModelSurfaceStage4D.genus_pos` enforces genus `≥ 1` at all 5 surface stages; `dp_open` is automatic (`v2_attack1_h5_cap_dp_open`); height raising `2 → 7 → 5` fits inside `chainControlRadius δ_out 16` with `> 1,700×` margin (`27^5 = 14,348,907 < 10^8`, collapse `20^8 = 2.56 × 10^{10}`, `v2_attack1_step1_height5_budget`). |
| **`P1BDirectRerootedSixLevel`** (`L115–155`) | **SOUND / INHABITED** | `OuterWhitneyCollar4D innerBoundary (OG.b_W k)` places `‖p.1.1‖ = 1/2` at the inward `innerBoundary` (strictly inside `stage1 \ range b_W ⊆ H5.U k`), consistent with `product_eq` (`t₀ ≤ ‖p.1.1‖ ≤ 1/2`) and `image_sub : Φ '' W ⊆ H5.U k`. `AllUncappedNonempty` guarantees both `.first` and `.second` outlets at Levels 1..5 (`v2_attack2_allUncappedNonempty_both_factors`), while legitimately permitting `IsEmpty Terminal` at `.partiallyCapped` Level 6 (`v2_attack2_exists_partiallyCapped_empty_terminal`, modeling embedded Stage-5 caps). **Directly witnessed unconditionally for arbitrary `H5`** by `p1bStep2_exists_rerootedSixLevelExtra` (`Step2_SixLevelReroot4D.lean:100`) and `p1bStep2_exists_rerootedSixLevelRim` (`Step2_SixLevelRim4D.lean:102`). |
| **`P1BDirectOneStoreyCappedTowerV2`** (`L173–197`) / **`P1BDirectV2Step2`** (`L304–311`) | **STANDALONE SOUND; NEGATIVE-ONLY DUAL SEAM** | Non-spin framing parity at height 5 works (`2^4 = 16` paired `(+, -)` `D.Q.dual` hits, net `Δ selfInter = 0`, `Δ e(ν) = ±1`). Pairwise disjointness of `baseCarrier` (`v2_attack3_t6_baseCarrier_pairwise_disjoint`) and local finiteness of `cap7` (`v2_attack3_cap7_locallyFinite`) are **automatic**. **Seam defect**: all 4 `T6_dual_*_clear` fields are purely negative disjointness predicates; `v2_attack2_dual_clear_admits_2disk_tangency` (compiled, gated) deforms any clean `C1` into a valid `C1'` whose Stage 1 meets `(D.Q.dual k₀).core` in a full 2-disk (uncountably many non-transverse hits). |
| **`P1BDirectSeparatedSevenLevelPreData`** (`L201–225`) / **`P1BDirectV2Step3`** (`L315–323`) | **SOUND VIA CORRECTED ROUTE B ONLY** | Route A (`D.Q.dual` `G_2`-splitting, `≤ 21` hops) is blocked on arbitrary `C1` by `v2_attack2_dual_clear_admits_2disk_tangency`. Naive 4-stage external contraction in Route B overflows `p1bEpsInt` (`148 > 144` hops, `v2_attack4_naive_routeB_overflows_144`). **Corrected Route B** (`4 → 1` internal pre-contraction inside `H5.U k` + 1 external contraction `1 → 0`) fits strictly in `≤ 53–55` hops (`< 99`, `v2_attack4_precontracted_routeB_in_budget`) and never touches `D.Q.dual`. |
| **`p1bDirectV2_step4_proved` & `swarm_p1bDirectV2_hP1B_v3_of_steps123`** (`L376–544`) | **SOUND** | Zero vacuity; `ps := [.uncapped, .uncapped, .uncapped]` definitionally matches `p1bSevenLevelPattern`; delegates cleanly to frozen `hP1B_v3_of_preparedGeometricTowerAssembly`. |

---

## 2. Answer to Claude Msg 09 §3.3 — Is Universal Quantification Over `∀ H5` / `∀ (H5, C1)` Too Strong?

1. **`∀ H5` in `P1BDirectV2Step2`: NO (not too strong).**
   - `H5` already pins `(H5.G5 k).stage = (D.G_W k).stage1` literally, exports all 3 `dual_*_clear` fields, and requires pairwise-disjoint, body-clear, self-transverse, finite-DP, triple-free, balanced Stage-5 caps in pairwise-disjoint locally finite `δ_out`-rooms `H5.U k ⊆ OG.obstacleWExtᶜ`.
   - Step 2's own compiled code (`p1bStep2_exists_rerootedSixLevelExtra` / `p1bStep2_exists_rerootedSixLevelRim`) ALREADY constructs the enriched 6-level body chart from an **arbitrary** `H5`.
   - **Exact `Extra1` needed:** `True` (empty predicate).

2. **`∀ (H5, C1)` in `P1BDirectV2Step3`: ROUTE-DEPENDENT.**
   - **Under Corrected Route B** (active route in `Step3_*`, intrinsic BKKPR Prop. 18.1 + `4 → 1` pre-contraction inside `H5.U k`, `≤ 55` hops): **NO** — `Extra2 := True` suffices.
   - **Under Route A** (`D.Q.dual` `G_2`-splitting, `≤ 21` hops): **YES (strictly too strong)** by `v2_attack2_dual_clear_admits_2disk_tangency`. Exact minimal `Extra2` fields required for `swarm_p1bDirectV2_hP1B_v3_of_witnessChain` (both already implied by Step 2's `P1BDirectRerootedSixLevelExtra.collar_L_sub_pushBox` + `hδ_push_patch` + `stage1_patch_core_iff` in `Step2_SixLevelReroot4D.lean:80-95`):
     - `T6_dual_L_clear : ∀ k, Disjoint (range (D.Q.dual k).framing) ((C1.T6 k).Φ '' (C1.T6 k).L)`
     - `T6_dual_stage1_slice : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower), (C1.T6 k).tower = Tower.attach r₁ h₁ → range (D.Q.dual k).framing ∩ ((C1.T6 k).Φ '' r₁.surface.image) = (fun v : ClosedD2 => (D.Q.dual k).framing (D.Q.hitSphere k, v)) '' univ`
     *(Equivalently: `stage1_patch_core_iff : ∀ k r₁ h₁, ... → ∀ w v, ‖w - D.Q.hitBase k‖ ≤ D.Q.patchRadius k → ‖v‖ ≤ 1 → ((D.G_W k).stage1.baseMap (euc2ProdToEuc4 (w, v)) ∈ (C1.T6 k).Φ '' r₁.surface.image ↔ v = 0)`.)*

---

## 3. Audit of `OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D.lean` (New Findings!)

- **Section 1 (`swarm_p1bDirectV2_hP1B_v3_of_witnessChain`, `L43–140`):** **SOUND.** Cleanly weakens universal quantification via parametric `Extra1` / `Extra2` with zero edits to frozen files.
- **Finding W1 — CRITICAL INTERNAL SEAM DEFECT in Step 2 Sublemmas (`L228–288`):**
  - `P1BDirectV2Step2Sub2_Level7BalancedCaps` (`L258–274`) universally quantifies over **`∀ B6 : P1BDirectSixLevelBodyFamily D H5`**, which contains **ONLY** `T6` and the 4 purely negative `T6_dual_*_clear` fields — omitting the positive Stage-1 `D.Q.dual` transverse-hit / slice (`stage1_patch_core_iff`) and rim/collar fields (`P1BDirectRerootedSixLevelRim`) that Step 2's own `Stage1Clear4D` relies on!
  - The exact same 2-shear construction from `v2_attack2_dual_clear_admits_2disk_tangency` (ignoring `cap7`) produces a valid adversarial `B6'` colliding with `(D.Q.dual k₀).core` along a full 2-disk (we will formally compile `audit_b6_dual_clear_admits_2disk_tangency` in `OAI_SwarmP1BDirectV2_Audit_01_SeamCheck4D.lean` if desired; note `P1BDirectV2Step2Sub2` should take an `ExtraB6` witness carrying `P1BDirectRerootedSixLevelRim`).
  - Furthermore, `swarm_p1bDirectV2_step2Extra_of_sublemmas` (`L285–288`) hardcodes `Extra2 := fun ... => True`, discarding any `Extra2` needed by Route A.
  - **Fix (in a witness-form Step 2 sublemma reduction, without editing frozen `SkeletonV2_4D`):** parameterize `Step2Sub1`/`Step2Sub2` by `ExtraB6` (carrying `P1BDirectRerootedSixLevelRim` — already proved unconditionally in `p1bStep2_exists_rerootedSixLevelRim`!) and propagate `Extra2`.
- **Finding W2 — Spec Over-Strengthening in Step 1 Sublemma 1A (`L157–188`):**
  - `P1BDirectHeight7PreData` requires **pairwise-disjoint** rooms `U_pw : Pairwise (fun k l => Disjoint (U k) (U l))` of diameter `p1bDeltaOut ε` ALREADY on `G7` (height 7), BEFORE `Step1Sub2_Contract7To5`. In standard BKKPR `2 → 7 → 5`, Stage-7 caps still intersect across `k ≠ l` until the 2-color Even/Odd contraction `7 → 6`, so `G7` only has overlapping `chainControlRadius (p1bDeltaOut ε) 16` rooms. Satisfiable (e.g., raise `2 → 8` + contract `8 → 7`, `27^6 ≈ 3.87 × 10^8 ≪ 20^8`), NOT vacuous, so `@p1b-step1` should either relax `P1BDirectHeight7PreData` to overlapping `chainControlRadius (p1bDeltaOut ε) 16` rooms or prove `P1BDirectV2Step1` directly.
- **Finding W3 — Step 3 Sublemma 3B (`P1BDirectV2Step3Sub2_RoomAndOutletPackaging`, `L328–384`) IS SOUND & UNCONDITIONALLY PROVABLE!**
  - Wait: check `OG.obstacleWExt` closedness — since `Φ '' (support ∪ L) ⊆ H5.U k ⊆ OG.obstacleWExtᶜ`, `range (F7 k t).disc.disc.core ⊆ OG.obstacleWExtᶜ` (interior via `F7_int_avoid_obs`, boundary via `collar` into `Φ '' tower.support ⊆ H5.U k`), `range collar ⊆ stage1 ⊆ D.N₀ k`, strict `< p1bEpsInt ε` on compact `preCarrier k` opens to `Ω k ⊆ OG.obstacleWExtᶜ` (`p1bStep2_exists_open_hasControlDiameter_of_compact`), `Ω_lf` follows from `P.proper_r` + `H5.U_lf` + `Ω_small`, and disjoint open cores `A_t` are disjoint from `closure A_s = A_s ∪ ∂A_s` (`∂A_s ⊆ Φ '' tower.support`, disjoint from `A_t` via `F7_int_avoid_base`), so metric Voronoi neighborhoods give open pairwise-disjoint `V_t k t`! *(Great immediate unconditional target for Part B!)*

---

## 4. Machine-Checked Audit Artifacts (Part A & Part B — Frozen / Gated)

### 4.1 `OAI_SwarmP1BDirectV2_Audit_01_SeamCheck4D.lean` (**FROZEN, CLAUDE-PASS L124–L130**)
- Path: [OAI_SwarmP1BDirectV2_Audit_01_SeamCheck4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirectV2_Audit_01_SeamCheck4D.lean) (`428`L, `.direct` overlay, `0` warnings, `0` forbidden tokens, axioms `[propext, Quot.sound, Classical.choice]`)
- `sha256=5ac354ffb8c1973edc97fdbbb54d79cc997139a7352d468b797ced3c67abbf60` (`.lean 11:46:14 < .olean 11:46:31`)
- All 7 roots passed verbatim `gate_file.sh` and Claude Msg 11 sweep (`L124–L130`):
  - `audit_p1bStep2Sub1_sixLevelBody_uncond` (`visited=70502`, `UNCONDITIONAL` — **CLOSES Pillar B `2A`**)
  - `audit_p1bStep3Sub2_roomAndOutletPackaging_uncond` (`visited=52429`, `UNCONDITIONAL` — **CLOSES Pillar B `3B`**)
  - `audit_p1bStep3_of_sub1` (`visited=52441`, `REDUCTION`)
  - `audit_p1bStep2_of_rim_caps` (`visited=70530`, `REDUCTION`)
  - `audit_p1bStep2_of_rim_caps_exporting_routeA` (`visited=70528`, `REDUCTION`)
  - `audit_p1bStep2_extra_dual_L_clear` (`visited=52286`, `UNCONDITIONAL SUBLEMMA`)
  - `audit_p1bStep2_b6_dual_clear_admits_2disk_tangency` (`visited=52422`, `CONDITIONAL OBSTRUCTION`)

### 4.2 `OAI_SwarmP1BDirectV2_Audit_02_SO4Parity4D.lean` (**FROZEN, LOCALLY GATED — QUEUED TO `@verifier`**)
- Path: [OAI_SwarmP1BDirectV2_Audit_02_SO4Parity4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirectV2_Audit_02_SO4Parity4D.lean) (`1348`L, `.direct` overlay, `0` warnings, `0` forbidden tokens in code, axioms `[propext, Quot.sound, Classical.choice]`)
- `sha256=24eddf4b5172ca3c4ec51db8a8d3a328ce5455cd4a1cd6f620ffa5f4be1dc66b` (`.lean 13:00:51 < .olean 13:01:26`)
- Self-contained elementary proof of `π₁(SO(4)) = ℤ/2` via unit-quaternion 2-sheeted covering `qMat : S³ × S³ → SO(4)` (Shepperd trace formula + discrete 2D grid lifting + Euclidean Gram-Schmidt `gsMat : GL⁺(4, ℝ) → SO(4)`). All 3 roots passed verbatim `gate_file.sh` (`exit=0`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`):
  - `Poincare4DModern.Core.qMat_surj_SO4` (`visited=18867`, `UNCONDITIONAL SUBLEMMA`)
  - `Poincare4DModern.Core.audit_so4_odd_rot23_not_nullhomotopic` (`visited=22698`, `UNCONDITIONAL SUBLEMMA`)
  - `Poincare4DModern.Core.audit_gl4_odd_rot23_no_disk_extension` (`visited=22932`, `UNCONDITIONAL SUBLEMMA` — formalizes the non-spin odd normal-framing twist non-extension obstruction showing why Step 2B requires `P1BDirectV2Step2Sub2_CapsFromRimWithGauge` instead of fixed-`Φ` `CapsFromRim` / `Level7BalancedCaps`)

*(Note: `OAI_SwarmP1BDirectV2_Audit_03_IntermediateAudit4D.lean` remains an unqueued local draft paused per coordinator directive `#123` / Msg 11 §3(d) to prioritize active 2nd-level sublemma closures before `05:20Z`.)*

---

## 5. Msg 10 §3.7 Intermediate Structure Ledger & Step `1A`/`3A` 2nd-Level Reduction Audit (`05:02Z`)

### 5.1 Universal Intermediate Structures (`WitnessAndSublemmas4D.lean`)
| Structure | Sublemma | Verdict | Evidence |
| :--- | :---: | :---: | :--- |
| `P1BDirectHeight7PreData` | `1B` | **SUFFICIENT (CLOSED)** | Unconditionally closed by `swarm_p1b_1B_contract7To5` (`visited=53169`, Claude-PASS L169). |
| `P1BDirectStep3SeparatedCores` | `3B` | **SUFFICIENT (CLOSED)** | Unconditionally closed by `audit_p1bStep3Sub2_roomAndOutletPackaging_uncond` (`visited=52429`, Claude-PASS L125) and `AGY_P1B_3B` (`52430`). |
| `P1BDirectSixLevelBodyFamily` | `2B` | **DEFECTIVE (3 blockers)** | (1) `L`-bloat (`L' := support ∪ L`) breaks `T6_dual_L_clear`/`Rim`; (2) purely negative `T6_dual_*_clear` allows full 2-disk tangency (`audit_p1bStep2_b6_dual_clear_admits_2disk_tangency`, L130); (3) fixed `T6.Φ` hits odd `π₁(SO(4)) = ℤ/2` normal-framing parity obstruction (`Audit_02_SO4Parity4D`). Resolved by canonical gauge-aware target `P1BDirectV2Step2Sub2_CapsFromRimWithGauge` (Claude-PASS L146–L150, in `five_atomic` baseline `136,641`). |

### 5.2 Step `1A` (`Step1_Sub1Reduction4D.lean`, queued L198–L200) Soundness Notes
- **Budget & top-down pipeline: SOUND.** 8-round BKKPR leapfrog `(1,1) → (8,9) → height 9` fits strictly inside `6.4B` (`2 * r9 + 1 = 3,979,160,891 ≤ 6,400,000,000`, `step1_gropeHeightRaisingRadius_le_chain16` `13,688`), actively wiring all 3 Claude-gated Step 1 component lemmas (`45,910`, `44,389`, `46,556`).
- **Seam catch (already handled by `@p1b-step1` in `#128`):** `Step1AL17_4PreAlign` omits cross-index `openCapsB_disj_body` (`k₁ ≠ k₂`), so `C_B(k₁).disc.core` is unconstrained against foreign `G_std.stage` and `G_kept.bodyCarrier`. `@p1b-step1` independently bypassed this cleanly in `Step1_Sub3L17_4Thin4D.lean` (`L209`, `48,981`) via explicit `hOpenCapsB` without editing frozen `Sub1Reduction4D.lean`.

### 5.3 Step `3A` (`Step3_Sub1Reduction4D.lean`, Claude-PASS L159–L161) Soundness Notes
- **Fixed-`Φ` check: SAFE.** `3A-1`/`3A-2` inherit valid `SwarmLevel4OutletDisk` collar germs from `C1.cap7`; `3A-3` builds fresh `(stage_new, Φ_new)`; `3A-4` (`P1BStep3Sub1D_MinusOutletFillsAndTwist`) outputs a **fresh `T6'`** inside `P1BStep3BodyClearMinusCaps`, avoiding the fixed-`Φ` framing-parity trap.
- **Seam catch on `3A-5` (`P1BStep3BodyClearMinusCaps`, `L179–L209`):**
  1. `isPlus' : ∀ k, (T6' k).tower.Terminal → Bool` is an **unconstrained `Bool`** with NO `Stage6Decomp` linking `isPlus'` to the `(+)`/`(-)` split of `T6'` (an adversarial `BM` could set `isPlus' := fun _ _ => false`, vacating `F7_pos` and leaving all terminals with intersecting 10-hop `G7_neg`!). Also `BM` omits `transv`/`fin_dp`/`no_triple` on `G7_neg` (minor, recoverable by genPos). To close `3A-4`+`3A-5` cleanly without editing frozen `Step3_Sub1Reduction4D.lean`, carry an explicit `dec'`/`isPlus'_eq` hypothesis in `Sub1E`'s lemma (mirroring `Sub3L17_4Thin4D`'s `hOpenCapsB` pattern) and wire directly in the final `3A` closer.
  2. Minor note on `3A-2`: `P1BStep3PrecontractedCaps` (`L64–L90`) omits the height-1 contraction duals from `3A-1` (recoverable since `3A-2` still receives `C1` and `S0` in scope).
