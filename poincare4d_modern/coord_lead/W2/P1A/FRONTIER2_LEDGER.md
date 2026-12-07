# Frontier #2 Active `R3` (`Part2A`) Ledger & Seam Obstruction Audit (`4 → 3`)

**Last Updated:** 2026-12-07 09:52 (GMT+8) — **Amendment A1 (`SwarmV5FinalM2_A1`) APPROVED & FROZEN by Claude Lead (`01:49Z`, 68/68 cumulative PASS!)** per `CLAUDE_LEAD_MSG_08.md`.  
**Active Status & 4 Mandatory Record Corrections (`CLAUDE_LEAD_MSG_08.md` §2):**
1. **Hash Mismatch Record (Historical):** `SwarmV5FinalM3_02_SeamGapWitness4D.lean` request listed `b5e9a578…` (disk gated: `92fd7ea5…`); `SwarmV5FinalM2_03B_Stage1Push4D.lean` request listed `f5ea8626…` / `52,698` (modified `09:31:12` during submission; disk gated: `f106ff83…` / `52,691`). Going forward, every submission runs `shasum -a 256` AFTER the final edit and rebuild, never on a file with an active writer.
2. **M2 Existential Form Only:** **M2 在 A1 上以存在形式无条件成立（带 `SwarmV5FinalM1ThreeClear` 的那一对 `fb pre`）** via Claude-gated `swarmV5Final_exists_base_m1_and_m2_A1` (`60,706`, UNCONDITIONAL). Universal `SwarmV5FinalM2Hyp_A1` (`∀ fb pre`) is **NOT** proved and is **NOT** needed.
3. **`#67` Theorems Are Conditional:** `swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit` (`52,534`), `swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced` (`52,537`), and `swarmV5Final_m3_piped_punctured_sphere_no_involution` (`52,760`) are **conditional theorems** with unproved geometric premises (`hbal`, `huniq`, `hspec`, `hodd`) — they do NOT prove `IsEmpty (SwarmV5FinalM2 fb pre)` or refute `SwarmV5FinalM2Hyp`. Only `swarmV5Final_reflect_vs_local_sign` (`36,272`) is unconditional; "non-applicability on A1" is a reading conclusion without a separate compiled theorem.
4. **M3 Skeletons Are Reductions Only:** `swarmV5FinalM3_A1_of_sublemmas` (`52,259`) and `swarmV5FinalM3_A1_of_thinned` (`52,235`) are **reductions**; `SwarmV5FinalM3SublemmasHyp_A1` and `SwarmV5FinalM3ThinnedHyp_A1` remain unproved. M3 now targets weaker witness-form **`SwarmV5FinalM3WitnessHyp_A1`** (`SwarmV5FinalA1Witness_01_Target4D.lean`).  
**Superseded / Refuted Specs (DO NOT target):**
- **v1 (`SwarmV5M1M4Spec4D.lean`)** — **已被取代 (Superseded)** (msg 04 type defect).
- **R2 (`SwarmV5M1M4Spec4D_R2.lean`)** — **已被取代 (Superseded)** (formally refuted by Claude-gated `swarmW13_r2_band_obstruction_off_diag` / `_diag`, `visited=51,859`).
- **R3 (`Part2A_LocalPatchTransportAndR2Audit4D.lean`)** — **M1 已被正式反驳 (Refuted on M1 by Claude-gated `61,635` `¬ SwarmW13M1PreHyp`, `54,221` `IsEmpty SwarmW13M1PreSymFamily`)**; ALL theorems quantifying over `pre : SwarmW13M1PreSymFamily base` or assuming `SwarmW13M1PreHyp` are **VACUOUS on every nonempty `κ` and DO NOT COUNT AS CLOSED**!
- **`SwarmW14FineStage3Bundle`** — **已废弃 (Dropped as competing base)**; only `#50`'s 4 base-independent diffeo lemmas in `01B1_CleanWOffGdp4D.lean` are reused for M2.

---

## 1. Exact `(a)` vs `(b)` Verdict on the 4 Base-Only Fields in `SwarmW13M1PreSymFamily` (`CLAUDE_LEAD_MSG_05.md` §2)

Mechanical rule obeyed: *a field mentioning only earlier-stage objects (`base`) must either be proved as a standalone lemma from `base` `(a)` or moved into the base structure `(b)`*.

| Field in `R3` `SwarmW13M1PreSymFamily base` | Verdict | Exact Code-Verified Evidence & Cost |
| :--- | :-: | :--- |
| **`W_small_fine`** (`HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3) (Set.range (W k).framing)`) | **`(b)`** | **ZERO input-radius change to `A` needed!** Cannot be derived from `base.B.S3.S.whitney_small` (which already weakened the radius to `stage4PieceRadius_A3 η_fill`). **HOWEVER**, `SwarmWhitney04H2_CleanCrossWhitney4D.lean:1945–1957` constructs `Ψ'` inside `W.small` (`p1aPreparedDiscWhitneyRadius x = chainControlRadius (p1aFineStage3Radius x) 3`) star-unioned with `A.F l ∪ A.G l` (`p1aPreparedCassonRadius x`). That 3-hop star union ALREADY satisfies `HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))`, and `p1aFineStage3Radius_le_pipe` (`BKKPR15_16Stage4FineScaleReduction4D.lean:48–50`) gives `p1aFineStage3Radius δ ≤ chainControlRadius (chainControlRadius δ 3) 5 ≤ chainControlRadius δ 3`! Tightening `swarmW04E_small_of_range` / `hsmall` exposes `W_small_fine` directly on the same `A` (~10–20 lines, NOT an hour-long rebuild of `A`!). |
| **`W_self_band_clear`** (`x ≠ y → W.core x = W.core y → ‖x‖ < bandStart ∧ ‖y‖ < bandStart`) | **`(b)`** | `base.B.S3.band_regular_injective` requires `p.2 ≠ 0 ∨ q.2 ≠ 0` (omits core-core `p.2 = q.2 = 0`), and `base.Q` exports `hWd_band` without exporting local `hCore_eq_collar`. Already proved verbatim during construction in `Part6A1_QNFAndSymScale4D.lean:975–1019` (`hCore_eq_collar` + `hdo`); 10-line expose onto base! |
| **`W_outer_clear`** (`k ≠ l → Disjoint (W k.core '' {bandStart ≤ ‖x‖}) (range (W l).framing)`) | **`(b)`** | `base.B.S3.band_foreign_clear` is against `outerCollar l`, not `range (W l).framing`. Already holds from `hDmid_disj` (`SwarmWhitney04H2_CleanCrossWhitney4D.lean:2062–2064`) / `setup.hFor_disj` during construction; 10-line expose onto base! |
| **`U_cap_avoid_whitney_band`** (`Disjoint (range U.cap.core) (W l.framing '' {bandStart ≤ ‖p.1‖})`) | **`(b)`** | `SwarmW12UncondMeridianTubing` (`CapsAndClause64D`) only excluded `⋃ l, range (W l).core` and `outerCollar`, not the `7/16 ≤ ‖p.1‖` framing band. **ALREADY PROVED & COMPILED** in `#20 v4`'s `Part6A3_UnifiedFourTubing4D.lean:981,1491,2345` by adding `⋃ l, (W l).framing '' {7/16 ≤ ‖p.1‖}` to `Z_av`! |

---

## 2. Newly Discovered Formal Obstructions on `R3` (`Part2A`) — Collected Before Any Single Final Merge!

Per `CLAUDE_LEAD_MSG_05.md` §1 & §3: **DO NOT emit R4 piecemeal!** Collect ALL compiled obstruction theorems AND the full M3 skeleton missing-field checklist (`#65` + `#61 v2`), then merge ONCE with `#48` before M2 completes!

1. **R3 M2 Own-Body Rigidity Obstruction (`#64`, COMPILED & LOCALLY GATED `06:51`, SUBMITTED TO CLAUDE `06:54`)**:
   - File: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5M2Push_01_ObstructionAndHelpers.lean` (`sha256=d53ab4577cd273dd...`).
   - `Poincare4DModern.Core.swarmV5M2_own_body_transversality_obstruction` (**LOCAL GATE PASS `51,869`**): `base.B.S3.pkg.q l ∈ interior thickening_l`, so `hW'_q_ev` + `hW'_own_bodyPunc` + connectedness forces `W' l = W₀ l` identically on a nonempty open ball around `x_q l`; any non-transverse hit of `base.U`'s cap against `W₀ l` inside that ball gives **`IsEmpty (SwarmW13M2PushedWhitney base pre)`**!
   - `Poincare4DModern.Core.swarmV5M2_U_cap_foreign_avoid_body` (**LOCAL GATE PASS `51,793`**): proves `k ≠ l` is ALREADY cleared by `base.U`, isolating diagonal `k = l` (`SwarmV5M2OwnBodyClear base`, already proved at `CapsAndClause64D.lean:1385–1389`!) as a 1-line **`(b)`** base exposure!
2. **R3 M1 4D Topological Impossibility (`#20 v5` `Part6B_M1SeamAuditAndObstruction4D.lean` — COMPILED & 2/2 LOCALLY GATED `07:30`, SUBMITTED TO CLAUDE `07:31`!)**:
   - File: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney09C_Part6B_M1SeamAuditAndObstruction4D.lean` (`sha256=f692e401daf544a5...`, 1,990L, strictly `[propext, Classical.choice, Quot.sound]`).
   - **`Poincare4DModern.Core.swarmW09C_isEmpty_m1PreSymFamily_of_nonempty`** (**LOCAL GATE PASS `54,221`**) and **`Poincare4DModern.Core.swarmW09C_not_swarmW13M1PreHyp : ¬ SwarmW13M1PreHyp`** (**LOCAL GATE PASS `61,635`**) prove via 4D Piola-identity / Stokes degree that `env_avoid_whitney_band` + unguarded `x_sym_unique_chart` on the closed 2-sphere `symCore 0 ⊂ ball 0 (7/4)` is topologically impossible (`±1 ≠ 0`).
   - **Exact Remedy (Already Proved in `Part6A3.model_whitney_hits` & Compatible with `#48` `Part2B1`)**: guard `x_sym_unique_chart` by `1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1`!
   - **Authorizes `#66` (`SwarmV5BaseR3_*`, RUNNING NOW)**: builds ONE single consolidated final spec (`SwarmV5FinalBase` + unconditional `swarmV5Final_exists_base_and_m1` discharging BASE & M1 from `04H2` + `Part6A3` → `SwarmV5FinalM2Hyp → SwarmV5FinalM3Hyp → P1AWhitneyCompletionHyp_v5_canon`)!
3. **R3 M3 Top-Down Skeleton & Missing-Field Audit (`#61 v2` `03A_M3Skeleton4D.lean` — COMPILED & 3/3 LOCALLY GATED `07:04`, SUBMITTED TO CLAUDE `07:05`! `#65` cross-checking in parallel!)**:
   - File: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5Seal_03A_M3Skeleton4D.lean` (`sha256=7663b4d29ee3bcf8...`, 895L, 0 warnings).
   - `swarmV5Seal_part2A_m1_band_obstruction` (**LOCAL GATE PASS `51,825`**): formally proves `IsEmpty (SwarmW13M1PreSymFamily base)` when `base.U` meets a protected Whitney outer band!
   - Audits all 26 fields of `SwarmV5TubedCapsPackage m2.S3'`, isolating exact minimal extra seams: `SwarmV5SealM3PreSeam` (8 M1-side fields: double-3-hop scale headroom `swarmV5Seal_p1aFineStage3_le_chain3_chain3`, 4-family mutual transversality/interior hits, `U_g_disj_charts`) + `SwarmV5SealM3M2Seam` (8 M2-side fields: `hW'_env_small_fine`, `W'_avoid_U_segs`, `cap_avoid_W'_dp`, `hε_sym_le`, `W'_avoid_U_M_par_hits`, `sym_model_disj_own_caps`, `hW'_band_self_avoid`, `hW'_bodyDisc_eq`).
   - `swarmV5Seal_part6A3_supplies_preSeam` (**LOCAL GATE PASS `52,024`**): machine-checked proof that `#20 v4`'s ALREADY-COMPILED `Part6A3_UnifiedFourTubing4D.olean` directly supplies ALL 8 fields of `SwarmV5SealM3PreSeam`!
   - `swarmV5Seal_m4_p1aWhitneyCompletionHyp_v5_canon_of_audited` (**LOCAL GATE PASS `52,546`**): wires `SwarmV5SealM1/M2/M3AuditedHyp → P1AWhitneyCompletionHyp_v5_canon` *(honest caveat: `SwarmV5SealM1AuditedHyp` still references `SwarmW13M1PreSymFamily`, so it awaits `#20 v5`'s `Part6B` `x_sym_unique_chart` cap-cutout fix before the single consolidated final spec merge!)*. `#61 v2` has already advanced to `03B1_M3StabilityAndRibbon4D.lean`.

---

## 3. Active Milestone Table — Honest Vacuity Status (`CLAUDE_LEAD_MSG_06.md` §1–§2)

*(STRICT RULE: Every future milestone submitted to `CLAUDE_GATE_REQUESTS.md` MUST cite the gated theorem proving its hypotheses are nonempty!)*

| Row | Declaration (`Poincare4DModern.Core.*`) | Base | Claude Gate Status (Honest) | Owner / Current Status |
| :-: | :--- | :---: | :---: | :--- |
| **R3 M1** | `SwarmW13M1PreHyp` | `SwarmV5PreparedBase_R2` | **REFUTED — CLAUDE PASS (`61,635` `¬`, `54,221` `IsEmpty`)** | Refuted by `#20 v5` `Part6B`; replaced by `#66`'s guarded `SwarmV5FinalBase` + `SwarmV5FinalM1Pre`. |
| **R3 M2** | `SwarmW13M2Hyp_bodyClear` (`#48`, `#64`) | `(base, pre)` | **在已被反驳的接口上证出，命题空真，不计 (CLAUDE PASS `54,056` / `59,804`, VACUOUS on nonempty `κ` — NOT COUNTED!)** | Underlying construction lemmas (`Part1E`/`1F`/`2B1`/`2B2a`, `SwarmV5M2Push_02..03B`) must be adapted by `#48 v2` onto `#66`'s non-vacuous final M2 type! |
| **R3 M3** | `SwarmW13M3Hyp` | `(base, pre, m2)` | **SKELETONS CLAUDE PASS (`52,207` / `52,546`); OPEN (R3 M4 vacuous)** | `#61 v2` (`03B1` 224 KB) to retarget immediately onto `#66`'s final M3 type upon freeze! |
| **FINAL BASE+M1** | **`swarmV5Final_exists_base_and_m1`** (`SwarmV5BaseR3_02`) | `(P, A)` | **CLAUDE GATE PASS (`59,704`, UNCONDITIONAL, 0 extra hyps)** | **`#66` DONE** — reused verbatim under frozen Amendment A1 (`sha256=98b5fe2f…`). |
| **FINAL M2 (A1 存在形式)** | **`swarmV5Final_exists_base_m1_and_m2_A1`** (`SwarmV5FinalA1_05`) | `(P, A)` | **CLAUDE GATE PASS (`60,706`, UNCONDITIONAL 存在形式)** | **M2 在 A1 上以存在形式无条件成立**（带 `SwarmV5FinalM1ThreeClear` 的那一对 `fb pre`）；全称 `SwarmV5FinalM2Hyp_A1` 未证且无需证明。 |
| **FINAL M3 (A1 见证/全称)** | **`SwarmV5FinalM3WitnessHyp_A1`** / `SwarmV5FinalM3Hyp_A1` | `(P, A)` / `(fb, pre, m2)` | **OPEN**（归约过闸：`swarmV5Final_m4_A1_of_M3` `61,104`、`…_of_M3sublemmas` `61,225`、`…_of_M3thinned` `61,201`、`swarmV5FinalM3_A1_of_sublemmas` `52,259`；均为归约，非已证） | 见证目标 `SwarmV5FinalA1Witness_01_Target4D.lean` 已编译过闸；`#68`（`04B2a`）+ `#70`（`06A`/`06B`）推进 M3，`#71` 进行 30 分钟 17 字段全称攻击审计。 |
