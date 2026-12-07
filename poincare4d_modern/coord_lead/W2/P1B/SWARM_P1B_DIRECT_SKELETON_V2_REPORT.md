Top theorem: `Poincare4DModern.Core.swarm_p1bDirectV2_hP1B_v3_of_steps123` (via `Poincare4DModern.Core.swarm_p1bDirectV2_prepared_of_steps123`) — Exact hypotheses (3): `Poincare4DModern.Core.P1BDirectV2Step1`, `Poincare4DModern.Core.P1BDirectV2Step2`, `Poincare4DModern.Core.P1BDirectV2Step3`.

# AGY #49 v3 — Repaired 3-Step Direct Pillar 1B Skeleton & Gap Ledger (`OAI_SwarmP1BDirect_SkeletonV2_4D`)

**Date:** 2026-12-07  
**Lane:** AGY #49 v3 — Repaired Direct Pillar 1B Skeleton incorporating all AGY #51 adversarial findings ([SWARM_P1B_DIRECT_ATTACK_REPORT.md](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/coord_lead/W2/P1B/SWARM_P1B_DIRECT_ATTACK_REPORT.md))  
**Status:** **REPAIRED, COMPILED, WARNING-FREE & 3/3 ROOT-GATED** (`552` lines `< 600`, `0` errors, `0` warnings, `0` `sorry`, `0` forbidden tokens, `0` edits to frozen/sibling files). Only **3** open Phase-C builder propositions remain (`P1BDirectV2Step1..3`); Step 4 is **proved unconditionally**.

**Exclusive Write Domain (`git diff --name-only` is empty):**
- [OAI_SwarmP1BDirect_SkeletonV2_4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_SkeletonV2_4D.lean) (`552` lines, `31,463` bytes, SHA-256 `e47109f038a70cd8297bbd938fce9e01e01351b1a736b5fac1de62636e1e253f`)
- [SWARM_P1B_DIRECT_SKELETON_V2_REPORT.md](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/coord_lead/W2/P1B/SWARM_P1B_DIRECT_SKELETON_V2_REPORT.md) (this Gap Ledger)

---

## 1. Exact Resolution of All AGY #51 Adversarial Findings

| AGY #51 Finding | Severity | Exact Repair Implemented in `OAI_SwarmP1BDirect_SkeletonV2_4D.lean` |
| :--- | :---: | :--- |
| **Finding 3A** — BKKPR Prop. 18.1 (`n = 1`) off-by-one at 4 surface stages (`F^1_+` height `2 → 1`) | **BLOCKING** | **Repair Option I:** Upgraded Stage 1 to height `5` (`P1BDirectHeight5GropeFamily`, `SmoothModelGrope4D (OG.b_W k) 5`), body pattern to `p1bSixLevelBodyPattern` (`5` `.uncapped` + `1` `.partiallyCapped`), and tower pattern to `p1bSevenLevelPattern` (`p1bSixLevelBodyPattern ++ [.partiallyCapped]`). Deleting `G_1` now leaves **4** surface stages (`G_2..G_5`), so `F^1_+` has height `3 → 2` verbatim inside `C1` (`≤ 64` hops `< 99`). `gropeHeightRaisingRadius δ_out` retains `> 1.6 × 10^{12}` headroom for `2 → 7 → 5` (`attack4_gropeHeightRaisingRadius_exact_collapse`), and `p1bDirect_fourLevel_of_extended (ps := [.uncapped, .uncapped, .uncapped])` reduces 7-level towers to frozen 4-level `OAIInwardTowerChart M`. |
| **Finding 3C** — Step 2→3 seam drops all `D.Q.dual` clearance fields | **BLOCKING** | **Repair Option II:** Exported all four `D.Q.dual` clearance fields on `P1BDirectOneStoreyCappedTowerV2`: `T6_dual_foreign_clear`, `T6_dual_collar_clear`, `T6_dual_outside_patch_clear`, and `T6_dual_higher_clear`. Step 3 builders now have BOTH 100% intrinsic BKKPR Prop. 18.1 (`≤ 64` hops) AND direct `G_2`-splitting via `D.Q.dual` (`≤ 21` hops), both strictly inside `attack3_p1bEps1_chain_budget` (`≤ 99` hops of `p1bEps1 ε`). |
| **Attack 2** — OAI `Tower.Admissible` / `HasLevels` admits genus-0 stages (`attack2_exists_genusZero_admissible_tower`) | **EDGE CASE** | Defined `AllUncappedNonempty : Tower → Prop` (requiring `Nonempty r.surface.sites.sites` on every `.uncapped` stage while permitting empty `.partiallyCapped` Stage 6 when a Stage-5 cap is embedded, plus helper `AllUncappedNonempty.outlet_nonempty`) and added `uncapped_nonempty : AllUncappedNonempty tower` to `P1BDirectRerootedSixLevel` (automatic from `SmoothModelSurfaceStage4D.genus_pos : 1 ≤ genus`). |
| **Attack 1** — `P1BDirectStep4` already proved unconditionally | **REDUCTION** | Imported [OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean) directly and proved **`p1bDirectV2_step4_proved`** from `attack1_graft_chart_any_nonempty_pattern`, completely eliminating Step 4 as an open residual. |

---

## 2. Strict 3-Step Gap Ledger (Ready for Phase-C Builder Fan-Out)

| # | Open Proposition | Input → Output Types | Exact Scale & Geometry Contract | Discharged? |
| :-: | :--- | :--- | :--- | :---: |
| **1** | **`P1BDirectV2Step1`** | `D : P1BDirectPreparedData ε P OG` → `Nonempty (P1BDirectHeight5GropeFamily D)` | Controlled height raising `2 → 7` (BKKPR Prop. 17.3 / Lemmas 17.4–17.5, building copies inside `OG.obstacleWExtᶜ \ Z_dual` so all three `dual_*_clear` fields hold) + 2-color Even/Odd `r`-shell contraction `7 → 5` (FQ §2.3 & §2.10, BKKPR Lemma 17.7) into pairwise-disjoint `p1bDeltaOut ε`-controlled rooms `U k ⊆ OG.obstacleWExtᶜ` (`> 1.6 × 10^{12}` headroom below `δ_out`) with mutually disjoint, generic, triple-free, balanced Stage-5 caps. | **OPEN** (Phase-C Lane 1) |
| **2** | **`P1BDirectV2Step2`** | `(D, H5 : P1BDirectHeight5GropeFamily D)` → `Nonempty (P1BDirectOneStoreyCappedTowerV2 D H5)` | Per-index 6-level OAI body realization `T6 k` (`p1bSixLevelBodyPattern` + `AllUncappedNonempty` + all four `T6_dual_*_clear` fields) + `p1bEps1 ε`-controlled, body-clear, obstacle-clear, balanced Level-7 tower caps `cap7 k t` via **`OG.one_connected_compl_eta`** (`3`-hop `< p1bEtaFill ε` budget verified by `attack4_step2_three_hop_in_eps1`) and BKKPR Remark 17.10 framing/tubing into `D.Q.dual` (mutual intersections among `cap7` permitted). | **OPEN** (Phase-C Lane 2) |
| **3** | **`P1BDirectV2Step3`** | `(D, H5, C1 : P1BDirectOneStoreyCappedTowerV2 D H5)` → `Nonempty (P1BDirectSeparatedSevenLevelPreData D H5)` | Controlled Level-7 tower-cap separation into updated positive-genus 6-level bodies `T6' k` (allowing Level-6 `(-)`-side grope caps to update inside `H5.U k`) + globally pairwise-disjoint balanced Level-7 outlet disks `F7 k t` inside locally finite `p1bEpsInt ε`-controlled seam-relative rooms `Ω k` — realizable EITHER intrinsically via verbatim BKKPR Prop. 18.1 (`F^1_+` height `3 → 2`, `≤ 64` hops) OR via `D.Q.dual` `G_2`-splitting (`≤ 21` hops), both strictly inside `attack3_p1bEps1_chain_budget` (`≤ 99` hops). | **OPEN** (Phase-C Lane 3) |
| **—** | **`p1bDirectV2_step4_proved`** | `P1BDirectSixLevelLocalPrep` + `U_room` → `∃ C7 : OAIInwardTowerChartWithLevels M p1bSevenLevelPattern, ...` | Per-index Level-7 resolution (`swarm_level4_resolve_outlet`) + pattern-polymorphic smooth chart grafting (`attack1_graft_chart_any_nonempty_pattern`) + inward collar neighborhood (`swarm_inward_neighborhood_avoiding`). | **PROVED** (`0 sorry`) |
| **—** | **`swarm_p1bDirectV2_prepared_of_steps123` / `swarm_p1bDirectV2_hP1B_v3_of_steps123`** | `(P1BDirectV2Step1, P1BDirectV2Step2, P1BDirectV2Step3)` → literal frozen `P1BPreparedGeometricTowerAssemblyV3` / `hP1B_v3` | Room separation (`swarm_level4_separate_rooms`) + `p1bDirectV2_step4_proved` + unconditional 7-level → 4-level reduction (`p1bDirect_fourLevel_of_extended (ps := [.uncapped, .uncapped, .uncapped])`) + frozen `hP1B_v3_of_preparedGeometricTowerAssembly`. | **PROVED** (`0 sorry`) |

---

## 3. Build, Hygiene & Rooted Kernel Gate Ledger

- **Build Command:** `zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_SkeletonV2_4D.lean` → `exit=0`, `0` errors, `0` warnings.
- **Source Metrics:** [OAI_SwarmP1BDirect_SkeletonV2_4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_SkeletonV2_4D.lean) — `552` lines (`< 600`), `31,463` bytes, SHA-256 `e47109f038a70cd8297bbd938fce9e01e01351b1a736b5fac1de62636e1e253f`.
- **Hygiene Scan (comment-stripped source):** `sorry`: `0`, `admit`: `0`, `axiom`: `0`, `unsafe`: `0`, `partial def`: `0`, `implemented_by`: `0`, `native_decide`: `0`, `instance`: `0`, `OAI_SwarmTower_BodyStages4D`: `0`. `git diff --name-only` is empty (zero edits to `OAI_SwarmP1BDirect_Skeleton4D.lean`, `OAI_SwarmP1BDirect_Attack_Findings4D.lean`, `Accept/*`, `Close*`, `sources/`, or any frozen file).
- **Rooted Kernel Gates (`GATE_SCRATCH=/tmp/gate_p1bdirect_skel_v2 coord_lead/tools/gate_file.sh ... Poincare4DModern/Accept/.direct`, 3/3 PASS):**

| # | Root Theorem (`Poincare4DModern.Core.*`) | Visited Decls | Axioms | `sorryAx_reached` | `unknown` / `unsafe_or_partial` | Exit |
| ---: | :--- | ---: | :--- | :---: | :---: | :---: |
| 1 | `p1bDirectV2_step4_proved` | `56,075` | `[Classical.choice, propext, Quot.sound]` | `false` | `0 []` / `0 []` | `0` |
| 2 | `swarm_p1bDirectV2_prepared_of_steps123` | `62,014` | `[Classical.choice, propext, Quot.sound]` | `false` | `0 []` / `0 []` | `0` |
| 3 | `swarm_p1bDirectV2_hP1B_v3_of_steps123` | `81,907` | `[Classical.choice, propext, Quot.sound]` | `false` | `0 []` / `0 []` | `0` |
