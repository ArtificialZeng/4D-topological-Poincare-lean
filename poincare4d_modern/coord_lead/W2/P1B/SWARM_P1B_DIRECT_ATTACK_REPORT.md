Overall Verdict: **BLOCKED — REPAIRS REQUIRED BEFORE FAN-OUT** | Per-Step Verdicts: `P1BDirectStep1`: **SURVIVED** | `P1BDirectStep2`: **DEFECTIVE (Interface Gap at Step 2→3 Seam)** | `P1BDirectStep3`: **DEFECTIVE (BKKPR Prop. 18.1 Off-by-One Height Mismatch & Naive FQ 3.6.1 Scale Overflow)** | `P1BDirectStep4`: **SURVIVED (PROVED UNCONDITIONALLY, 0 `sorry`)** | `swarm_p1bDirect_prepared_of_skeleton`: **SURVIVED**.

# AGY #51 — Dedicated Adversarial Attack Report on `OAI_SwarmP1BDirect_Skeleton4D.lean`

**Date:** 2026-12-07  
**Lane:** AGY #51 — Phase-B Dedicated Adversarial Attacker  
**Target Under Attack:** [OAI_SwarmP1BDirect_Skeleton4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean) & [SWARM_P1B_DIRECT_SKELETON_REPORT.md](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/coord_lead/W2/P1B/SWARM_P1B_DIRECT_SKELETON_REPORT.md)  
**Machine-Checked Verification Module:** [OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean) (`867` lines, `0` errors, `0` warnings, `0` `sorry`, `4/4` rooted kernel gates PASS; SHA-256 `73e33e155fa92aa269fb8b6fd4aad0dbe5ab9a2072c0f6a4b2a00b613b7f5a6f`).

---

## Executive Summary & Per-Step Verdict Table

| Proposition | Verdict | Formal / Mathematical Status | Blocking Reason / Action Required |
| :--- | :---: | :--- | :--- |
| **`P1BDirectStep1`** | **SURVIVED** | Mathematically sound, non-vacuous (`1 ≤ genus`), non-spin safe, `> 1.6 × 10^{12}` scale headroom below `δ_out`. | None (minor builder note: construct transverse copies in `N₀ k \ (foreignBodies ∪ Z_dual)` rather than trusting `D.Ncopy k` to avoid `Q.dual`). |
| **`P1BDirectStep2`** | **DEFECTIVE** | Standalone proposition is mathematically true (`3`-hop `η_fill` fits inside `p1bEps1`; non-spin framing works via BKKPR Remark 17.10), **but its output `P1BDirectOneStoreyCappedTower` has a Step 2→3 seam defect**. | Drops all `D.Q.dual` transversality/clearance fields on `C1.T5` AND stops at **4 surface stages** (triggering the BKKPR Prop. 18.1 off-by-one in Step 3). Patch via **Repair Option I** (recommended: height 5 / 6-level body) or **Repair Option II** (retain `D.Q.dual` on `C1.T5`). |
| **`P1BDirectStep3`** | **DEFECTIVE** | **Not `False`** (rescuable via extra pre-raising `G_3^- ∪ G_4^- ∪ G_5^-` `2 → 3` inside `H4.U k` + our proved `99`-hop `p1bEps1` budget), **but the skeleton/report's claimed proof (verbatim intrinsic BKKPR Prop. 18.1 at 4 surface stages) is MATHEMATICALLY FALSE**, naive FQ Prop. 3.6.1 violates `Ω_small` (`> 1000× > 144×`), and `C1.T5` admits genus-0 stages. | **BLOCKING before fan-out.** Apply **Repair Option I** (upgrade to 5 surface stages → 7-level tower, so BKKPR Prop. 18.1 works verbatim & intrinsically without pre-raising) OR **Repair Option II** (add `D.Q.dual` fields to `C1` so Step 3 splits `G_2` directly in `≤ 21` hops). |
| **`P1BDirectStep4`** | **SURVIVED (PROVED)** | **ALREADY PROVED UNCONDITIONALLY (0 `sorry`, rooted-gated!)** as `attack1_p1bDirectStep4_proved : P1BDirectStep4` in `OAI_SwarmP1BDirect_Attack_Findings4D.lean`. | **NO Phase-C builder lane needed for Step 4!** Also generalizes immediately to 7-level Repair Option I via `attack1_graft_chart_any_nonempty_pattern`. |
| **`swarm_p1bDirect_prepared_of_skeleton` & `p1bDirect_fourLevel_of_extended`** | **SURVIVED** | Zero cheats, exact match to frozen `P1BPreparedGeometricTowerAssemblyV3` and `hP1B_v3`; `p1bDirect_fourLevel_of_extended` ALREADY handles 7-level towers (`attack3_sevenLevel_reduces_to_fourLevel`). | None. Combined with `attack1_p1bDirectStep4_proved`, frozen `hP1B_v3` already reduces to Steps 1..3 alone (`attack3_hP1B_v3_of_steps123`). |

---

## Detailed Findings Across All 8 Mandatory Attack Vectors

### Attack 1 — `P1BDirectStep4` Missing Fields & `SwarmLevel4OutletDisk` Audit (**SURVIVED — PROVED**)
- **Audit of [OAI_SwarmP1BDirect_Skeleton4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean#L630-L672) vs. [OAI_SwarmP1B_Level4Separation4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1B_Level4Separation4D.lean#L53-L74), [OAI_SwarmTower_RouteB4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmTower_RouteB4D.lean#L78-L176), and [OAI_SwarmTower_SeamRelativeAssembly4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmTower_SeamRelativeAssembly4D.lean#L20-L83):**
  1. `D_diffeo`, `D_germ`, `model_open`, and `model_disk` are **NOT** dropped: all four are bundled inside `SwarmLevel4OutletDisk` (`OAI_SwarmP1B_Level4Separation4D.lean:70-73`) and supplied by `T5.F t`.
  2. `openV`, `chart`, `image_sub`, `openA`, `collar_sub`, `disk_core`, `δ`, `ε` are unnecessary on `P1BDirectFiveLevelLocalPrep`: `W₀` shrinks to `T5.W₀ ∩ T5.Φ ⁻¹' U_room`, `δ = ε = 1`, and `swarm_level4_resolve_outlet` (`OAI_SwarmP1B_Level4Separation4D.lean:103-120`) requires only `range (F t).disc.disc.core ⊆ U_room` and `disk_interior`, automatically shrinking the normal framing inside `U_room` and `V_t t`.
  3. `SwarmLevel4OutletDisk` (`OAI_SwarmP1B_Level4Separation4D.lean:58-73`) guarantees `SmoothCap4D`, `dp_open`, `transverse`, `no_triple`, `balanced`, and `collar` germ matching `Φ ∘ g.chart`.
  4. `Tower.depth_graft` (`vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/StackTowers.lean:169-176`) and `Tower.DisjointExtensions.admissible_graft` (`StackTowers.lean:112-136`) are completely pattern-polymorphic.
- **Machine-Checked Outcome:** We proved **`attack1_graft_chart_any_nonempty_pattern`** and **`attack1_p1bDirectStep4_proved : P1BDirectStep4`** unconditionally (`0` `sorry`, rooted-gated, `56,076` visited decls) in [OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean#L54-L491). `P1BDirectStep4` is **completely discharged**.

---

### Attack 2 — Vendored OAI `Tower.Admissible` & `HasLevels` Vacuity / Genus-0 Audit (**EDGE CASE FOUND — DOCUMENTED**)
- **Exact Vendored OAI Inspection:**
  - `HandleSites.empty` ([PuncturedSurface.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/PuncturedSurface.lean#L38)) has `sites = ∅` (genus 0).
  - `TowerStage.nonempty_towerStage` ([ResolvedStage.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/ResolvedStage.lean#L44-L48)) explicitly constructs a genus-0 `TowerStage m` (`sites = ∅`) for both `.uncapped` and `.partiallyCapped`.
  - `Tower.HasLevels` ([Towers.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/Towers.lean#L41-L43)) quantifies `∀ i : r.Outlet, HasLevels (h i) k`, which holds **vacuously** when `r.surface.sites.sites = ∅`.
- **Machine-Checked Witness:** **`attack2_exists_genusZero_admissible_tower`** ([OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean#L502-L518)) constructs an admissible `T : Tower` with `T.HasLevels (m :: rest)` and `IsEmpty T.Terminal` for every nonempty pattern (including `p1bFiveLevelPattern`, `p1bSixLevelPattern`, and `Tower.cappingPattern`).
- **Impact per Step:**
  - `P1BDirectStep1`: **Immune** — `SmoothModelSurfaceStage4D.genus_pos : 1 ≤ toThickened.genus` ([TwoScaleProp16Interface4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/TwoScaleProp16Interface4D.lean#L549)) forbids genus 0 at every stage.
  - `P1BDirectStep2`: **Not cheatable** — a genus-0 Stage-1 `T5.tower` would be a smooth embedded disk bounding `OG.b_W k` in `H4.U k ⊆ M \ OG.obstacleWExt`, which does not exist in general smooth 4-manifolds. (Genus 0 at Stage 5 when a Stage-4 cap happens to be embedded is legitimate.)
  - `P1BDirectStep3`: **Real edge case for builders** — an arbitrary valid `C1 : P1BDirectOneStoreyCappedTower D H4` may have genus `0` at any stage `1..5` (making `Terminal` empty on that branch). Builders MUST handle the empty-outlet / embedded-disk branch cleanly (where the branch is already an embedded disk or already has no terminal caps to separate) rather than assuming `Nonempty r.surface.sites.sites`.
  - `p1bDirect_fourLevel_of_extended` & `P1BDirectStep4`: **Fully sound** on both genus `0` and positive genus (`ExtendStage.lean:181-208` and `StackTowers.lean:169-176` handle empty `r.Outlet` cleanly).

---

### Attack 3 — `P1BDirectStep3` BKKPR Ch. 18 Height Count, `T5' ⊆ H4.U k`, Adversarial `C1`, & Non-Spin Framing Parity (**DEFECTIVE — BLOCKING**)

#### Finding 3A (CRITICAL): BKKPR Prop. 18.1 (`n = 1`) Off-By-One Stage-Count Error at 4 Surface Stages
- **Skeleton / Report Claim:** [OAI_SwarmP1BDirect_Skeleton4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean#L27-L32) and [SWARM_P1B_DIRECT_SKELETON_REPORT.md](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/coord_lead/W2/P1B/SWARM_P1B_DIRECT_SKELETON_REPORT.md#L26) (and Stress-Test rows `Step 3 (a),(c)` at lines 87, 89) state that because `C1.T5` has **4 `.uncapped` surface stages**, BKKPR Prop. 18.1 applies **verbatim and 100% intrinsically inside `C1`** with Stage-2 transverse gropes `F^1_+` of height `3 → 2`.
- **Direct Verification Against Local `../sources/` PDFs:**
  - **BKKPR `Definition 12.6(3–4)`** (`../sources/The+Disc+Embedding+Theorem+(Stefan+Behrens,+Boldizsar+Kalmar+etc.).pdf`, PDF p. 272 / book p. 253): A 1-storey capped tower `T^c_1` with **4 surface stages** has stages `G_1, G_2, G_3, G_4` (surface), `G_5` (disc stage = 1st-storey grope caps, so `i_1 = 5`), and `G_6` (tower caps).
  - **BKKPR `Lemma 18.4(1)`** (PDF p. 276 / book p. 257): Applied to a 1-storey tower with disc stage at `i_1`, `E^1_-` (built from two parallel copies of `G^+_2 ∪ ··· ∪ G^+_{i_1}` + annuli) has height **`i_1 - 2`**.
  - **BKKPR `Proposition 18.1` proof** (PDF p. 279 / book p. 260):
    1. First constructs transverse spheres `{S_i}` to `G_2` via Lemma 18.4(2) and deletes `ν(G_1)`, leaving `T'_1 = G_2 ∪ G_3 ∪ G_4 ∪ G_5 ∪ G_6` with **only 3 surface stages** (`i'_1 = i_1 - 1 = 4`).
    2. Applies Lemma 18.4(1) to **`T'_1`** to build `F^1_+` transverse to Stage 2 of `T'_1` (`= G^+_3`) from two parallel copies of `G^-_3 ∪ G^-_4 ∪ G^-_5` + annuli. Its stages are: Stage 1 (doubled `G^-_3` + annulus), Stage 2 (doubled `G^-_4`), Caps (doubled `G^-_5`) — **height `i'_1 - 2 = 2`** (NOT `3`!).
    3. Contracts the top stage of `F^1_+` (doubled `G^-_4`) and pushes `G^-_5` off the contraction. **After this contraction, `F^1_+` has height `2 - 1 = 1`** (a height-1 capped surface `G^c(1)`!).
    4. Yet BKKPR PDF p. 279 erroneously states: *"By construction, the height of `F^n_+` is `i_n - n - 2`, which is at least two by hypothesis. Use grope height raising or contraction to arrange for `F^n_+` to have height `m + 1`."* For `n = 1, i_1 = 5`, BKKPR forgot to subtract `1` for deleting `G_1`: the true height after contraction is `i'_1 - n - 2 = i_1 - n - 3 = 1`, NOT `2`! (**Freedman–Quinn `Proposition 3.5.1`**, `../sources/FreedmanQuinn-TopologyOf4Manifolds-Reformatted2013.pdf`, PDF p. 64 / book p. 50, has the exact same omission: `A'` has 3 surface stages, `E^t_+` has height `2 → 1` after contracting its top stage, yet FQ then calls height raising on `E^t_+`.)
  - **Why Height `1` Breaks Verbatim Prop. 18.1:**
    - **BKKPR `Proposition 17.3` & `Lemmas 17.4–17.5`** (PDF pp. 260–261 / book pp. 241–242) strictly require height **`≥ 1.5`** (`a ≥ 1`). A height-`1` capped surface (`a = 0, b = 0`) **cannot** undergo grope height raising!
    - Applying **BKKPR `Lemma 18.2`** (PDF p. 274 / book p. 255) to height-`1` `F^1_+` can only produce height-`0` mutually disjoint immersed 2-spheres `{Σ^+}` (NOT height-`1` gropes!). Using height-`0` `{Σ^+}` separates `G_6^+`, **but then breaks Half 2**: building `E^2_-` via Lemma 18.4(2) using `G_6^+` gives caps parallel to `G_6^+`, and contracting `E^2_-` + pushing `G_6^+` off creates new intersections between distinct `G_6^+` disks attached to dual curves of `G_4^+`, destroying mutual disjointness of `G_6^+`!

#### Finding 3B (CRITICAL): Naive FQ Prop. 3.6.1 Blows Up `r`-Diameter Beyond `p1bEpsInt / p1bEps1 = 144`
- If a Step-3 builder tries to bypass Finding 3A by using **Freedman–Quinn `Proposition 3.6.1`** (PDF pp. 65–67 / book pp. 51–53), which does **not** delete `G_1` (splitting `G_2` directly so `E^t_+` has height `3`):
  - Unlike BKKPR's `F^1_+ ⊆ H4.U k` (`r`-diameter `< δ_out`), FQ's `E^t_+` uses tower caps `C1.cap6` and has `r`-diameter `~ 2 ε₁` (`ε₁ = p1bEps1 ε`), intersecting across `k ≠ l`.
  - Tubing into `E^t_+`, contracting `H^-` and pushing off `H^+` (`~18 ε₁`), running 1D `HalfLine` 2-color separation on `H^+` (`× 6 → ~108 ε₁`), building `E^t_-`, contracting `H^+` and pushing off (`~648 ε₁`), tubing `G_6^-` into `E^t_-`, and running 2-color separation on `H^-` blows up `r`-diameter by **`> 1000 × ε₁`**.
  - **Machine-Checked Refutation of Naive FQ 3.6.1 Budget:** **`attack3_const_ratio_144`** ([OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean#L636-L659)) proves that on constant `ε ≡ 1`, `p1bEpsInt (const 1) = 1 / 144` and `p1bEps1 (const 1) = 1 / 20736` — exact ratio **`144`**. Therefore naive FQ Prop. 3.6.1 **cannot** satisfy `P1BDirectSeparatedSixLevelPreData.Ω_small : HasControlDiameter r (p1bEpsInt ε)`.

#### Finding 3C (Interface Defect): `P1BDirectOneStoreyCappedTower` (`C1`) Drops All `D.Q.dual` Linkage
- Look at [OAI_SwarmP1BDirect_Skeleton4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean#L509-L582): neither `P1BDirectRerootedFiveLevel` nor `P1BDirectOneStoreyCappedTower` links `C1.T5` to `D.Q.dual` (nor to `H4.G4`).
- Therefore Step 3 **cannot** split `G_2` directly using `D.Q.dual` on an arbitrary `C1` (which would avoid deleting `G_1` and give `F^1_+` height `3 → 2` immediately in `≤ 21` hops of `ε₁`), even though Step 2 just built `T5` cleanly transverse to `D.Q.dual`!
- Meanwhile, `P1BDirectStep3` takes both `H4` and `_C1`, while `P1BDirectSeparatedSixLevelPreData D H4` does not depend on `_C1` — so a builder forced to bypass `_C1` would have to redo Step 2 inside Step 3.

#### Finding 3D (Honest Nuance): Why `P1BDirectStep3` Is `DEFECTIVE` (Not `DISPROVED`) — Rescue A & Verified Checks
- **`P1BDirectStep3` is mathematically true on the current type** via **Rescue A** (intrinsic pre-raising inside `C1`):
  1. Construct `{S_i(k)}` transverse to `G_2(k)` via Lemma 18.4(2) and contract all `{S_i(k)}` simultaneously, pushing `C1.cap6(l)` off. Because 1D ribbon arcs on 2D caps avoid 0D cap–cap intersections (FQ §2.3.1, PDF p. 42), simultaneous contraction has **zero cross-component cascade**: `{S_i(k)}` has radius `≤ 1 ε₁`, `cap6'(l)` has radius `≤ 3 ε₁` around `H4.U l`.
  2. **Pre-raise `G_3^-(k) ∪ G_4^-(k) ∪ G_5^-(k)` (height `2 ≥ 1.5`) from height `2 → 3`** via BKKPR Prop. 17.3 inside a thin neighborhood in `H4.U k` avoiding `G_1, G_2, G_3^+, G_4^+, G_5^+, {S_i}`, and all foreign `C1.cap6(l)` (closed by local finiteness + `C1.cap6_foreign_base`).
  3. Now `F^1_+(k)` (built from doubled `G_3^- ∪ G_4^- ∪ G_5'^- ∪ G_6'^-`) has height **`3` before contraction → `2` after contraction**, all inside `H4.U k` (`r`-diameter `< δ_out`)! Lemma 18.2 (`m = 1`) yields mutually disjoint height-`1` `{Σ^+(k)} ⊆ H4.U k` + spare height-`0` `{Σ^+_0(k)} ⊆ H4.U k`. Sequentially contracting `G_5'^-(k)` updates `G_5''^-(k)` **strictly inside `H4.U k`** (so `T5'.image_sub : Φ '' W ⊆ H4.U k` IS satisfied!).
  4. Half 1 pushes ALL intersections of `cap6'^+` (mutual AND self-intersections, preserving `e(ν) = 0` since `cap6'^+` is balanced!) down to `G_3^+` and tubes into distinct `{Σ^+}` → globally pairwise-disjoint height-`1` gropes `H^+(k)` of radius `≤ 6 ε₁`.
  5. New `G_6^-(k)` disks are built from intrinsic `π₁`-nullity of `G_3^- ∪ G_4^- ∪ G_5^-` inside `W'(k) := (C1.T5 k ∪ C1.cap6 k) \ ν(G_1(k))` (automatically avoiding ALL `G_1(l)` and `OG.obstacleWExt` by `C1.cap6_foreign_base`, `C1.cap6_open_disj_base`, `C1.cap6_disj_obs`!), framing-fixed on **non-spin `M`** via BKKPR Remark 17.10 boundary twisting around `G_5''^-(k)` + pushing down to `G_2(k)` + tubing into framed balanced `{S_i(k)}`, cleared from `H^+(m)` bodies via spare `{Σ^+_0(m)} ⊆ H4.U m`, and pushed off the contraction of `H^+(m)` (`1 → 0`) → `G_6^-(k)` has radius `≤ 13 ε₁`.
  6. `E^2_-(k)` (height `3`, built from `G_3^+..G_5^+` + grope-Whitney moves across `H^+(k)`, pairwise disjoint across `k ≠ l`, radius `≤ 6 ε₁`) is pushed off `H^+(k)`, yields mutually disjoint `{Σ^-(k)}` via Lemma 18.2 (`m = 0`), and Half 2 separates `G_6^-` with final radius `≤ 32 ε₁` (**diameter `≤ 64` hops of `ε₁`**).
  7. **Machine-Checked Budget Verification:** **`attack3_p1bEps1_chain_budget`** ([OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean#L604-L629)) proves that because `p1bEps1 ε` collapses to `p1bEpsT ε / 12` (`(1/144)`-Lipschitz!), ANY `k ≤ 99`-hop `< p1bEps1 ε`-chain fits strictly inside `p1bEpsInt ε` for arbitrary non-constant `ε` (`64 ≤ 99` passes!).
- **Other Sub-Checks on `C1`:**
  - `C1.cap6` mutual transversality: achievable by arbitrarily small `C^∞` interior perturbation (cores are `C^∞`, open interiors avoid closed bodies/obstacles, attaching circles are already disjoint, family is locally finite).
  - `T5'.image_sub : Φ '' W ⊆ H4.U k`: **PRESERVED** (all `G_5^-` modifications stay in an arbitrarily thin neighborhood of `G_3^- ∪ G_4^- ∪ G_5^-` inside `H4.U k`).
  - Non-spin framing parity: **SOLVED** (both `{S_i(k)}` and `{Σ^±}` are contractions of framed capped surfaces, hence `e(ν) = 0, selfInter = 0`; boundary twisting around `G_5''^-(k)` achieves arbitrary odd/even integer framing shifts).
  - `(C1.T5 k).collar` vs `(C1.T5 l).collar` disjointness: **AUTOMATIC** (proved formally in **`attack6_t5_baseCarrier_pairwise_disjoint`**).
- **Why Still `BLOCKED`:** Leaving the skeleton at 4 surface stages without `D.Q.dual` forces Step 3 builders to discover and formalize Rescue A's extra OAI-chart `2 → 3 → 2` pre-raising roundtrip AND contradicts the skeleton's own docstrings/report. Either **Repair Option I** or **Repair Option II** (exact Lean diffs below) removes this bottleneck completely before Phase C begins!

---

### Attack 4 — Infinite `OG.κ` Cross-Index Separation & Exact `chainControlRadius` Budget (**VERIFIED / SURVIVED WITH CAVEATS**)
- **Step 1 (`gropeHeightRaisingRadius δ_out`):**
  - Formally proved in **`attack4_gropeHeightRaisingRadius_exact_collapse`** ([OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean#L675-L728)):
    `gropeHeightRaisingRadius δ_out x = chainControlRadius δ_out 16 _ x / 20^8 ≤ δ_out x / (64 * 20^8)`.
  - Simultaneous infinite-`OG.κ` BKKPR Lemmas 17.4–17.5 have **zero cross-component cascade** (FQ §2.3.1: 1D ribbon arcs on 2D caps avoid 0D foreign cap intersections): 4 iterations raise `2 → 6` (and 5 iterations raise `2 → 7` for Repair Option I!) strictly inside `chainControlRadius δ_out 16`.
  - Because `r : M → HalfLine` is 1-dimensional and proper (`P.proper_r`), adaptive 2-color Even/Odd intervals of width `> 3 d₁` separate the infinite family into finite islands of width `≤ 6 d₁ < 16 d₁` with **zero cross-component cascade**; within-island sequential contraction (`5 → 4`, or `6 → 5`) stays inside each island (`HasControlDiameter r (p1bDeltaOut ε) (U k)`).
- **Step 2 (`p1bDeltaOut → p1bEtaFill → p1bEps1`):**
  - `H4.U l` (`< δ_out`) and `D.N₀ l` (`< gropeHeightRaisingRadius δ_out ≤ δ_out`) meet at `Q.hitBase l`, so `H4.U l ∪ D.N₀ l` has diameter `< p1bEta0 ε ≤ p1bEtaFill ε`.
  - Therefore `D₀` (`< p1bEtaFill ε`) tubed into `D.Q.dual l ⊆ D.N₀ l` forms a **`3`-hop `< p1bEtaFill ε`-chain**. Formally proved in **`attack4_step2_three_hop_in_eps1`** to satisfy `HasControlDiameter r (p1bEps1 ε)`.
- **Step 3 (`p1bEps1 → p1bEpsT → p1bEpsInt`):**
  - Formally proved in **`attack3_p1bEps1_eq_div_12`**, **`attack3_p1bEps1_lipschitz`**, **`attack3_p1bEps1_chain_budget`**, and **`attack3_const_ratio_144`**:
    - `p1bEps1 ε` is `(1/144)`-Lipschitz with `p1bEps1 ε ≤ p1bEpsInt ε / 144`, allowing up to **`k ≤ 99` hops of `p1bEps1 ε`** for arbitrary non-constant `ε`.
    - Because BKKPR-style mutually disjoint `{Σ^+(k)}` and `{Σ^-(k)}` eliminate ALL cross-index intersections simultaneously **without** 2-color separation on `cap6`, there is **zero infinite cascade**: Rescue A / Repair Option I takes `≤ 64` hops (`≤ 99`), and Repair Option II takes `≤ 21` hops (`≤ 99`).
    - Conversely, naive FQ Prop. 3.6.1 (`> 1000 × p1bEps1`) is **provably impossible** inside `p1bEpsInt` (`144×` exact ratio on `ε ≡ 1`).

---

### Attack 5 — `P1BDirectStep1` Input Sufficiency, `dual_foreign_clear`, & `cap_balanced` (**SURVIVED**)
- **`D.Q.dual` Clearance (`dual_outside_patch_clear`, `dual_higher_clear`, `dual_foreign_clear`):**
  - In `P1BGeometricHandoffV3` ([TwoScaleProp16InterfaceV3_4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/TwoScaleProp16InterfaceV3_4D.lean#L34-L74)) and `V3PreparedTransverseCaps` ([OAIV3ControlledCapPerturbation4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAIV3ControlledCapPerturbation4D.lean#L41)):
    - `Z_dual := ⋃ k, range (D.Q.dual k).framing` is **closed** (by `D.hNlf : LocallyFinite N₀` + `Q.dual_sub` + compactness).
    - `Z_dual` is completely disjoint from ALL `(G_W l).stage2A/B`, ALL `(G_W l).capsCarrier`, ALL `(Cgen l).cap`, ALL foreign `(G_W l).stage1`, and ALL own `(G_W k).stage1.torusMap j '' modelPuncturedTorus4D` (by `Q.hit_avoids_punctures` + `Q.product_patch` + `Q.dual_outside_patch_clear`).
  - **Builder Note on `D.Ncopy`:** `P1BDirectPreparedData` does **not** guarantee `Disjoint (D.Ncopy l) (range (D.Q.dual k).framing)` (because `exists_controlled_heightTwoTransverseCopyFactory` in [OAIControlledTransverseFactory4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAIControlledTransverseFactory4D.lean#L91) only subtracted foreign bodies `F k`, not `Z_dual`). However, this is **not** a counterexample to `P1BDirectStep1`: because `torusMap j ∪ stage2A j ∪ caps` is compact and disjoint from closed `Z_dual`, Step 1 constructs its height-raising copies strictly inside `OG.obstacleWExtᶜ \ Z_dual`, preserving all three `dual_*_clear` fields automatically.
- **Non-Spin `cap_balanced` + `dual_higher_clear` Compatibility:**
  - Every Stage-4 cap of `G4 k` arises from **symmetric contraction** of a Stage-5 capped surface (embedded Stage-5 surface + framed Stage-5 caps). By BKKPR §15.2.5 (PDF p. 241 / book p. 222), symmetric contraction automatically yields `discSelfInterSignSum P.orient = 0` AND preserves the exact attaching framing — **without ever touching `D.Q.dual k` and without any spin hypothesis on `M`**!
- **`dp_open` Check:** Formally proved in **`attack5_h4_cap_dp_open`** ([OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean#L748-L785)).

---

### Attack 6 — `P1BDirectStep2` Realization, `OG.one_connected_compl_eta`, & Non-Spin Framing (**DEFECTIVE AT SEAM — STANDALONE TRUE**)
- **Seam-Relative Realization Inside `H4.U k`:**
  - `swarm_fixedCollar_exists_root_exact` ([OAI_SwarmTower_ExactRootCollar4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmTower_ExactRootCollar4D.lean#L23-L42)) places `collar.collarMap '' {‖p.1.1‖ ≤ 1/2}` inside `(D.G_W k).stage1.baseMap` at radius `≤ 1/2 - δ < 1`, strictly disjoint from `range (OG.b_W k).map`, hence inside `H4.U k` by `H4.stage1_eq` + `H4.carrier_sdiff_sub`.
  - Because `Q.dual_protected_collar_clear` guarantees `Q.patch k` avoids `range (OG.outerCollar k).collarMap` (which covers `{1/2 ≤ ‖(diskReparam k)⁻¹ w‖ ≤ 1}`), shrinking `δ > 0` places `Q.hitBase k` (and `Q.patch k`) strictly inside `{‖u‖ < 1/2 - 2δ}`, so `D.Q.dual k` avoids `range (T5 k).collar.collarMap` and meets `(T5 k)`'s Stage 1 uniquely transversely.
  - Shrinking `(T5 k).Φ '' W` inside `H4.U k \ ⋃ l ≠ k, range (D.Q.dual l).framing` (open since `Z_dual` is locally finite) guarantees `D.Q.dual l` avoids `(T5 k).baseCarrier` for all `l ≠ k`.
  - Pairwise disjointness of `(T5 k).baseCarrier` across `k ≠ l` is **formally proved** in **`attack6_t5_baseCarrier_pairwise_disjoint`** ([OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean#L789-L833)).
- **Level-6 Framing & `cap6_open_disj_base` Compatibility:**
  - Verified directly from OAI's `TorusFactor.outletCoordinates` ([AttachingCircle.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/AttachingCircle.lean#L113-L114)): for `r = .second` and `‖z.1‖ < 1`, the real normal component is `-(1 - ‖z.1‖) < 0`, disjoint from both `surface.image` (`= 0`) and `.first` caps (`> 0`), so `SwarmLevel4OutletDisk.collar` is compatible with `cap6_open_disj_base`.
  - On **non-spin `M`**, even if `D.Q.dual l` has nonzero self-intersection sum `s`, pushing a Stage-5 boundary twist down `4` stages to Stage 1 yields `8` (`+`) and `8` (`-`) intersections tubed into `8` pairs `(+S, -S)` with net `Δ selfInter = 0` (`s + s - 2s = 0`) and net `Δ e(ν) = ±1`, and local cusps + `2s` Stage-5 boundary twists restore `discSelfInterSignSum = 0` with zero infinite loop! (Plus `l4Seam_balanced_closedDual_sphere` in `OAI_SwarmL4Seam_BalancedDual4D.lean:378` is also available.)
- **Seam Defect:** `P1BDirectOneStoreyCappedTower` fails to export the `D.Q.dual` transversality/clearance properties of `T5` that Step 2 already constructs (see Finding 3C and Repairs below).

---

### Attack 7 — Unused Inputs Audit (`CA, CB`, `H`, `D_merid`, `_hRelative`) (**LEGITIMATELY REDUNDANT**)
- Traced every caller of `P1BPreparedGeometricTowerAssemblyV3` in [OAIGeometricTowerAssemblyV3_4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAIGeometricTowerAssemblyV3_4D.lean#L112-L140) and [OAIPreparedGeometricTowerAssemblyV3_4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAIPreparedGeometricTowerAssemblyV3_4D.lean#L129-L155):
  - None of `CA, CB, H, D_merid, _hRelative` exist in primitive frozen `hP1B_v3` ([TwoScaleProp16InterfaceV3_4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/TwoScaleProp16InterfaceV3_4D.lean#L131-L162)). All five are **derived lemmas** synthesized inside `hP1B_v3_of_geometricTowerAssembly` and `P1BGeometricTowerAssemblyV3_of_prepared` from `(OG, N₀, G_W, Q)` for the abandoned v2 split:
    - `CA, CB` (`exists_controlled_upperCaps_avoiding_otherBodies`, [OAIControlledCapPreparation4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAIControlledCapPreparation4D.lean#L71)): Stage-1 contractions whose interiors avoid Stage 1 (not Stage 2). Genuinely superseded by `Cgen` + `hFactory` in BKKPR Lemmas 17.4–17.5; Step 1 has **no** hidden need for `CA, CB`.
    - `H`, `D_merid` (`Q.exists_parallelMeridianExteriorFills`, `Q.exists_properParallelMeridians`): convenience meridian disks derived directly from `Q.dual` + `Q.product_patch`. Optional shortcuts in Step 2.
    - `_hRelative` (`height2Grope_hasInessentialNeighborhood_exterior`): qualitative `π₁`-nullity derived from `OG.one_connected_compl_eta` + `hN₀_small`; superseded quantitatively by calling `OG.one_connected_compl_eta` directly on `H4.U k`.
- **Verdict:** No missing primitive geometric ingredient. All true primitive inputs (`P`, `OG`, `OG.one_connected_compl_eta`, `N₀`, `G_W`, `Q.dual`, `Q.collarExt`/`diskReparam`, `W`/`inv`, `Cgen`, `hFactory`) are genuinely required and consumed.

---

### Attack 8 — Skeleton Bridge Integrity (`p1bDirect_fourLevel_of_extended`, `swarm_p1bDirect_prepared_of_skeleton`) (**SURVIVED**)
- Verified [OAI_SwarmP1BDirect_Skeleton4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean#L322-L445) and [:764-853](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean#L764-L853) line-by-line:
  - `p1bDirect_fourLevel_of_extended` applies `Tower.Admissible.extend_over_pair` ([ExtendStage.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/ExtendStage.lean#L181-L208)) and normal-only collar thinning `oaiCollarNormalThin`, fixing `outer_eq` and `old_inner_far` verbatim while shrinking into the `SameBoundaryGerm` thickening around `attachingCircle`.
  - `p1bDirect_assembly_of_separatedSixLevel` separates compact `S.preCarrier k` via `swarm_level4_separate_rooms`, calls `P1BDirectStep4` and `p1bDirect_fourLevel_of_extended`, and matches every field of frozen `P1BPreparedGeometricTowerAssemblyV3` and `hP1B_v3`.
  - Combined with our proved `attack1_p1bDirectStep4_proved`, **`attack3_hP1B_v3_of_steps123`** reduces literal frozen `hP1B_v3` to Steps 1..3 alone (`81,906` visited decls, `sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`).

---

## Exact Minimal Lean Type Repairs Required Before Phase-C Fan-Out

We provide **two clean, mutually exclusive repairs** for `AGY #49 v3` to patch [OAI_SwarmP1BDirect_Skeleton4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean) before launching Phase-C builders (plus incorporating our already-proved `attack1_p1bDirectStep4_proved` so only **3** builder lanes are needed!).

### Repair Option I (**RECOMMENDED** — 5 Surface Stages / 6-Level Body / 7-Level Tower, 100% Intrinsic BKKPR Prop. 18.1)
**Why Recommended:** Eliminates the BKKPR Prop. 18.1 `n = 1` off-by-one completely (`T'_1` has **4** surface stages `G_2..G_5`, so `F^1_+` has height `3 → 2` verbatim with ZERO pre-raising in Step 3!), keeps Step 3 100% intrinsic inside `C1` (immune to `D.Q.dual`!), costs Step 1 only 1 extra Lemma 17.5 step (`2 → 7 → 5`, trivially inside `gropeHeightRaisingRadius δ_out` by `attack4_gropeHeightRaisingRadius_exact_collapse`), and **ZERO change** is needed to `p1bDirect_fourLevel_of_extended` (verified by `attack3_sevenLevel_reduces_to_fourLevel`) or Step 4 (verified by `attack1_graft_chart_any_nonempty_pattern`)!

```diff
--- a/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean
+++ b/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean
@@ -71,12 +71,12 @@
-/-- 5-level OAI body pattern for a height-4 capped grope with mutually disjoint balanced caps. -/
-abbrev p1bFiveLevelPattern : List StageType :=
-  [.uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped]
-
-/-- 6-level OAI tower pattern (definitionally `.uncapped :: ((.uncapped :: [.uncapped, .uncapped]
-++ [.partiallyCapped]) ++ [.partiallyCapped])`). -/
-abbrev p1bSixLevelPattern : List StageType :=
-  [.uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped, .partiallyCapped]
+/-- 6-level OAI body pattern for a height-5 capped grope (5 surface stages + 1 disc stage),
+so deleting `G_1` in BKKPR Prop. 18.1 leaves `T'_1` with 4 surface stages (`F^1_+` height `3 → 2`). -/
+abbrev p1bSixLevelBodyPattern : List StageType :=
+  [.uncapped, .uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped]
+
+/-- 7-level OAI tower pattern (definitionally `.uncapped :: ((.uncapped :: [.uncapped, .uncapped,
+.uncapped] ++ [.partiallyCapped]) ++ [.partiallyCapped])`). -/
+abbrev p1bSevenLevelPattern : List StageType :=
+  [.uncapped, .uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped, .partiallyCapped]
@@ -464,19 +464,19 @@
-structure P1BDirectHeight4GropeFamily (D : P1BDirectPreparedData ε P OG) where
-  G4 : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) 4
-  stage1_eq : ∀ k, (G4 k).stage = (D.G_W k).stage1
+structure P1BDirectHeight5GropeFamily (D : P1BDirectPreparedData ε P OG) where
+  G5 : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) 5
+  stage1_eq : ∀ k, (G5 k).stage = (D.G_W k).stage1
   ...
-  carrier_sdiff_sub : ∀ k, SmoothModelGrope4D.carrier (h := 4) (G4 k) \ range (OG.b_W k).map ⊆ U k
+  carrier_sdiff_sub : ∀ k, SmoothModelGrope4D.carrier (h := 5) (G5 k) \ range (OG.b_W k).map ⊆ U k
   dual_outside_patch_clear : ∀ k,
     Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
-      (SmoothModelGrope4D.carrier (h := 4) (G4 k))
+      (SmoothModelGrope4D.carrier (h := 5) (G5 k))
   dual_higher_clear : ∀ k j,
     Disjoint (range (D.Q.dual k).framing)
-      (SmoothModelGrope4D.carrier (h := 3) ((G4 k).childA j) ∪
-       SmoothModelGrope4D.carrier (h := 3) ((G4 k).childB j))
+      (SmoothModelGrope4D.carrier (h := 4) ((G5 k).childA j) ∪
+       SmoothModelGrope4D.carrier (h := 4) ((G5 k).childB j))
   dual_foreign_clear : ∀ k l, k ≠ l →
-    Disjoint (range (D.Q.dual k).framing) (SmoothModelGrope4D.carrier (h := 4) (G4 l))
+    Disjoint (range (D.Q.dual k).framing) (SmoothModelGrope4D.carrier (h := 5) (G5 l))
   -- (Update `G4 → G5` and `h := 4 → h := 5` in `cap_pw .. cap_balanced` accordingly.)
@@ -513,1 +513,1 @@
-  levels : tower.HasLevels p1bFiveLevelPattern
+  levels : tower.HasLevels p1bSixLevelBodyPattern
@@ -637,1 +637,1 @@
-  levels : tower.HasLevels p1bFiveLevelPattern
+  levels : tower.HasLevels p1bSixLevelBodyPattern
@@ -723,1 +723,1 @@
-    ∃ C6 : OAIInwardTowerChartWithLevels M p1bSixLevelPattern,
+    ∃ C7 : OAIInwardTowerChartWithLevels M p1bSevenLevelPattern,
@@ -791,1 +791,1 @@
-    p1bDirect_fourLevel_of_extended (ps := [.uncapped, .uncapped]) (C6 k) (Classical.choice (hF6 k))
+    p1bDirect_fourLevel_of_extended (ps := [.uncapped, .uncapped, .uncapped]) (C7 k) (Classical.choice (hF7 k))
```
*(In addition, inline our already-proved `attack1_p1bDirectStep4_proved` generalized to `p1bSixLevelBodyPattern → p1bSevenLevelPattern` via `attack1_graft_chart_any_nonempty_pattern`, eliminating Step 4 as an open residual!)*

---

### Repair Option II (Alternative — Keep Height 4 & Add `D.Q.dual` Linkage to `C1.T5`, Cutting Step 3 Diameter to `≤ 21` Hops)
**Why Alternative:** Keeps height 4 (`p1bFiveLevelPattern` / `p1bSixLevelPattern`) unchanged in Steps 1 and 4, and lets Step 3 split `G_2` directly (without deleting `G_1`, so `F^1_+` already has height `3 → 2`), using `OG.one_connected_compl_eta` + `D.Q.dual` for new `G_6^-` (`≤ 21` hops of `ε₁` vs `64` hops in Option I).

```diff
--- a/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean
+++ b/Poincare4DModern/Core/OAI_SwarmP1BDirect_Skeleton4D.lean
@@ -567,8 +567,20 @@
 structure P1BDirectOneStoreyCappedTower (D : P1BDirectPreparedData ε P OG)
     (H4 : P1BDirectHeight4GropeFamily D) where
   T5 : ∀ k, P1BDirectRerootedFiveLevel D H4.U k
+  /-- Stage 1 of `T5 k` retains the transverse intersection patch with `D.Q.dual k`
+  (away from Stage-1 handles and collar), while Stages 2–5 and all foreign bodies avoid `D.Q.dual`. -/
+  T5_dual_foreign_clear : ∀ k l, k ≠ l →
+    Disjoint (range (D.Q.dual k).framing) (T5 l).baseCarrier
+  T5_dual_collar_clear : ∀ k,
+    Disjoint (range (D.Q.dual k).framing) (range (T5 k).collar.collarMap)
+  T5_dual_outside_patch_clear : ∀ k,
+    Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
+      ((T5 k).Φ '' ((T5 k).tower.support ∪ (T5 k).L))
+  T5_dual_higher_clear : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
+    (T5 k).tower = Tower.attach r₁ h₁ →
+    ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) ((T5 k).Φ '' (h₁ i).support)
   cap6 : ∀ k (t : (T5 k).tower.Terminal),
```

---

## Machine-Checked Verification & Rooted Kernel Gate Ledger

- **Module:** [OAI_SwarmP1BDirect_Attack_Findings4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean) (`867` lines `< 900`, SHA-256 `73e33e155fa92aa269fb8b6fd4aad0dbe5ab9a2072c0f6a4b2a00b613b7f5a6f`).
- **Build Command:** `zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Attack_Findings4D.lean` → `exit=0`, `0` errors, `0` warnings.
- **Hygiene Scan (comment-stripped source):** `sorry`: `0`, `admit`: `0`, `axiom`: `0`, `unsafe`: `0`, `partial def`: `0`, `implemented_by`: `0`, `native_decide`: `0`, `instance`: `0`, `OAI_SwarmTower_BodyStages4D`: `0`. `git diff --name-only` is empty (zero edits to frozen or sibling files).
- **Rooted Kernel Gates (`GATE_SCRATCH=/tmp/gate_p1bdirect_attack coord_lead/tools/gate_file.sh ... Poincare4DModern/Accept/.direct`, 4/4 PASS):**

| # | Root Theorem (`Poincare4DModern.Core.*`) | Visited Decls | Axioms | `sorryAx_reached` | `unknown` / `unsafe_or_partial` | Exit |
| ---: | :--- | ---: | :--- | :---: | :---: | :---: |
| 1 | `attack1_p1bDirectStep4_proved` (`: P1BDirectStep4`) | `56,076` | `[Classical.choice, propext, Quot.sound]` | `false` | `0 []` / `0 []` | `0` |
| 2 | `attack2_exists_genusZero_admissible_tower` | `49,648` | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 3 | `attack3_p1bEps1_chain_budget` | `13,624` | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` / `0 []` | `0` |
| 4 | `attack3_hP1B_v3_of_steps123` (`: Step1 → Step2 → Step3 → hP1B_v3`) | `81,906` | `[Classical.choice, propext, Quot.sound]` | `false` | `0 []` / `0 []` | `0` |
