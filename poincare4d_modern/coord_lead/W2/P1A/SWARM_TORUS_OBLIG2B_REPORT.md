TOP THEOREM: `Poincare4DModern.Core.swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B : (hOblig2B_routed : ...) → Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon` | REMAINING NAMED HYPOTHESES: **1 (`hOblig2B_routed` ONLY — `hStage1` DISCHARGED; Obstructions 1–4 ELIMINATED; see also `swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B : hOblig2B_repaired → P1AStage4TorusAttachments_v4_canon` and non-vacuity seal `swarm_oblig2B_torus_v4_canon_of_embedded_caps_via_repaired : hEmb → P1AStage4TorusAttachments_v4_canon`)** | STATUS: **FRONTIER #3 REMAINS OPEN / NOT ACCEPTED** (`Poincare4DModern/Accept/Swarm_P1A_Torus.lean` intentionally NOT created).

---

# Frontier #3 Obligation 2B — Formal Obstruction Audit, Repaired Non-Vacuous Engine & Unconditional Stage-1 Wired Closers (`SwarmTorusOblig2B`)

- **Worker**: AGY #52
- **Target**: `Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon`
- **Exclusive Write Domain**:
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_01_ObstructionAudit.lean` (419 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance.lean` (698 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03A_PushedBranchEngine.lean` (840 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03B_RepairedAssembler.lean` (717 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers.lean` (353 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal.lean` (769 lines)
  - `coord_lead/W2/P1A/SWARM_TORUS_OBLIG2B_REPORT.md`
- **Build & Gate Status**: **6/6 modules (< 900 lines each, 3,796 lines total) compiled with 0 errors, 0 file-local warnings, 0 forbidden code tokens, 0 modified tracked files (`git diff --name-only` empty)**; **18/18 rooted `gate_file.sh` kernel gates PASSED** (`sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`, axioms strictly subset of `[propext, Quot.sound, Classical.choice]`).

---

## 1. Gap-Ledger Summary (Anti-Stacking & Honesty Accounting)

1. **Gap Count Evolution**:
   - At task start, Frontier #3's `SwarmTorusRound2Prod_04` required **2 named gaps** (`hStage1`, `hOblig2B`).
   - During our run, sibling AGY #13 v2 settled and kernel-gated `exists_swarmTorusStage1NeckHandoff_exactDual_clear` in hot `BKKPR15_16Stage4_SwarmTorusStage2Integration4D`. Importing it directly discharges **`hStage1` unconditionally** (shrinking the named gap ledger to **1 gap**).
   - **HOWEVER — CRITICAL HONESTY FINDING**: Attempting to discharge `hOblig2B` directly against AGY #46's `SwarmRound2RoutedStage2Spec` / `SwarmTwoRoundBranchResolution` / `SwarmRound2ExactCoreUpdateData` (and AGY #13 v2's `swarm_torus_v4_canon_of_oblig2B_exact_only` / `swarm_torus_v4_canon_of_oblig2B_routed_only`) uncovered **FIVE formal, kernel-proved mathematical/interface obstructions** showing that:
     - `SwarmRound2RoutedStage2Spec`, `SwarmTwoRoundBranchResolution` (for `.embedded` or own-Stage-1 pushed-down `.punctured` branches), and unguarded `SwarmRound2ExactCoreUpdateData` **cannot be inhabited as originally specified** for general non-embedded caps;
     - `swarmModelMeridianA` **literally enters `swarmModelStage.toThickened.thickening`** on `{1/2 ≤ ‖p.1‖ < 1}` (at `x = -(64/65) • torusBaseE0`) and hits its own lifted parallel torus `swarmParTorusMap` at an explicit interior point `u ∈ OpenD2`, falsifying `hCapOpenBody` / `hParOpenDisjStage1` on `SwarmWhitney07`-collared A-caps!
2. **Honest Resolution Delivered (ZERO Vacuous Stacking)**:
   - Formally proved **all 5 obstructions** with 0 `sorry` (Modules `01` and `02`).
   - Proved the positive counterpart for B-caps (`swarmModelMeridianB` leaves `basisB` strictly outward), giving unconditional outer-half B-cap own-body clearance (`02`), unconditional canonical first contraction spheres (`02`), and a sharpened BKKPR Fig. 16.9 first-sphere factory requiring only inner-half `{‖x‖ < 1/2}` B-cap clearance (`02`).
   - Built the complete repaired, **provably non-vacuous** pushed-down hollow-shell Stage-2 tubing engine and assembler eliminating Obstructions 1, 2, 3/3b, and 4 (plus `.localFill` branch bounds on `¬ S1.isParTorus`) in Modules `03A`, `03B`, and `04A`.
   - **Proved non-vacuity constructively** (`04B`): built a literal 100%-`.embedded` inhabitant of `SwarmOblig2BPushedRoutedSpec` (`swarm_oblig2B_repaired_routedSpec_of_embedded_subcaps`) and closed `P1AStage4TorusAttachments_v4_canon` **strictly through** `swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B` (`swarm_oblig2B_torus_v4_canon_of_embedded_caps_via_repaired`), strictly sharpening `swarm_torus_v4_canon_of_embedded_caps_uncond` on B-caps to inner-half `{‖p.1‖ < 1/2}`.

---

## 2. Five Formally Proved Obstructions (All Kernel-Gated, 0 `sorry`)

| # | Target Broken | Formal Obstruction Theorem(s) | Exact Mathematical Cause | Status in `Oblig2B` |
| :-: | :--- | :--- | :--- | :--- |
| **1** | `SwarmRound2RoutedStage2Spec` (`Round2Prod_02`, `Round2Prod_04`, `Stage2Integration4D`) | `swarm_oblig2B_punctureRoute_not_doublePoint`, `swarm_oblig2B_capRouteChoice_core_injective`, `swarm_oblig2B_routedSpec_forces_embedded_disjoint_caps` (`01`) | `SwarmRound2CapPunctureRoute.hBox_disj_cap_far` forces the guide-box center `E(0) = C.disc.core u_s` to avoid `C.disc.core '' {x | δ ≤ ‖x - u_s‖}` — making any genuine self-double-point `C.disc.core u_s = C.disc.core u'` unreachable, and forcing every routed cap to already be 2D-core-injective and pairwise disjoint! | **FIXED in `03A`/`03B`/`04A`** via `close3HollowGuideBox` (`(euc4ToEuc2Prod p).1 ≠ 0`) backed by `Close3GluedNeckTorus.himage_cases` (`0 < y_min`). |
| **2** | `SwarmTwoRoundBranchResolution` & `SwarmRound2RoutedStage2Spec` (`TwoRoundS2_03`, `Round2Prod_02`, `Round2Prod_04`, `Stage2Integration4D`) | `swarm_oblig2B_branchResolution_no_embedded_A`, `swarm_oblig2B_branchResolution_no_embedded_B`, `swarm_oblig2B_routedSpec_no_embedded_A` (`01`) | `parOpenCaps_disj_parBodies` omits `x ≠ y`, forcing `Disjoint openCapsEnv bodyEnv` on the diagonal `x = y`. Since `.embedded` has `openCapsEnv ⊆ bodyEnv` and `openCapsEnv.Nonempty`, `.embedded` is provably dead/empty (`→ False`)! | **FIXED in `03B`/`04A`** via `parOpenCaps_disj_otherParBodies` for `x ≠ y` (`x = y` discharged via `child_openCaps_disj_body`) and **proved non-vacuous in `04B`**. |
| **3 / 3b** | `SwarmTwoRoundCapBranchData.punctured` (`TwoRoundS2_01`) & `SwarmRound2CapPunctureRoute.hEnv_lower` (`Round2Prod_02`) | `swarm_oblig2B_branchData_punctured_no_own_hit` (`01`) | `hC_open_lower` requires the *unpunctured* open cap `C.disc.framing '' {p.1 ∈ OpenD2}` to avoid `S_lower = (S1.T k).thickening`, directly forbidding any puncture center `C.disc.core u_j ∈ S_lower` (blocking BKKPR Prop. 16.2 Step-3 push-downs of own-Stage-1 intersections!). | **FIXED in `03A`/`03B`** via punctured-base `hC_punc_lower` (only requiring `∀ j, δ j ≤ ‖p.1 - u j‖`) + `close3HollowGuideBox`. |
| **4** | Unconstrained `S1` handoff in `swarm_torus_v4_canon_of_pure_stage1_only` (`Round2Prod_04`) & `Stage2Integration4D` exact/routed closers | `swarm_oblig2B_exactCoreUpdate_empty_of_stage1_hits_exactNeckSlab` (`01`) | Raw `S1` handed to `hOblig2B` carries no guarantee that `(S1.t l).torusMap j '' modelPuncturedTorus4D` clears `swarmRound2ModelExactNeckAndSlab Qv k`; any single hit forces `IsEmpty (SwarmRound2ExactCoreUpdateData S2)`. (Also, `Round2Prod_04`'s routed closer omitted `.localFill` branch bounds on `¬ S1.isParTorus`.) | **FIXED in `04A`** via `swarm_oblig2B_stage1_exactClear_within_eps` (`SwarmOblig2BStage1KindClear S1`) + explicit `.localFill` bounds on `¬ S1.isParTorus`. |
| **5A / 5B** | `hCapOpenBody` (`Stage2Integration4D`) & `hParOpenDisjStage1` (`Round2Prod_04`) on `SwarmWhitney07`-collared A-caps | `swarm_oblig2B_modelMeridianA_hits_thickening`, `swarm_oblig2B_capA_modelCollar_hits_ownBody`, `swarm_oblig2B_modelMeridianA_parSubCap_hits_parTorus`, `swarm_oblig2B_capA_modelCollar_parSubCap_hits_ownParTorus` (`02`) | In `(‖fst‖, ‖snd‖)` coordinates, `swarmModelStage.toThickened.thickening` is the disk `(R₁ - 1)² + (R₂ - 1)² ≤ 2/64²`. `swarmModelMeridianA` moves *left* (`R₁` decreasing, `R₂ = 1`) from `R₁ = 1` directly INTO the disk: at `x = -(64/65) • torusBaseE0` (`‖x‖ = 64/65 ∈ (1/2, 1)`), `swarmModelMeridianA.core x ∈ swarmModelStage.toThickened.thickening`; and for EVERY `sgn`, `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`, its parallel subcap hits its own `swarmParTorusMap` at an explicit `u ∈ OpenD2`! | **DIAGNOSED & DOCUMENTED (`02`)**; positive B-cap theorem proved (`swarm_oblig2B_capB_outerHalf_disj_ownBody`); requires an outward A-cap collar re-bend on `basisA` in the general Stage-3/Stage-4 producer. |

---

## 3. Deliverable File Inventory & Cryptographic Hashes

| Module | File | Lines | SHA-256 |
| :--- | :--- | ---: | :--- |
| `01` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_01_ObstructionAudit.lean` | 419 | `7092fb30f34c08106adee237056e505f1fe20bb7b547b2debe656770372d0a5b` |
| `02` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance.lean` | 698 | `74fde136553d9d8dd76707fbcdbddc6dff2e67b4c0122aeb90c52e5a8edf2c2a` |
| `03A` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03A_PushedBranchEngine.lean` | 840 | `14ef36f937811d7f48472651085fa83fb61ff8f86bd57efdd669c5ec16db1619` |
| `03B` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03B_RepairedAssembler.lean` | 717 | `07b4dc4cf0e69d389d73412fd2841a48ff9ed106463c5da3329d0076429c4753` |
| `04A` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers.lean` | 353 | `1ad1ef0c5dd9efbe4614123792ec92b8522d57f5c89584508fcd3b073fd0a908` |
| `04B` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal.lean` | 769 | `160ad3d4b1d511208557ea243967a3c186d4c0e14799c2eeed17ab7fb657ccc8` |
| **Total** | **6 modular Lean 4 files (all < 900 lines)** | **3,796** | — |

---

## 4. Exported Theorem & Definition Inventory

- **Module `01` (`01_ObstructionAudit.lean`)**:
  - `swarm_oblig2B_punctureRoute_not_doublePoint`, `swarm_oblig2B_capRouteChoice_core_injective`, `swarm_oblig2B_routedSpec_forces_embedded_disjoint_caps`
  - `swarm_oblig2B_branchResolution_no_embedded_A`, `swarm_oblig2B_branchResolution_no_embedded_B`, `swarm_oblig2B_routedSpec_no_embedded_A`
  - `swarm_oblig2B_branchData_punctured_no_own_hit`
  - `swarm_oblig2B_exactCoreUpdate_empty_of_stage1_hits_exactNeckSlab`
- **Module `02` (`02_Stage1ExactClearance.lean`)**:
  - `swarm_oblig2B_modelStage_thickening_norm_sq_le`, `swarm_oblig2B_modelMeridianA_hits_thickening`, `swarm_oblig2B_capA_modelCollar_hits_ownBody`
  - `swarm_oblig2B_modelMeridianA_parSubCap_hits_parTorus`, `swarm_oblig2B_capA_modelCollar_parSubCap_hits_ownParTorus`
  - `swarm_oblig2B_modelMeridianB_open_disj_thickening`, `swarm_oblig2B_capB_outerHalf_disj_ownBody`, `swarm_oblig2B_capB_openCore_disj_ownBody_of_innerHalf`
  - `swarm_oblig2B_canonical_contraction_spheres`, `swarm_oblig2B_exists_stage1_exactClear_and_firstSpheres`
- **Module `03A` (`03A_PushedBranchEngine.lean`)**:
  - `swarm_oblig2B_stage2_branch_of_pushedDown_punctured_cap`
  - `SwarmOblig2BPushedCapBranchData` (`.embedded` / `.punctured`), `.build`, `.small_of_pieces`
  - `close3HollowGuideBox`, `SwarmOblig2BPushedPunctureRoute`, `swarm_oblig2B_pushed_capBranch_of_routes`
- **Module `03B` (`03B_RepairedAssembler.lean`)**:
  - `SwarmOblig2BParBranchIdx`, `SwarmOblig2BBranchResolution` (with `parOpenCaps_disj_otherParBodies` for `x ≠ y`), `swarm_oblig2B_stage2_of_pushedDown_branches`
  - `SwarmOblig2BPushedCapRouteChoice`, `SwarmOblig2BPushedRoutedSpec`, `swarm_oblig2B_branchResolution_of_pushedRoutes`
- **Module `04A` (`04A_RepairedClosers.lean`)**:
  - `SwarmOblig2BStage1KindClear`, `swarm_oblig2B_stage1_exactClear_within_eps`
  - `swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B`
  - `swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B`
- **Module `04B` (`04B_NonVacuitySeal.lean`)**:
  - `SwarmOblig2BEmbeddedSubcapsData`, `swarm_oblig2B_repaired_routedSpec_of_embedded_subcaps`
  - `swarm_oblig2B_torus_v4_canon_of_embedded_caps_via_repaired`

---

## 5. Verbatim Rooted Kernel Gates (`coord_lead/tools/gate_file.sh` — 18/18 PASSED)

All 18 flagship roots across all 6 modules passed `GATE_SCRATCH=/tmp/gate_torus_oblig2b coord_lead/tools/gate_file.sh <file> <root> .lake/build/lib/lean` with `exit=0`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, and axioms strictly `[propext, Quot.sound, Classical.choice]`:

```text
[01] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_01_ObstructionAudit.lean 19:22:02Z sha256=7092fb30f34c08106adee237056e505f1fe20bb7b547b2debe656770372d0a5b
     WALK root=Poincare4DModern.Core.swarm_oblig2B_routedSpec_forces_embedded_disjoint_caps visited=53811
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:22:17Z

[02] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_01_ObstructionAudit.lean 19:22:02Z sha256=7092fb30f34c08106adee237056e505f1fe20bb7b547b2debe656770372d0a5b
     WALK root=Poincare4DModern.Core.swarm_oblig2B_branchResolution_no_embedded_A visited=53507
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:22:16Z

[03] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_01_ObstructionAudit.lean 19:22:02Z sha256=7092fb30f34c08106adee237056e505f1fe20bb7b547b2debe656770372d0a5b
     WALK root=Poincare4DModern.Core.swarm_oblig2B_branchData_punctured_no_own_hit visited=28892
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:22:13Z

[04] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_01_ObstructionAudit.lean 19:22:13Z sha256=7092fb30f34c08106adee237056e505f1fe20bb7b547b2debe656770372d0a5b
     WALK root=Poincare4DModern.Core.swarm_oblig2B_exactCoreUpdate_empty_of_stage1_hits_exactNeckSlab visited=53534
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:22:26Z

[05] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance.lean 19:22:16Z sha256=74fde136553d9d8dd76707fbcdbddc6dff2e67b4c0122aeb90c52e5a8edf2c2a
     WALK root=Poincare4DModern.Core.swarm_oblig2B_capA_modelCollar_hits_ownBody visited=49052
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:22:40Z

[06] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance.lean 19:22:17Z sha256=74fde136553d9d8dd76707fbcdbddc6dff2e67b4c0122aeb90c52e5a8edf2c2a
     WALK root=Poincare4DModern.Core.swarm_oblig2B_capA_modelCollar_parSubCap_hits_ownParTorus visited=49724
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:22:41Z

[07] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance.lean 19:22:26Z sha256=74fde136553d9d8dd76707fbcdbddc6dff2e67b4c0122aeb90c52e5a8edf2c2a
     WALK root=Poincare4DModern.Core.swarm_oblig2B_capB_outerHalf_disj_ownBody visited=49030
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:22:48Z

[08] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance.lean 19:22:40Z sha256=74fde136553d9d8dd76707fbcdbddc6dff2e67b4c0122aeb90c52e5a8edf2c2a
     WALK root=Poincare4DModern.Core.swarm_oblig2B_canonical_contraction_spheres visited=50455
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:01Z

[09] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance.lean 19:22:41Z sha256=74fde136553d9d8dd76707fbcdbddc6dff2e67b4c0122aeb90c52e5a8edf2c2a
     WALK root=Poincare4DModern.Core.swarm_oblig2B_exists_stage1_exactClear_and_firstSpheres visited=56911
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:04Z

[10] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03A_PushedBranchEngine.lean 19:22:48Z sha256=14ef36f937811d7f48472651085fa83fb61ff8f86bd57efdd669c5ec16db1619
     WALK root=Poincare4DModern.Core.swarm_oblig2B_stage2_branch_of_pushedDown_punctured_cap visited=39676
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:04Z

[11] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03A_PushedBranchEngine.lean 19:23:01Z sha256=14ef36f937811d7f48472651085fa83fb61ff8f86bd57efdd669c5ec16db1619
     WALK root=Poincare4DModern.Core.swarm_oblig2B_pushed_capBranch_of_routes visited=50633
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:17Z

[12] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03B_RepairedAssembler.lean 19:23:04Z sha256=07b4dc4cf0e69d389d73412fd2841a48ff9ed106463c5da3329d0076429c4753
     WALK root=Poincare4DModern.Core.swarm_oblig2B_stage2_of_pushedDown_branches visited=54425
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:32Z

[13] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03B_RepairedAssembler.lean 19:23:04Z sha256=07b4dc4cf0e69d389d73412fd2841a48ff9ed106463c5da3329d0076429c4753
     WALK root=Poincare4DModern.Core.swarm_oblig2B_branchResolution_of_pushedRoutes visited=54398
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:32Z

[14] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers.lean 19:23:17Z sha256=1ad1ef0c5dd9efbe4614123792ec92b8522d57f5c89584508fcd3b073fd0a908
     WALK root=Poincare4DModern.Core.swarm_oblig2B_stage1_exactClear_within_eps visited=54654
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:26Z

[15] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers.lean 19:23:26Z sha256=1ad1ef0c5dd9efbe4614123792ec92b8522d57f5c89584508fcd3b073fd0a908
     WALK root=Poincare4DModern.Core.swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B visited=57677
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:37Z

[16] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers.lean 19:23:32Z sha256=1ad1ef0c5dd9efbe4614123792ec92b8522d57f5c89584508fcd3b073fd0a908
     WALK root=Poincare4DModern.Core.swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B visited=57941
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:43Z

[17] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal.lean 19:23:32Z sha256=160ad3d4b1d511208557ea243967a3c186d4c0e14799c2eeed17ab7fb657ccc8
     WALK root=Poincare4DModern.Core.swarm_oblig2B_repaired_routedSpec_of_embedded_subcaps visited=53790
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:46Z

[18] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal.lean 19:23:37Z sha256=160ad3d4b1d511208557ea243967a3c186d4c0e14799c2eeed17ab7fb657ccc8
     WALK root=Poincare4DModern.Core.swarm_oblig2B_torus_v4_canon_of_embedded_caps_via_repaired visited=57984
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 19:23:51Z
```

---

## 6. Exact Remaining Honest Geometric Roadmap to Unconditional `P1AStage4TorusAttachments_v4_canon`

With `hStage1` completely discharged and Obstructions 1–4 formally eliminated from the closer interface (`swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B`), **every remaining obstruction is genuine 4D geometric topology (BKKPR Prop. 16.2 Steps 2–4 + Obstruction 5)**:

1. **Outward Collar Re-Bend for A-Caps (Eliminating Obstruction 5A/5B)**:
   - On `basisA`, `swarmModelMeridianA` bends *inward* into `swarmModelStage.toThickened.thickening` (`R₁` decreasing). Either (a) re-bend each Stage-1 parallel A-subcap smoothly outward near `∂D²` inside its local `cornerChart` before puncturing, or (b) puncture out the explicit collar-collision annulus/points inside `SwarmOblig2BPushedCapRouteChoice.punctured` via a Stage-2 push-down.
2. **BKKPR Prop. 16.2 Step 2 & Step 3 Geometric Producer (`SwarmOblig2BPushedRoutedSpec`)**:
   - Perturb the Stage-1 parallel subcaps `F` (or original caps `Qv.capSmooth`) to have finite transverse self-/mutual-intersections and finite transverse intersections with own Stage-1 tori `(S1.T k).thickening` and `swarmRound2ExactDualCore Qv k (M_B k)`.
   - For each opposite-sign double point pair `(p, pair.inv p)` (or single transverse intersection to be pushed down), allocate a fresh mutually disjoint lifted parallel Clifford torus via `hFresh` and construct a smooth embedded 1D guide arc + framed `close3GuideBox` inside `Z_fill` (using 4D codimension-3 arc general position / `Tube4D_ArcRouting`), inhabiting `SwarmOblig2BPushedPunctureRoute` and `SwarmOblig2BPushedRoutedSpec`.
3. **BKKPR Prop. 16.2 Step 4 Round-2 Dual Separation (`SwarmRound2ExactCoreUpdateData S2_r1`)**:
   - Separate the resulting Round-2 top-cap 2D cores (and any inner-half hits of `M_B k` on Stage-1 tori or Stage-2 bodies) from `swarmRound2ExactDualCore Qv k (M_B' k)` by finite transverse push-offs via `Round2Prod_03`'s `swarm_round2Prod_exactCoreUpdate_of_diffeos`, `swarm_round2Prod_cap_push_point_along_arc`, and `swarm_round2Prod_capB_push_point_preserving_halfCollar`.
4. **Drop-In Seal**: Feed (1)–(3) directly into `Poincare4DModern.Core.swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B` to obtain an unconditional `Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon` with zero remaining hypotheses.
