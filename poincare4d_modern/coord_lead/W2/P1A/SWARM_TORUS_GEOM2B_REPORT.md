TOP THEOREM: `Poincare4DModern.Core.swarm_geom2B_torus_v4_canon_of_wideShell_oblig2B : (hOblig2B_wideShell : ...) → Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon` | REMAINING NAMED HYPOTHESES: **1 (`hOblig2B_wideShell` ONLY — `hStage1` DISCHARGED; Obstructions 1–4 & 6A/6B/6C ELIMINATED; Obstruction 5A/5B UNCONDITIONALLY SOLVED in `01B`/`01`/`02A`/`02B`/`02`/`05`; Obstruction 7 FORMALLY PROVED in `05`; constructive non-vacuity seal `Poincare4DModern.Core.swarm_geom2B_torus_v4_canon_of_embedded_caps_via_wideShell : hEmb → P1AStage4TorusAttachments_v4_canon`)** | STATUS: **FRONTIER #3 REMAINS OPEN / NOT ACCEPTED** (`Poincare4DModern/Accept/*` intentionally NOT created).

---

# Frontier #3 Genuine 4D Geometric Producer — Outward A-Cap Collar Re-Bend, Obstructions 6–7 Audit, Wide-Shell Tubing & BKKPR Prop. 16.2 Steps 2–4 Engines (`SwarmTorusGeom2B`)

- **Worker**: AGY #57
- **Target**: `Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon`
- **Exclusive Write Domain**:
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01A_Obstruction6Audit.lean` (407 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01B_OutwardScalarLemmas.lean` (769 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D.lean` (651 lines `< 700L`)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02A_SpliceProfile.lean` (719 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02B_SpliceRegularity.lean` (842 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02_OutwardSplice4D.lean` (774 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_03_WideShellTubing4D.lean` (890 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_03B_GlobalWideShellAssembler.lean` (882 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_04_Round1CassonStep2.lean` (835 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05_Step34AndCloser.lean` (746 lines)
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05B_NonVacuitySeal.lean` (822 lines)
  - `coord_lead/W2/P1A/SWARM_TORUS_GEOM2B_REPORT.md`
- **Build & Gate Status**: **11/11 modules (< 900 lines each; Module `01` 651 < 700 lines; 8,337 lines total) compiled with 0 errors, 0 file-local warnings, 0 `sorry`, 0 modified tracked files (`git diff --name-only` completely empty)**; **25/25 rooted `gate_file.sh` kernel gates PASSED** (`sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, axioms strictly subset of `[propext, Quot.sound, Classical.choice]`).

---

## 1. Gap-Ledger Summary (Anti-Stacking & Honesty Accounting)

1. **Starting State**:
   - AGY #52 (`SwarmTorusOblig2B_01..04B`) discharged `hStage1`, eliminated Obstructions 1–4, proved non-vacuity on embedded caps, diagnosed **Obstruction 5A/5B** (inward-bending `swarmModelMeridianA`), and exported `swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B (hOblig2B_routed : ...)`.
2. **Critical Honesty Findings (4 New Formal Obstructions Proved with 0 `sorry`)**:
   - Attempting to inhabit AGY #52's `SwarmOblig2BPushedRoutedSpec` directly with genuine non-embedded caps uncovered **Obstructions 6A, 6B, and 6C** (`01A_Obstruction6Audit.lean`): even after AGY #52's `close3HollowGuideBox` patch, `SwarmOblig2BPushedRoutedSpec` STILL mathematically forces every routed cap to be 2D-core-injective (`doublePoints = ∅`), pairwise-disjoint, missing `interior (S1.T k).thickening`, and missing every foreign `(S1.T l).thickening`!
   - Auditing Step-4 B-cap dual separation uncovered **Obstruction 7** (`05_Step34AndCloser.lean`): `normalStripMap α ρ` ALWAYS maps `v = (1, 0) ∈ D²` onto the full radius-`√2 / 64` boundary shell of `swarmModelStage.toThickened.thickening` (exact squared radial distance `2 / 64²` from `CliffordTorus 1`) completely independent of `α → 0` and `ρ → 0`. Hence `P1APreparedStage3Output_v4` (which asserts only 2D-core clearance `capB_int_disjoint_core`, without inner-half `{‖x‖ < 1/2}` 4D thickening clearance) cannot clear inner-half B-cap hits merely by shrinking `α, ρ → 0`.
3. **Genuine 4D Geometric Constructions Delivered (ZERO `sorry`, ZERO Opaque Stacking)**:
   - **Obstruction 5A/5B UNCONDITIONALLY SOLVED** (`01B`, `01`, `02A`, `02B`, `02`, `05`):
     - Constructed the explicit `C^∞` outward-bending model meridian A-cap `swarmOutwardMeridianA` (`01B`/`01`) matching `basisA` framing while leaving `swarmModelStage.toThickened.thickening` and ALL `swarmParTorusMap` strictly outward on `OpenD2`.
     - Constructed the `ε`-controlled `C^∞` outward collar splice `spOutA_spliceExtMap` / `swarm_geom2B_rebend_capA_outward` (`02A`/`02B`/`02`) taking ANY (possibly self-intersecting/crossing!) manifold A-cap matching `swarmModelMeridianA` on `{1/2 ≤ ‖p.1‖}`, preserving its inner `{‖u‖ ≤ 1/2}` 2D core verbatim, and bending `{1/2 ≤ ‖p.1‖ < 1}` strictly outward inside `cornerChart k` within `ε` of `spOutA_modelBodyPosZ3 ∪ swarmModelMeridianA '' {1/2 ≤ ‖q.1‖}` (strictly off `ModelWhitneyQuarter` where `z 3 = 0`).
     - Proved the **100% UNCONDITIONAL** Stage-1 + Outward-A outer-collar discharge (`swarm_geom2B_outwardA_parSubCap_collar_clear_stage1` in `05`): for EVERY `Qv`, `hLift`, `ε > 0`, and EVERY A-cap matching `swarmModelMeridianA` on `{1/2 ≤ ‖p.1‖}`, simultaneously emits an exact-dual-clear Stage-1 handoff `S1` within `ε` AND outward-rebent caps `C_out k` whose EVERY parallel subcap `(C_out k).swarmParSubCap` is 100% disjoint on `{1/2 ≤ ‖p.1‖ < 1}` from ALL Stage-1 bodies `(S1.T m).stage.toThickened.thickening` (`∀ m`), own `body.thickening`, and `swarmRound2ModelExactNeckAndSlab Qv k`!
   - **Obstructions 6A/6B/6C FORMALLY PROVED & COMPLETELY SOLVED** (`01A`, `03`, `03B`, `05`, `05B`):
     - Built the post-`y_min` compact wide-shell multi-puncture tubing engine (`03`: `SwarmGeom2BTransversePunctureRoute`, `wideShellEnv`, `swarm_geom2B_wideShell_prepare_and_build`, `swarm_geom2B_wideShell_capBranch_avoiding_closed`) that genuinely permits self-intersecting caps, pairwise transversely crossing caps, and own- and foreign-Stage-1 hits inside punctures.
     - Built the 3-phase global locally-finite wide-shell assembler (`03B`: `SwarmGeom2BWideShellChoice`, `SwarmGeom2BWideShellSpec`, `swarm_geom2B_branchResolution_of_wideShellSpec`) compiling directly into `SwarmOblig2BBranchResolution` and wired into `swarm_geom2B_torus_v4_canon_of_wideShell_oblig2B` (`05`).
     - Certified end-to-end constructive non-vacuity (`05B`: `swarm_geom2B_wideShellSpec_of_embedded_subcaps` and `swarm_geom2B_torus_v4_canon_of_embedded_caps_via_wideShell`) closing `P1AStage4TorusAttachments_v4_canon` strictly through `swarm_geom2B_torus_v4_canon_of_wideShell_oblig2B`.
   - **Genuine BKKPR Prop. 16.2 Steps 2, 3 & 4 4D Engines Built** (`04`, `05`):
     - `swarm_geom2B_tube_whitney_off_target_4d` (`04`): genuine 4D Whitney tubing along filled Whitney discs + transverse dual spheres `S` off a target cap `C'`, producing clean Whitney discs with zero `C'` intersections.
     - `swarm_geom2B_cancel_cap_pair_4d` (`04`): genuine 4D two-scale framed Whitney cancellation of an opposite-sign pair `{p₊, p₋}` between caps `A₀, B₀`, strictly preserving `{1/2 ≤ ‖p.1‖}` collar frames and algebraic balance on all remaining intersections (via `geom2B_isAlgebraicallyBalanced_congr`).
     - `geom2B_exists_local_pullback_germ` & `swarm_geom2B_wideShellRoute_of_guideChart_4d` (`04`): genuine 4D Inverse Function Theorem (`ContDiffAt.toOpenPartialHomeomorph`) constructor converting a framed embedded guide strip chart into a `SwarmGeom2BTransversePunctureRoute` directly into a fresh lifted parallel Clifford torus!
     - `swarm_geom2B_capB_multiPush_preserving_halfCollar` (`05`): finite-list composition of half-collar-preserving ambient diffeomorphisms (`Round2Prod_03`) for BKKPR Step-4 Round-2 B-cap separation.

---

## 2. Obstruction Audit & Resolution Ledger (Obstructions 5–7, All Kernel-Gated, 0 `sorry`)

| # | Target / Interface | Formal Theorem(s) | Exact Mathematical Diagnosis | Resolution Status |
| :-: | :--- | :--- | :--- | :--- |
| **5A / 5B** | `swarmModelMeridianA` collar on `basisA` (`Stage2Integration4D`, `Oblig2B_02`) | `swarm_geom2B_outwardMeridianA_open_disj_thickening`, `swarm_geom2B_outwardMeridianA_parSubCap_open_disj_parTorus` (`01`), `swarm_geom2B_rebend_capA_outward` (`02`), `swarm_geom2B_outwardA_parSubCap_collar_clear_stage1` (`05`) | `swarmModelMeridianA` bends inward (`R₁` decreasing) into `swarmModelStage.toThickened.thickening` and own `swarmParTorusMap`. Re-bending smoothly outward via `spOutA_ext ε` keeps the collar strictly in `{z 3 ≥ 1/64}` (strictly off `ModelWhitneyQuarter` where `z 3 = 0`) and outside radial radius `√2 / 64`. | **100% UNCONDITIONALLY SOLVED** (`01B`, `01`, `02A`, `02B`, `02`, `05`). |
| **6A** | `SwarmOblig2BPushedPunctureRoute.hHollowBox_disj_cap_far` (`Oblig2B_03A`, `03B`, `04A`) | `swarm_geom2B_pushedPunctureRoute_not_doublePoint`, `swarm_geom2B_pushedCapRouteChoice_core_injective` (`01A`) | Even though `close3HollowGuideBox` excludes `{x = 0}`, its 2D transverse slice `{x ≠ 0, y = 0}` spans the entire normal fiber `D² \ {0}` at `u_s`; a second sheet `C.disc.core u₂ = C.disc.core u₁` enters `E '' close3HollowGuideBox` at arbitrarily small `‖x‖ > 0` (`u₂' ≈ u₂`), contradicting `hHollowBox_disj_cap_far`! | **FORMALLY PROVED (`01A`) & SOLVED (`03`, `03B`, `05`)** via post-`y_min` compact `wideShellEnv` + normal thinning `C.thinNormal ρ' r₀`. |
| **6B** | `SwarmOblig2BPushedCapRouteChoice.hC_punc_lower` (`Oblig2B_03B`) | `swarm_geom2B_pushedCapRouteChoice_no_interior_lower_hit` (`01A`) | Because `hC_punc_lower` removes only finitely many isolated puncture points `(R j).u_s`, continuity of `C.disc.core` forces every open core point (including `u_s`) to miss `interior S_lower`, blocking interior own-Stage-1 push-downs. | **FORMALLY PROVED (`01A`) & SOLVED (`03`, `03B`, `05`)** via punctured-base collar `r_col` + punctured open core `hC_core_punc_lower` + compact `wideShellEnv`. |
| **6C** | `SwarmOblig2BPushedRoutedSpec.parBody_disj_foreign_stage1` & `parBodies_pw` (`Oblig2B_03B`, `04A`) | `swarm_geom2B_pushedRoutedSpec_no_foreign_stage1_hit`, `swarm_geom2B_pushedRoutedSpec_forces_embedded_disjoint_caps` (`01A`) | `SwarmOblig2BPushedCapRouteChoice.bodyEnv` includes the unpunctured full `Set.range C.disc.framing`, forbidding both pairwise-crossing caps and every foreign Stage-1 hit! | **FORMALLY PROVED (`01A`) & SOLVED (`03B`, `05`)** via 3-phase global locally-finite normal thinning in `SwarmGeom2BWideShellSpec` (`parBodies_core_pw`, `parBody_disj_foreign_stage1` on `puncturedCore ∪ tubesHollowEnv`). |
| **7** | `swarmParTorusMap` / `normalStripMap` radial depth vs `P1APreparedStage3Output_v4` (`SmoothGropeSurgeryAndKirby13_2`, `SwarmTorusParallelCopy4D`) | `swarm_geom2B_obstruction7_normalStripMap_full_radius`, `swarm_geom2B_obstruction7_liftedTorus_reaches_boundary_shell` (`05`) | At `v = torusBaseE0 = (1, 0) ∈ D²`, `normalStripMap α ρ v = (cos α, sin α)` has unit norm `1`, so `swarmParTorusMap sgn α ρ (torusThickMap θ φ e₀)` attains exact squared radial distance `(‖fst‖ - 1)² + (‖snd‖ - 1)² = 2 / 64²` (`dist ≥ √2 / 64`) from `CliffordTorus 1` — completely independent of `α, ρ → 0`! | **FORMALLY PROVED & DOCUMENTED (`05`)**: shrinking `α, ρ → 0` cannot bypass inner-half `{‖x‖ < 1/2}` B-cap thickening hits; Step-4 must push inner-half B-cap intersections off `body.thickening` / Stage-1 tori (via `Round2Prod_03` + `05` multi-push) or strengthen Stage-3. |

---

## 3. Deliverable File Inventory & Cryptographic Hashes

| Module | File | Lines | SHA-256 |
| :--- | :--- | ---: | :--- |
| `01A` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01A_Obstruction6Audit.lean` | 407 | `035b5f9960043733afa54c9256d1627129698bd3f172e234e3ef7cae133c61ff` |
| `01B` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01B_OutwardScalarLemmas.lean` | 769 | `dd35b5b0e4a937d08f500fd8b5182a7db46698762ebb724cca423ac7d59e4051` |
| `01` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D.lean` | 651 | `eab79a9f8c350ebb4ec34a6bc01e5d00d80ff1160476a56200307e306c48a2cc` |
| `02A` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02A_SpliceProfile.lean` | 719 | `916a564e59239aec05b90ce5fdcf26265fdf343ee160db1da31e4916619ac0ec` |
| `02B` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02B_SpliceRegularity.lean` | 842 | `0befd0bce7b53c66a138df1d64669859be88d5021b4d3bd37a45ab5094ae74f4` |
| `02` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02_OutwardSplice4D.lean` | 774 | `91484990c9c3dea0a6e24b7441b70044daba19cb51fa3c8cecdadf4623a6133f` |
| `03` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_03_WideShellTubing4D.lean` | 890 | `45173031d6bc86fab812d878771079f50ee58fada6631c2d6f8cb05de5bcfeb2` |
| `03B` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_03B_GlobalWideShellAssembler.lean` | 882 | `9aac85d8210edaed731d39fadd0f2809e6fb95610b04d088a27d59a62eb44d51` |
| `04` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_04_Round1CassonStep2.lean` | 835 | `942baf36a39ebd08dc405622bb8b4356d8b6b653f9ea4aec01b6360b0bf002a9` |
| `05` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05_Step34AndCloser.lean` | 746 | `e638db56e496cdc800debc8de7cc7dc9743d5db5a2c83cf6cfbf7a1923187543` |
| `05B` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05B_NonVacuitySeal.lean` | 822 | `99b24b15218ca54228cc4953c42773b3982f6ec8f672387511aa5f2b42c26314` |
| **Total** | **11 modular Lean 4 files (all < 900 lines; `01` < 700 lines)** | **8,337** | — |

---

## 4. Exported Theorem & Definition Inventory

- **Module `01A` (`01A_Obstruction6Audit.lean`)**:
  - `swarm_geom2B_pushedPunctureRoute_not_doublePoint`, `swarm_geom2B_pushedCapRouteChoice_core_injective`
  - `swarm_geom2B_pushedCapRouteChoice_no_interior_lower_hit`
  - `swarm_geom2B_pushedRoutedSpec_no_foreign_stage1_hit`, `swarm_geom2B_pushedRoutedSpec_forces_embedded_disjoint_caps`
- **Module `01B` (`01B_OutwardScalarLemmas.lean`)**:
  - `swarmOutwardMeridianAExt`, `outA_polar2D_bij`, Jacobian positivity & radial norm bounds
- **Module `01` (`01_OutwardCapA4D.lean`)**:
  - `swarmOutwardMeridianAExt_bijective_fderiv`, `swarmOutwardMeridianA`
  - `swarm_geom2B_outwardMeridianA_open_disj_thickening`, `swarm_geom2B_outwardMeridianA_parSubCap_open_disj_parTorus`
  - `swarm_geom2B_outwardMeridianA_clearances`, `swarm_geom2B_capA_outwardCollar_disj_ownBody_and_parTorus`
- **Module `02A` (`02A_SpliceProfile.lean`)**:
  - `spOutA_ext`, `spOutA_rhoEff_bounds`, `spOutA_ext_open_norm_sq_gt`, `spOutA_ext_eq_inner`, `spOutA_ext_eq_boundary`
- **Module `02B` (`02B_SpliceRegularity.lean`)**:
  - `spOutA_ext_near_stage_or_meridianA`, `spOutA_det_pos`, `spOutA_ext_bijective_fderiv`
- **Module `02` (`02_OutwardSplice4D.lean`)**:
  - `spOutA_modelBodyPosZ3`, `spOutA_ext_z3_gt`, `spOutA_ext_near_posZ3_or_meridianA`
  - `spOutA_spliceExtMap`, `swarm_geom2B_rebend_capA_outward`
- **Module `03` (`03_WideShellTubing4D.lean`)**:
  - `SwarmGeom2BTransversePunctureRoute`, `.wideShellEnv`, `geom2B_exists_thinNormal_disj_closed`, `geom2B_exists_collar_disj_closed`, `geom2B_exists_thinNormal_pair_disj`
  - `swarm_geom2B_wideShell_prepare_and_build`, `swarm_geom2B_wideShell_capBranch_avoiding_closed`
- **Module `03B` (`03B_GlobalWideShellAssembler.lean`)**:
  - `SwarmGeom2BWideShellChoice` (`.embedded` / `.widePunctured`), `.prepare`
  - `SwarmGeom2BWideShellSpec`, `swarm_geom2B_branchResolution_of_wideShellSpec`
- **Module `04` (`04_Round1CassonStep2.lean`)**:
  - `swarm_geom2B_tube_whitney_off_target_4d`, `swarm_geom2B_cancel_cap_pair_4d`
  - `geom2B_exists_local_pullback_germ`, `swarm_geom2B_wideShellRoute_of_guideChart_4d`
- **Module `05` (`05_Step34AndCloser.lean`)**:
  - `swarm_geom2B_obstruction7_normalStripMap_full_radius`, `swarm_geom2B_obstruction7_liftedTorus_reaches_boundary_shell`
  - `swarm_geom2B_bodyPosZ3_union_closed_and_whitney_clear`, `swarm_geom2B_outwardA_parSubCap_collar_clear_stage1`
  - `swarm_geom2B_capB_multiPush_preserving_halfCollar`, `swarm_geom2B_torus_v4_canon_of_wideShell_oblig2B`
- **Module `05B` (`05B_NonVacuitySeal.lean`)**:
  - `swarm_geom2B_wideShellSpec_of_embedded_subcaps`, `swarm_geom2B_torus_v4_canon_of_embedded_caps_via_wideShell`

---

## 5. Verbatim Rooted Kernel Gates (`coord_lead/tools/gate_file.sh` — 25/25 PASSED)

All 25 flagship roots across all 11 modules passed `GATE_SCRATCH=/tmp/gate_torus_geom2b coord_lead/tools/gate_file.sh <file> <root> .lake/build/lib/lean` with `exit=0`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, and axioms strictly `[propext, Quot.sound, Classical.choice]`:

```text
[01] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01A_Obstruction6Audit.lean 22:19:07Z sha256=035b5f9960043733afa54c9256d1627129698bd3f172e234e3ef7cae133c61ff
     WALK root=Poincare4DModern.Core.swarm_geom2B_pushedPunctureRoute_not_doublePoint visited=49745
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:16Z

[02] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01A_Obstruction6Audit.lean 22:19:07Z sha256=035b5f9960043733afa54c9256d1627129698bd3f172e234e3ef7cae133c61ff
     WALK root=Poincare4DModern.Core.swarm_geom2B_pushedCapRouteChoice_no_interior_lower_hit visited=49755
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:16Z

[03] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01A_Obstruction6Audit.lean 22:19:07Z sha256=035b5f9960043733afa54c9256d1627129698bd3f172e234e3ef7cae133c61ff
     WALK root=Poincare4DModern.Core.swarm_geom2B_pushedRoutedSpec_forces_embedded_disjoint_caps visited=53819
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:16Z

[04] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01B_OutwardScalarLemmas.lean 22:21:44Z sha256=dd35b5b0e4a937d08f500fd8b5182a7db46698762ebb724cca423ac7d59e4051
     WALK root=Poincare4DModern.Core.outA_polar2D_bij visited=32290
     WALK axioms=[Quot.sound, Classical.choice, propext]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:21:58Z

[05] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D.lean 22:19:07Z sha256=eab79a9f8c350ebb4ec34a6bc01e5d00d80ff1160476a56200307e306c48a2cc
     WALK root=Poincare4DModern.Core.swarm_geom2B_outwardMeridianA_open_disj_thickening visited=39615
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:21Z

[06] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D.lean 22:19:16Z sha256=eab79a9f8c350ebb4ec34a6bc01e5d00d80ff1160476a56200307e306c48a2cc
     WALK root=Poincare4DModern.Core.swarm_geom2B_outwardMeridianA_parSubCap_open_disj_parTorus visited=46265
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:32Z

[07] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D.lean 22:19:16Z sha256=eab79a9f8c350ebb4ec34a6bc01e5d00d80ff1160476a56200307e306c48a2cc
     WALK root=Poincare4DModern.Core.swarm_geom2B_capA_outwardCollar_disj_ownBody_and_parTorus visited=49908
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:32Z

[08] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02A_SpliceProfile.lean 22:21:44Z sha256=916a564e59239aec05b90ce5fdcf26265fdf343ee160db1da31e4916619ac0ec
     WALK root=Poincare4DModern.Core.spOutA_ext_open_norm_sq_gt visited=30459
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:21:59Z

[09] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02B_SpliceRegularity.lean 22:19:16Z sha256=0befd0bce7b53c66a138df1d64669859be88d5021b4d3bd37a45ab5094ae74f4
     WALK root=Poincare4DModern.Core.spOutA_ext_near_stage_or_meridianA visited=39528
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:55Z

[10] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02B_SpliceRegularity.lean 22:19:21Z sha256=0befd0bce7b53c66a138df1d64669859be88d5021b4d3bd37a45ab5094ae74f4
     WALK root=Poincare4DModern.Core.spOutA_ext_bijective_fderiv visited=34736
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:59Z

[11] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_02_OutwardSplice4D.lean 22:19:32Z sha256=91484990c9c3dea0a6e24b7441b70044daba19cb51fa3c8cecdadf4623a6133f
     WALK root=Poincare4DModern.Core.swarm_geom2B_rebend_capA_outward visited=50086
     WALK axioms=[Quot.sound, propext, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:44Z

[12] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_03_WideShellTubing4D.lean 22:19:32Z sha256=45173031d6bc86fab812d878771079f50ee58fada6631c2d6f8cb05de5bcfeb2
     WALK root=Poincare4DModern.Core.swarm_geom2B_wideShell_prepare_and_build visited=50651
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:19:48Z

[13] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_03_WideShellTubing4D.lean 22:20:15Z sha256=45173031d6bc86fab812d878771079f50ee58fada6631c2d6f8cb05de5bcfeb2
     WALK root=Poincare4DModern.Core.swarm_geom2B_wideShell_capBranch_avoiding_closed visited=50652
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:32Z

[14] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_03B_GlobalWideShellAssembler.lean 22:20:15Z sha256=9aac85d8210edaed731d39fadd0f2809e6fb95610b04d088a27d59a62eb44d51
     WALK root=Poincare4DModern.Core.swarm_geom2B_branchResolution_of_wideShellSpec visited=54483
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:47Z

[15] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_04_Round1CassonStep2.lean 22:20:15Z sha256=942baf36a39ebd08dc405622bb8b4356d8b6b653f9ea4aec01b6360b0bf002a9
     WALK root=Poincare4DModern.Core.swarm_geom2B_tube_whitney_off_target_4d visited=51183
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:28Z

[16] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_04_Round1CassonStep2.lean 22:20:15Z sha256=942baf36a39ebd08dc405622bb8b4356d8b6b653f9ea4aec01b6360b0bf002a9
     WALK root=Poincare4DModern.Core.swarm_geom2B_cancel_cap_pair_4d visited=40397
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:27Z

[17] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_04_Round1CassonStep2.lean 22:20:27Z sha256=942baf36a39ebd08dc405622bb8b4356d8b6b653f9ea4aec01b6360b0bf002a9
     WALK root=Poincare4DModern.Core.swarm_geom2B_wideShellRoute_of_guideChart_4d visited=49800
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:38Z

[18] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05_Step34AndCloser.lean 22:20:28Z sha256=e638db56e496cdc800debc8de7cc7dc9743d5db5a2c83cf6cfbf7a1923187543
     WALK root=Poincare4DModern.Core.swarm_geom2B_obstruction7_normalStripMap_full_radius visited=44071
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:38Z

[19] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05_Step34AndCloser.lean 22:20:32Z sha256=e638db56e496cdc800debc8de7cc7dc9743d5db5a2c83cf6cfbf7a1923187543
     WALK root=Poincare4DModern.Core.swarm_geom2B_obstruction7_liftedTorus_reaches_boundary_shell visited=49689
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:43Z

[20] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05_Step34AndCloser.lean 22:21:44Z sha256=e638db56e496cdc800debc8de7cc7dc9743d5db5a2c83cf6cfbf7a1923187543
     WALK root=Poincare4DModern.Core.swarm_geom2B_bodyPosZ3_union_closed_and_whitney_clear visited=49093
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:21:56Z

[21] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05_Step34AndCloser.lean 22:20:38Z sha256=e638db56e496cdc800debc8de7cc7dc9743d5db5a2c83cf6cfbf7a1923187543
     WALK root=Poincare4DModern.Core.swarm_geom2B_outwardA_parSubCap_collar_clear_stage1 visited=56243
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:51Z

[22] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05_Step34AndCloser.lean 22:20:38Z sha256=e638db56e496cdc800debc8de7cc7dc9743d5db5a2c83cf6cfbf7a1923187543
     WALK root=Poincare4DModern.Core.swarm_geom2B_capB_multiPush_preserving_halfCollar visited=31770
     WALK axioms=[Quot.sound, propext, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:48Z

[23] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05_Step34AndCloser.lean 22:20:43Z sha256=e638db56e496cdc800debc8de7cc7dc9743d5db5a2c83cf6cfbf7a1923187543
     WALK root=Poincare4DModern.Core.swarm_geom2B_torus_v4_canon_of_wideShell_oblig2B visited=57984
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:20:57Z

[24] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05B_NonVacuitySeal.lean 22:20:48Z sha256=99b24b15218ca54228cc4953c42773b3982f6ec8f672387511aa5f2b42c26314
     WALK root=Poincare4DModern.Core.swarm_geom2B_wideShellSpec_of_embedded_subcaps visited=53876
     WALK axioms=[Classical.choice, propext, Quot.sound]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:21:07Z

[25] == gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGeom2B_05B_NonVacuitySeal.lean 22:20:48Z sha256=99b24b15218ca54228cc4953c42773b3982f6ec8f672387511aa5f2b42c26314
     WALK root=Poincare4DModern.Core.swarm_geom2B_torus_v4_canon_of_embedded_caps_via_wideShell visited=58028
     WALK axioms=[propext, Quot.sound, Classical.choice]
     WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
     exit=0 22:21:08Z
```

---

## 6. Exact Remaining Honest Geometric Roadmap to Unconditional `P1AStage4TorusAttachments_v4_canon`

With `hStage1` discharged, Obstructions 1–4 & 6A/6B/6C eliminated, Obstruction 5A/5B unconditionally solved (`01`–`02` + `05`), and the local 4D geometric engines built (`03`–`05B`), **exactly two global geometric assembly pieces remain** to inhabit `hOblig2B_wideShell` unconditionally into `Poincare4DModern.Core.swarm_geom2B_torus_v4_canon_of_wideShell_oblig2B`:

1. **Global Locally-Finite Round-1 Sequencing Loop (`SwarmGeom2BWideShellSpec`)**:
   - Start from the unconditional Stage-1 + outward-rebent A-cap bundle emitted by `swarm_geom2B_outwardA_parSubCap_collar_clear_stage1` (`05`, automatically discharging `hC_collar_lower` at `r_col = 1/2` on all A- and B-caps!).
   - Run a locally-finite transfinite / countable-exhaustion loop over `Qv.Q.S.κ` sequencing:
     1. General-position transversality of the selected parallel subcaps against each other, Stage-1 bodies, and `Z_fill` (fixing `{1/2 ≤ ‖p.1‖}`);
     2. Iterated finite opposite-sign pair cancellation via `swarm_geom2B_tube_whitney_off_target_4d` + `swarm_geom2B_cancel_cap_pair_4d` (`04`) using filling discs in `Z_fill` and first spheres `S k` (`Oblig2B_02`);
     3. Codimension-3 embedded 1D guide-arc routing (`Tube4D_ArcRouting`) from each remaining transverse self-/cross-/Stage-1 intersection to fresh mutually disjoint parallel Clifford tori allocated by `hFresh`, wrapped into `SwarmGeom2BTransversePunctureRoute` via `swarm_geom2B_wideShellRoute_of_guideChart_4d` (`04`), assembling `SwarmGeom2BWideShellSpec`.
2. **Step-4 Round-2 Dual Separation Overcoming Obstruction 7 (`SwarmRound2ExactCoreUpdateData S2_r1`)**:
   - Because Obstruction 7 (`05`) proves that `swarmParTorusMap` reaches radial distance `√2 / 64` regardless of `α, ρ → 0`, any inner-half `{‖x‖ < 1/2}` intersections of `M_B k` with Stage-1 tori, Stage-2 bodies, or top-cap cores must be eliminated either by:
     - (a) Ambient half-collar-preserving finite push-offs (`swarm_round2Prod_capB_push_point_preserving_halfCollar` + `swarm_geom2B_capB_multiPush_preserving_halfCollar` in `05` + `swarm_round2Prod_exactCoreUpdate_of_diffeos`) using codimension-3 guiding arcs off the 2D cores and Stage-1 tori, OR
     - (b) Ensuring inner-half B-cap clearance from `body.thickening` upstream in Stage-3 (`P1APreparedStage3Output_v4` / `v5`), after which `swarm_geom2B_capB_multiPush_preserving_halfCollar` + `Round2Prod_03` clears all remaining top-cap cores.
3. **Final Unconditional Seal**: Feed (1) and (2) directly into `Poincare4DModern.Core.swarm_geom2B_torus_v4_canon_of_wideShell_oblig2B` to close `Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon` with zero remaining hypotheses.
