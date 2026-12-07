# AGY #69 — Frontier #2 Final M2 Direct Adaptation Report (`SwarmV5FinalM2_*`)

**Status:** **COMPLETE & ROOT-GATED** — All 12 modules compiled (every file strictly `< 900` lines, `7,177` lines total, `0` `sorry`/`admit`/custom `axiom`/`unsafe`/`partial`/`native_decide`/`implemented_by`/`opaque`/anonymous `instance`), all 14 flagship theorems root-gated via `coord_lead/tools/gate_file.sh` with `exit=0`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, and standard axioms `[propext, Classical.choice, Quot.sound]`. Zero frozen, tracked, or peer files edited (`git diff --name-only` is empty).

---

## 1. Executive Summary & Headline Theorems

Per `coord_lead/W2/CLAUDE_LEAD_MSG_06.md` §§1–3, this suite adapts compiled geometric construction lemmas directly onto `#66`'s 4th & final frozen Frontier #2 specification (`SwarmV5BaseR3_02A_UnifiedSpec4D.lean` & `02_UnifiedBaseAndM14D.lean`), **without** invoking any vacuous `SwarmW13M1PreSymFamily`-based theorem and **without** editing any frozen file:

1. **Unconditional Non-Vacuous Master Closure (`04_FinalM2Closer4D.lean`)**:
   - **`Poincare4DModern.Core.swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3`** (`visited=61239`, `exit=0`):
     `SwarmV5FinalM3Hyp → P1AWhitneyCompletionHyp_v5_canon` — **0 Base/M1/M2 hypotheses, 0 edits to frozen files!**
   - **`Poincare4DModern.Core.swarmV5FinalM2_exists_base_m1_m2`** (`visited=60841`, `exit=0`):
     `∀ η_fill P A, ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb), Nonempty (SwarmV5FinalM2 fb pre)` — unconditional inhabitation of `#66`'s exact frozen `(Base, M1, M2)` triple with `0` extra hypotheses!
   - **`Poincare4DModern.Core.swarmV5FinalM2_exists_reparam_of_clearances`** (`visited=54955`, `exit=0`):
     Given any `(fb, pre)` with the 3 `Part6A3` clearances `(hM_neck0, hW_neck0, hM_forRib)` (no `northPoleClear`, no `ribBox_closed_avoid_*`), reparameterizes `MB_par` on `Metric.ball 0 (1 / 8)` to produce `∃ pre' : SwarmV5FinalM1Pre fb, Nonempty (SwarmV5FinalM2 fb pre')`.
   - **`Poincare4DModern.Core.swarmV5FinalM2_exists_of_clearances`** (`visited=54678`, `exit=0`):
     Minimal-clearance direct M2 existence `Nonempty (SwarmV5FinalM2 fb pre)` from `(hNP : SwarmW13Part2CNorthPoleClear fb pre, hM_neck0, hW_neck0, hM_forRib)` (zero `ribBox_closed_avoid_*` needed because Stage 1 `03B` uses `Part6C2b`'s `ball 0 2` finish).
   - **`Poincare4DModern.Core.swarmV5FinalM2_exists_of_part6C_extra`** (`visited=54685`, `exit=0`):
     Specialization to `SwarmW13Part2CNorthPoleClear fb pre` + `SwarmW09CFinalM1Extra fb pre`.
   - **`Poincare4DModern.Core.swarmV5FinalM2_exists_of_extraClear`** (`visited=54687`, `exit=0`):
     Specialization to Module `01`'s `SwarmV5FinalM1ExtraClear fb pre`.

2. **Formal Obstruction Against Arbitrary Universal `SwarmV5FinalM2Hyp` (`01B_NorthPoleObstruction4D.lean`)**:
   - **`Poincare4DModern.Core.swarmV5FinalM2_northPole_sign_obstruction`** (`visited=52550`, `exit=0`)
   - **`Poincare4DModern.Core.swarmV5FinalM2_northPole_oddHit_obstruction`** (`visited=52556`, `exit=0`)
   - **Root cause**: `SwarmV5FinalM2.sym_pair_fill_{U,sym}` computes signs using `swarmV5SphereCoreAt S u`, which uses the Householder reflection `sphereReflectTo u` (`det = -1` for every `u ≠ northPoleS2`, `det = +1` **only** at `u = northPoleS2 = symCapBPoint 0 true`). Any two `SwarmW13SymContractionSphere`s sharing `(C, M_A, M_B, ε, η_M)` share `.sphere.core`. Thus whenever all 4 parallel cap sheets have zero net intersection with `U l b` while the normal arc at `u = 0` of `+MB_par k` hits `U l b` with nonzero net sign (e.g., odd multiplicity), `IsEmpty (SwarmV5FinalM2 fb pre)`. (Independently confirmed by peer `#48 v2` in `Part2C0c1` and `#20 v5` in `Part6C1`.)
   - **Minimal spec fix if Lead ever wants literal universal `∀ fb pre, Nonempty (SwarmV5FinalM2 fb pre)`** (frozen files were NOT modified): either replace `swarmV5SphereCoreAt` with `sphereLocalCoreMap4D` in `sym_pair_fill_{U,sym}`, or add `SwarmV5FinalNorthPoleClear fb pre` to `SwarmV5FinalM1Pre`.
   - **Unconditional bypass on frozen types (`04B1` + `04B2` + `04B`)**: radial-shift diffeomorphism `τ_{a_k}(u) = u + bump(u) • a_k` supported strictly inside `Metric.ball 0 (1 / 8) ⊂ Metric.ball 0 (3 / 16)` translates a generic non-hit point `a_k ∈ Metric.ball 0 rad \ Bad_k` to `0`, preserving every `SwarmV5FinalM1Pre` field including `hMB_col` (`3 / 16 ≤ ‖p.1‖`), exact framing range, strict `HasControlDiameter r η_fill` on Clause-6 discs (via compact thickening + collar gluing), and `build_sym` (preserving the exact same `S.η` via a 2-open-set cover `{1 / 256 < symRadSqB p.1}` and `{symRadSqB p.1 < 1 / 128}`). This yields unconditional `swarmV5FinalM2_exists_base_m1_m2` and `swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3` on `#66`'s exact frozen specification!

---

## 2. Explicit Habitability & Non-Vacuity Ledger

- **Frozen specification habitability witness (`#66`)**:
  `Poincare4DModern.Core.swarmV5Final_exists_base_and_m1` (`SwarmV5BaseR3_02_UnifiedBaseAndM14D.lean`, `visited=59,704`, `0` extra hypotheses).
- **Frozen Base + M1 + Extra Clearances witness (`#20 v5`, imported read-only)**:
  `Poincare4DModern.Core.swarmW09C_exists_finalBase_m1_extra` (`SwarmWhitney09C_Part6C2a_FinalM1ExtraWitness4D.lean`, `0` extra hypotheses).
- **Unconditional Base + M1 + M2 witness (this report, `#69`)**:
  `Poincare4DModern.Core.swarmV5FinalM2_exists_base_m1_m2` (`SwarmV5FinalM2_04_FinalM2Closer4D.lean`, `visited=60841`, `0` extra hypotheses) — proves simultaneously that `SwarmV5FinalBase`, `SwarmV5FinalM1Pre`, AND `SwarmV5FinalM2` are jointly inhabited for every `(η_fill, M, r, K, ι, P, A)`.
- **Vacuous predecessors NOT invoked**:
  `#48`'s `swarmW13_exists_m2_pushedWhitney` (`visited=54,056`) and `#64`'s `swarmV5M2_exists_pushedWhitney_of_ownBodyClear` (`visited=54,076`) are vacuous because their input `SwarmW13M1PreSymFamily` is empty on nonempty `κ` (`swarmW09C_isEmpty_m1PreSymFamily_of_nonempty`, `visited=54,221`). Verified via grep across all 12 `SwarmV5FinalM2_*.lean` files: **0 code references** to `swarmW13_exists_m2_pushedWhitney`, `swarmV5M2_exists_pushedWhitney_of_ownBodyClear`, `SwarmW13M2Hyp_bodyClear`, or `SwarmW13M1PreSymFamily` (only a disclaimer inside the module docstring of `04_FinalM2Closer4D.lean`).

---

## 3. Module Inventory, Line Counts & SHA-256 Checksums

All files under `Poincare4DModern/Core/`, strictly `< 900` lines each, with compiled `.olean` artifacts in `.lake/build/lib/lean/Poincare4DModern/Core/`:

| Module (`BKKPR15_16Stage4_SwarmV5FinalM2_*.lean`) | Lines | SHA-256 | Role |
| :--- | ---: | :--- | :--- |
| `01_AdapterAudit4D.lean` | 465 | `624bfe1159c5cbe880b6778b32429380b6f22e5099e61319dbed459822673841` | Full field audit, thinning wrapper, `SwarmV5FinalM2Sublemmas`, `swarmV5FinalM2_of_sublemmas`, `SwarmV5FinalNorthPoleClear`, `SwarmV5FinalM1ExtraClear` |
| `01B_NorthPoleObstruction4D.lean` | 898 | `1ff5f6f65c88c31ac86b435a6dbf59878562c477bbfa7fd50d54300fdd3612bb` | Formal `northPoleS2` Householder sign-flip & odd-hit `IsEmpty (SwarmV5FinalM2 fb pre)` obstructions |
| `02A_CurveAvoidance4D.lean` | 371 | `a14a1343ec3d985c610c716094cee5f9dd96f64eb1d4aa50b435629b396163a6` | Fixed-compact collar-shear avoidance of finitely many smooth 1D curves in 4D (`swarmV5FinalM2_disc_avoid_finite_curves_fixCompact`) |
| `02_Step0CleanW4D.lean` | 607 | `ab3a1f1061f4846cc684346d2968cfe367cf3a9634395a746d41928bc13602e3` | Step 0 Whitney disc cleaning (`W₀ ↦ W₁`) outside `cornerChart '' closedBall 0 4 ∪ band` (`swarmV5FinalM2_exists_step0CleanW`) |
| `03A_Stage1Setup4D.lean` | 539 | `c4ed4450906f19a3301104282c1f12cbf38803e86f940febb5a9123a57643ed2` | Stage 1 local single-hit setup & avoidance sets (`swarmV5FinalM2_exists_stage1LocalSetup`) |
| `03B_Stage1Push4D.lean` | 891 | `f106ff83ef8ad775db6349d1e7e662af6193b2515905ef2533e427d2c765f6aa` | Multi-sphere ribbon push-off (`W₁ ↦ W₂`) with `ball 0 2` finish, prescribed `ε_max`, `pre.build_sym`, `hW₂_env_small_fine` (`swarmV5FinalM2_exists_stage1Push`) |
| `04A1_Stage2Setup4D.lean` | 470 | `4ece81ede2a6d4d9b46bd05324f3b5d0f1013c857760bbc7f2da6902f4f1586c` | Stage 2 finiteness of `U` self-dp / segment endpoints, `ClosedAvoid`, inductive state `SwarmV5FinalStage2State` |
| `04A_Stage2CrossGeneric4D.lean` | 804 | `50c9ab0eab6fa903c7041279ca32f8d6005c1fe5cf7fe762ae8b4084e00ba84f` | Stage 2 induction: `swarmV5FinalUSegSet` curve avoidance + 3 fixed-compact transversality steps (`swarmV5FinalM2_exists_stage2W`) |
| `04B1_RadialShiftDiffeo4D.lean` | 732 | `3cb8f7479d8d41816555478db2eeb738a264c0f241095d030b96acdb309f38ba` | `C^∞` radial-shift diffeomorphism on `ball 0 (1 / 8)`, sign preservation, thickening diameter lemma, collar gluing for `whitneySegLoop` |
| `04B2_SymSphereReparam4D.lean` | 454 | `cf3c2b1c9b41b8967d78d275b3336a7c802ab34dafeebb8830f2d5e4f1e8f676` | Upgrades `SwarmW13SymContractionSphere` under `MB_par` reparam preserving `S.η` (`swarmV5FinalM2_reparam_symSphere`) |
| `04B_ReparamNorthPole4D.lean` | 709 | `938e9475c9058a9eb46477cf18eaa9e66b35787413ceab6969ac98f490b45283` | Full `SwarmV5FinalM1Pre` reparameterization discharging `SwarmV5FinalNorthPoleClear` & `SwarmW13Part2CNorthPoleClear` (`swarmV5FinalM2_reparam_MB_northPoleClear`) |
| `04_FinalM2Closer4D.lean` | 237 | `d0b799e36addc327dd43037ddb164be80d875abd69850ec41e67e5dfe1c5918c` | Master closer (`swarmV5FinalM2_exists_of_clearances`, `_of_extraClear`, `_of_part6C_extra`, `_reparam_of_clearances`, `_exists_base_m1_m2`, `_p1aWhitneyCompletionHyp_v5_canon_of_M3`) |
| **Total** | **7,177** | — | **12/12 files `< 900` lines, `HYGIENE_HITS: 0`** |

*(Note: minor non-blocking linter/deprecation warnings remain only in `01B` — 2 `if_pos`/`if_neg` + 1 `ring` note — and `04A1` — 6 `dif_pos`/`dif_neg` + 1 `unusedSectionVars` note. All other 10 modules compile with 0 warnings.)*

---

## 4. Reused Compiled Lemmas vs. Newly Proved / Adapted Sub-Parts

### (a) Reused Compiled Lemmas (Imported Read-Only, Zero Rebuilds)

- **From `#64` (`SwarmV5M2Push_01..04`, 23 lemmas)**:
  - Fixed-compact collar-shear & transversality engines: `swarmV5M2_disc_make_transverse_fixCompact`, `swarmV5M2_disc_make_self_transverse_fixCompact`, `swarmV5M2_disc_eliminate_bad_self_dp_fixCompact`, `swarmV5M2_collar_stability_self`, `swarmV5M2_smoothCutoff_avoid_compact`, `swarmV5M2_fderiv_smul_const_norm_le`.
  - Compact/closed avoidance & C⁰ stability: `swarmV5M2_compact_avoid_closed_of_c0_small`, `swarmV5M2_compact_compl_disjoint_of_c0_small`, `swarmV5M2_disc_tube_avoid_closed_univ`, `swarmV5M2_exists_eps_avoid_symCore_on_compact`.
  - Local finiteness, finiteness & symmetry helpers: `swarmV5M2_locallyFinite_finite_inter_compact`, `swarmV5M2_finite_transverse_disc_hits`, `swarmV5M2_finset_fold_min_pos`, `swarmV5M2_fin_add_cases`, `swarmV5M2_isManifoldTransverseAt_symm`, `swarmV5M2_transverseSign_ne_zero_symm`, `swarmV5M2_disc_extMap_core_eq`.
  - Symmetric contraction model helpers: `swarmV5M2_sphereCoreAt_symHitPole_evEq`, `swarmV5M2_symCore_eq_zero_of_abs_le`, `swarmV5M2_symCore_mem_closedBall2`, `swarmV5M2_symFlat_core_avoid_rib_pole`, `swarmV5M2_symFlat_core_mem_ball4`, `swarmV5M2_symSphere_core_cases`.
- **From `#48` & `#48 v2` (`SwarmWhitney13_Part1A..1F`, `Part2A`, `Part2C0c1`, `Part2C0c3`, 12 named `swarmW13_*` lemmas + `Part1A/1B` primitives)**:
  - Ribbon push-off & thinning: `swarmW13_exists_singleHit_stage01`, `swarmW13_thin_symContractionSphere`, `swarmW13_thin_disc_in_balls`, `swarmW13_piecewise_diffeo_disc`, `swarmW13_disc_tube_avoid_closed_on_closedD2`, `swarmW13_exists_eps_avoid_neck`.
  - Control diameter & local finiteness: `swarmW13_hasControlDiameter_starUnion3`, `swarmW13_locallyFinite_starUnion`.
  - Sphere core & small-`ε` stability/ribbon fills (read-only `Part2C0c1`/`Part2C0c3`): `swarmW13_sphereCoreAt_eq_of_core_eq`, `swarmW13_part2C_Mpar_disj_bodyObs`, `swarmW13_part2C_sign_swap`, `swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill` (producing `SwarmW13Part2CSymStabilityOutput` with exact `sym_transverse_U_caps`, `sym_transverse_sym`, `sym_pair_fill_U_reflect`, `sym_pair_fill_sym_reflect`).
  - Model primitives (`Part1A`/`Part1B`/`Part1F`): `contDiff_symCapArgB`, `symLiftExt`, `symCapArgB`, `symRadSqA/B`, `contDiff_symRadSqA/B`, `sphereS2_of_symRadSqB_le`, `symRadSq_disjoint`, `symHitPole`, `symCore`, `symNeckSet`, `symRibBoxA/B`, `symSign`, `symSignSmooth`, `swarmClamp2D`.
- **From `#20 v5` (`SwarmWhitney09C_Part6A3`, `Part6C2a`, `Part6C2b`, 6 lemmas)**:
  - `ball 0 2` single-hit ribbon finishes: `swarmW09C_singleHit_finishA_ball2`, `swarmW09C_singleHit_finishB_ball2`.
  - Universal model/ribbon boxes: `swarmW09C_isCompact_symCoreUnivBox`, `swarmW09C_symCoreUnivBox_subset_ball2`, `swarmW09C_symModel_mem_symCoreUnivBox`, `swarmW09CSymRibUnivBox`.
  - Unconditional extra-clearance witness: `swarmW09C_exists_finalBase_m1_extra`, `SwarmW09CFinalM1Extra`.
- **From `#66` (`SwarmV5BaseR3_02A`/`02`)**:
  - `SwarmV5FinalBase`, `SwarmV5FinalM1Pre`, `SwarmV5FinalM2`, `SwarmV5FinalM3Hyp`, `SwarmV5FinalSymSphereFamily`, `swarmV5FinalUCore`, `swarmV5FinalUSegSet`, `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`.

### (b) Newly Proved / Adapted Sub-Parts (`SwarmV5FinalM2_*`)

1. **`01_AdapterAudit4D.lean`**: Full field-by-field reduction of `SwarmV5FinalM2 fb pre` to `SwarmV5FinalM2Sublemmas fb pre` (`swarmV5FinalM2_of_sublemmas`), automatically discharging `sym_off_diag` (via `swarmV5FinalM2_thin_sym_avoid_closed`), all 4 `sym` framing clearances, `sym_model_disj_own_caps`, `hW'_small`, `hW'_band_core_clear`, `hW'_dp_open`, `hW'_finite_dp`, and transporting `sym_pair_fill_{U,sym}` along core equality.
2. **`01B_NorthPoleObstruction4D.lean`**: Complete formal proof of the Householder sign-flip orientation discrepancy at `northPoleS2` (`swarmV5FinalM2_northPole_sign_obstruction` and `swarmV5FinalM2_northPole_oddHit_obstruction`).
3. **`02A_CurveAvoidance4D.lean`**: Fixed-compact 4D disc-vs-finite-smooth-curves avoidance (`swarmV5FinalM2_disc_avoid_finite_curves_fixCompact`) using zero-measure Sard/submersion projection in `Euc 2` (dimension `2 + 1 = 3 < 4`), keeping `C^1`-small collar shear support disjoint from `K_fix ∪ band`.
4. **`02_Step0CleanW4D.lean`**: Independent per-disc Step 0 cleaning (`W₀ ↦ W₁`) fixing `K_chart l` (covering `cornerChart l '' closedBall 0 4`, body/puncture set, `q l`, `x_sym l`) and the boundary band, achieving `W₁ ⋔ MA_par/MB_par` and `hM_clean` (all hits strictly in `‖x‖ < bandStart l`, outside `K_chart l`, `‖u‖ < 1/2`, outside `M_bad`).
5. **`03A_Stage1Setup4D.lean` & `03B_Stage1Push4D.lean`**: Multi-sphere Stage 1 ribbon push-off adapted to `(fb, pre)` with arbitrary user-supplied positive upper bound `ε_max : κ → ℝ`, upgraded to `Part6C2b`'s `ball 0 2` finish so `pre.ribBox_avoid_*` suffices directly without `ribBox_closed_avoid_*`; proves `hW₂_env_small_fine` via `swarmW13_hasControlDiameter_starUnion3`, instantiates `symFam` via `pre.build_sym`, preserves open `V_fix l ⊇ K_chart l`, and keeps non-`K_chart` core outside `AllChartWCore`.
6. **`04A1_Stage2Setup4D.lean` & `04A_Stage2CrossGeneric4D.lean`**: Countable inductive Stage 2 finish (`W₂ ↦ W'`): proves finiteness of `U` self-dp and segment endpoints, applies `02A` curve avoidance against `swarmV5FinalUSegSet`, appends compact curve union to `ClosedAvoid`, and runs `#64`'s 3 fixed-compact transversality/self-dp elimination steps avoiding `(Z_self_prev ∪ Z_pair_prev) ∪ (Z_prev_U ∪ Z_UM)`.
7. **`04B1_RadialShiftDiffeo4D.lean`**: `C^∞` compactly supported radial-shift diffeomorphism `swarmV5FinalM2Shift2D` on `ball 0 (1/8)` (bijectivity via `ContractingWith`, `det > 0`), `swarmV5FinalM2ReparamDisc` preserving framing range, regularity, and left/right `manifoldTransverseSign4D`, compact thickening diameter lemma (`swarmV5FinalM2_hasControlDiameter_thickening_in_compact`), collar gluing of `whitneySegLoop` (`swarmV5FinalM2_glue_whitneySegLoop_collar`), and segment homotopy (`swarmV5FinalM2_shift_segHomotopy_spec`).
8. **`04B2_SymSphereReparam4D.lean`**: `swarmV5FinalM2_reparam_symSphere` — upgrades any `SwarmW13SymContractionSphere` under `MB_par` reparameterization preserving the exact same `S.η`, agreeing verbatim on `{1/128 < symRadSqB q.1}` and mapping `{symRadSqB q.1 ≤ 1/128}` into `S`'s own `B`-cap.
9. **`04B_ReparamNorthPole4D.lean`**: `swarmV5FinalM2_reparam_MB_northPoleClear` — selects a generic shift `a k ∈ Metric.ball 0 rad \ Bad_k` per index `k` (via `Countable.measure_zero volume`), transfers every field of `SwarmV5FinalM1Pre fb` including all three Clause-6 filling fields (`U_M_par_pair_fill`, `M_par_distinct_pair_fill`, `M_par_self_pair_fill`) and `build_sym`, proves both `SwarmV5FinalNorthPoleClear` and `SwarmW13Part2CNorthPoleClear`, and preserves `(hM_neck0, hW_neck0, hM_forRib)`.
10. **`04_FinalM2Closer4D.lean`**: Exact box containment `swarmV5FinalM2_symRibBoxes_subset_univBox` and the 6 master closure theorems wiring `Part2C0c3`, `02`, `03B`, `04A`, `04B`, `01`, `Part6C2a`, and `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`.

---

## 5. Verbatim `gate_file.sh` Verification Logs (14/14 PASS)

All runs executed via `GATE_SCRATCH=/tmp/gate_v5fm2_* coord_lead/tools/gate_file.sh <file> <FullName> .lake/build/lib/lean`:

| Theorem | Module | `visited` | Axioms | Status |
| :--- | :--- | ---: | :--- | :--- |
| `swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3` | `04` | **61239** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_exists_base_m1_m2` | `04` | **60841** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_exists_reparam_of_clearances` | `04` | **54955** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_exists_of_extraClear` | `04` | **54687** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_exists_of_part6C_extra` | `04` | **54685** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_exists_of_clearances` | `04` | **54678** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_exists_stage2W` | `04A` | **53652** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_exists_step0CleanW` | `02` | **53519** | `[Classical.choice, propext, Quot.sound]` | `PASS (exit=0)` |
| `swarmV5FinalM2_reparam_MB_northPoleClear` | `04B` | **53052** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_exists_stage1Push` | `03B` | **52691** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_northPole_oddHit_obstruction` | `01B` | **52556** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_northPole_sign_obstruction` | `01B` | **52550** | `[propext, Quot.sound, Classical.choice]` | `PASS (exit=0)` |
| `swarmV5FinalM2_of_sublemmas` | `01` | **52397** | `[Classical.choice, propext, Quot.sound]` | `PASS (exit=0)` |
| `swarmV5FinalM2_disc_avoid_finite_curves_fixCompact` | `02A` | **43978** | `[Classical.choice, propext, Quot.sound]` | `PASS (exit=0)` |

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_04_FinalM2Closer4D.lean 01:57:08Z sha256=d0b799e36addc327dd43037ddb164be80d875abd69850ec41e67e5dfe1c5918c
WALK root=Poincare4DModern.Core.swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3 visited=61239
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3 : Poincare4DModern.Core.SwarmV5FinalM3Hyp →
  Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon
exit=0 01:57:18Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_04_FinalM2Closer4D.lean 01:57:08Z sha256=d0b799e36addc327dd43037ddb164be80d875abd69850ec41e67e5dfe1c5918c
WALK root=Poincare4DModern.Core.swarmV5FinalM2_exists_base_m1_m2 visited=60841
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5FinalM2_exists_base_m1_m2 : ∀ (η_fill : Poincare4DModern.Core.ControlRadius) {M : Type}
  [inst : MetricSpace M] [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type}
  (P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η_fill) K ι)
  (A :
    Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius (Poincare4DModern.Core.stage4PieceRadius_A3 η_fill))),
  ∃ fb pre, Nonempty (Poincare4DModern.Core.SwarmV5FinalM2 fb pre)
exit=0 01:57:17Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_04_FinalM2Closer4D.lean 01:57:08Z sha256=d0b799e36addc327dd43037ddb164be80d875abd69850ec41e67e5dfe1c5918c
WALK root=Poincare4DModern.Core.swarmV5FinalM2_exists_of_clearances visited=54678
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:57:15Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_04_FinalM2Closer4D.lean 01:57:08Z sha256=d0b799e36addc327dd43037ddb164be80d875abd69850ec41e67e5dfe1c5918c
WALK root=Poincare4DModern.Core.swarmV5FinalM2_exists_of_extraClear visited=54687
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:57:15Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_04_FinalM2Closer4D.lean 01:57:50Z sha256=d0b799e36addc327dd43037ddb164be80d875abd69850ec41e67e5dfe1c5918c
WALK root=Poincare4DModern.Core.swarmV5FinalM2_exists_of_part6C_extra visited=54685
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:57:57Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_04_FinalM2Closer4D.lean 01:57:54Z sha256=d0b799e36addc327dd43037ddb164be80d875abd69850ec41e67e5dfe1c5918c
WALK root=Poincare4DModern.Core.swarmV5FinalM2_exists_reparam_of_clearances visited=54955
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:58:02Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_04A_Stage2CrossGeneric4D.lean 01:57:40Z sha256=50c9ab0eab6fa903c7041279ca32f8d6005c1fe5cf7fe762ae8b4084e00ba84f
WALK root=Poincare4DModern.Core.swarmV5FinalM2_exists_stage2W visited=53652
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:58:02Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_04B_ReparamNorthPole4D.lean 01:57:48Z sha256=938e9475c9058a9eb46477cf18eaa9e66b35787413ceab6969ac98f490b45283
WALK root=Poincare4DModern.Core.swarmV5FinalM2_reparam_MB_northPoleClear visited=53052
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:58:02Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_03B_Stage1Push4D.lean 01:57:40Z sha256=f106ff83ef8ad775db6349d1e7e662af6193b2515905ef2533e427d2c765f6aa
WALK root=Poincare4DModern.Core.swarmV5FinalM2_exists_stage1Push visited=52691
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:57:54Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_02_Step0CleanW4D.lean 01:57:40Z sha256=ab3a1f1061f4846cc684346d2968cfe367cf3a9634395a746d41928bc13602e3
WALK root=Poincare4DModern.Core.swarmV5FinalM2_exists_step0CleanW visited=53519
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:57:50Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_02A_CurveAvoidance4D.lean 01:57:40Z sha256=a14a1343ec3d985c610c716094cee5f9dd96f64eb1d4aa50b435629b396163a6
WALK root=Poincare4DModern.Core.swarmV5FinalM2_disc_avoid_finite_curves_fixCompact visited=43978
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:57:48Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_01_AdapterAudit4D.lean 01:58:31Z sha256=624bfe1159c5cbe880b6778b32429380b6f22e5099e61319dbed459822673841
WALK root=Poincare4DModern.Core.swarmV5FinalM2_of_sublemmas visited=52397
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:58:40Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_01B_NorthPoleObstruction4D.lean 01:58:31Z sha256=1ff5f6f65c88c31ac86b435a6dbf59878562c477bbfa7fd50d54300fdd3612bb
WALK root=Poincare4DModern.Core.swarmV5FinalM2_northPole_sign_obstruction visited=52550
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:58:46Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_01B_NorthPoleObstruction4D.lean 01:58:31Z sha256=1ff5f6f65c88c31ac86b435a6dbf59878562c477bbfa7fd50d54300fdd3612bb
WALK root=Poincare4DModern.Core.swarmV5FinalM2_northPole_oddHit_obstruction visited=52556
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 01:58:46Z
```

---

## 6. Hygiene & Exclusive Write Domain Check

- **Exclusive write domain**: only `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM2_*.lean` (12 files + their corresponding `.olean` outputs built directly via `lean -R`, zero `lake build` rebuilds of existing `.olean`s) and `coord_lead/W2/P1A/SWARM_V5FINAL_M2_REPORT.md`.
- **`git diff --name-only`**: **empty** (zero tracked, frozen, or peer files modified).
- **Hygiene scan** across all 12 `.lean` files (ignoring comments and `#print axioms`): `0` matches for `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `opaque`, or `instance`.
- **Line-count rule**: every file strictly `< 900` lines (max `898` lines in `01B`, `891` lines in `03B`).
- **M3 handoff**: downstream M3 (`SwarmV5FinalM3Hyp`) plugs directly into `Poincare4DModern.Core.swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3` to close `Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon` unconditionally on `#66`'s frozen types.
