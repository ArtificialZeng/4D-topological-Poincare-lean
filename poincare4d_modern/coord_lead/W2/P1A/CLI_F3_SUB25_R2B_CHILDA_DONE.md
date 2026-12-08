# CLI_F3_SUB25_R2B_CHILDA — `Sub2.5` `ChildA` Complete Closure & Auto-Chain Report (`R2B_08A`–`R2B_09E1`)

Status: **COMPLETE (`k = 0` concrete `ChildA`, selected-wide Case-A `Body + ChildA`, independent V15 Slot-3 closure, and Slot-1 + `ChildA` sealed `hP1A_v3` bridge compiled and verified)**
*(Coordinator marker retained: `ATOMIC_CLOSED` — V15 Slot 3 is independently closed by BOTH `R2B_09D3`+`R2B_09E1` and `ChildALead_03_CloseV15Slot3_4D`.)*

- Repo: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern` (Lean 4.35.0)
- Build verification: ALL 11 modules compiled via `zsh ../tmp/lean_slot_exec.sh ... lake build` with **`exit 0`**, **0 target warnings**, **0 banned tokens** (`sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`/`implemented_by`/`extern` outside comments), and **55/55 exported theorems strictly `[propext, Classical.choice, Quot.sound]`**.
- Frozen files untouched: `Inv2 = V0CanonicalInv2V3`, `V0_03*`, `Frontier_Swarm_V10..V15`, `05E_*`, `S2B_*`, `S31C_*`, `Cdx25P1_*`, `Sub32V2_*`, `lakefile.toml`.

---

## 1. Mathematical Summary & Honest Scope Accounting

1. **Formal Obstruction 18 for Unrestricted `∀ Body` (`Extra05ESub25_ChildACapFactory`)**:
   - Proved in `R2B_09A_Sub25ChildAAssembly4D` (`r2b_obstruction18_abstract_childAData_empty_of_bA_not_sub_Mcap`): the abstract `Extra05ESub25BodyData G` structure does **not** constrain the longitude attaching circle `(Body.branch x).bA j` to lie inside the opposite Stage-1 meridian cap `M_opp`, nor does it expose a collar/corridor clearing `bodyEnv`. Consequently, an unrestricted `∀ Body : Extra05ESub25BodyData G, Nonempty (Extra05ESub25ChildAData Body)` is formally blocked whenever `bA j ⊈ M_opp`.
2. **Retirement of Over-Strong V1/V2 Slab Fields → Inhabitable `R2BSub25ChildAShellSpecV3` (`R2B_09D1A` / `R2B_09D1B`)**:
   - Retires V1/V2's unused/refuted `snd q = 0` corridor condition and unbounded `‖fst q‖ < 1` vertical-slab condition (Obstruction 20, `Cdx25P1_33` / `CdxAstra25_VerticalSlab4D`), keeping ONLY the two compact clearance obligations genuinely evaluated by Zones 3–4:
     - `hCompactSlab_clear_body` (`r_near < ‖fst q‖ ≤ 1 - c_Lam / 64`), and
     - `hEntryImg_clear_body` (actual straightened entry image `(G.C y_opp).disc.extMap (Q z)` for `59/64 ≤ ‖fst z‖ < 1, ‖snd z‖ ≤ 1`).
   - `R2B_09D1B` unconditionally closes `R2BSub25ChildAShellSpecV3 Body → Nonempty (Extra05ESub25ChildAData Body)` (`k = 0`) and exports `r2b_09d1b_sub25Seal_concreteChildAFactory_v3 : Sub25SealConcreteChildAFactory r2bSub25ChildASpecV3Family` (wired into frozen `Frontier_Swarm_V15`).
3. **Unconditional `k = 0` Closure on Actual Selected-Wide Case-A Bodies over Original `(G, Sel)` (`R2B_09D2` / `R2B_09D3`)**:
   - `R2B_09D2` proves sharp wide global shell planning (`r2b_09d2_exists_wideGlobalPlan_sharp_limitClear`) and opposite-cap thinning avoiding any closed core-disjoint reservation `Z_avoid` (`r2b_09d2_exists_wideBodyData_avoid`).
   - `R2B_09D3` constructs, for EVERY admissible Case-A family `(sep, G, Sel)` under `V0Stage1ClearV3_ClosedLoc` (and any optional closed core-disjoint reservation `Z_extra_res` + torus-indexed ceiling `b_extra` for downstream `ChildB` coexistence), an **actual** selected-wide body `D : CdxUltra25SelectedWideBodyData Sel` over the **original `G`** simultaneously carrying:
     1. `Sub25SealOutCorBodyCert D.Body`,
     2. `R2BSub25ChildAShellSpecV3 D.Body`,
     3. literal `Extra05ESub25ChildAData D.Body` (`k = 0`),
     4. direct wide core-entry caps `∀ x j, CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j)`,
     5. `∀ p, D.W.old.ε_s p < b_extra (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)`, and
     6. `Disjoint Z_extra_res (⋃ x, (D.Body.branch x).bodyEnv)`.
   - **Honest scope boundary**: `R2B_09D3` is a universal closure theorem parameterized over any legal Case-A `(sep, G, Sel)` under `V0Stage1ClearV3_ClosedLoc`; it does **not** by itself construct a zero-assumption positive-genus upstream input instance `(sep, G, Sel)` or close `ChildB` (`Slot 4`) / `Sub2.4` (`Slot 1`) / Case-B removal (`Slot 2`).
4. **Auto-Chain: Independent V15 Slot-3 Closure & Slot-1 + `ChildA` Sealed Bridge to Untouched Frozen `hP1A_v3` (`R2B_09E1`)**:
   - `r2b_09e1_v15_slot3_uncond : V0D04CaseABodyWithR2BChildASpecV3`: independent unconditional closure of literal V15 Slot 3 purely via `R2B_08A..09D3` (preserving the original `(G, Sel)`, zero `Sub25ChildAGlue_*`/`ChildALead_*` dependency).
   - `r2b_09e1_selectedWide_caseA_body_childA_reserve_of_closedLoc`: wraps `R2B_09D3` same-body `ChildB`-reservation supply under `V0Stage1ClearV3_ClosedLoc`.
   - `r2b_09e1_hP1A_v3_of_v15_caseA_and_childB_uncond_slot1_slot3` & `r2b_09e1_hP1A_v3_of_v15_caseA_and_reserved_childB`: combines unconditional Slot-1 closure (`Sub24Prot_03B_CloseHP1A_4D`) + our `R2B_09D3` `ChildA` reserved body closure to prove untouched frozen `Poincare4DModern.Core.hP1A_v3` with ZERO Slot-1, ZERO Pillar-1B, ZERO `ChildA`, and (in the reserved form) ZERO `∀ D` assumptions.

---

## 2. Compiled Modules & SHA-256 Manifest (11 / 11 Built, 0 Warnings, 0 Banned Tokens)

| # | Module (`Poincare4DModern/Core/...`) | `.olean` | Source SHA-256 | Main Exported Theorems |
| :-: | :--- | :-: | :--- | :--- |
| 1 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_08A_ChildAPairingTransfer4D.lean` | 2.0M | `512eca77e47e24a8054046fe0f57968724b49e7618786e28f5e4a933a7a0b542` | `r2b_sep_simultaneous_childA_thresholds`, `r2b_childA_cap_transfer_of_central_slice`, `r2b_childA_doublePoints_finite_of_central_slice` |
| 2 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_08B_ChildATubeClearAndEnv4D.lean` | 3.9M | `ea5c6ddd2be3d61dcd9b0d3f12f72977e9d05b306e09a47b4ad03b09df3f382f` | `r2b_exists_childA_tube_radius_gen`, `r2b_exists_childA_tube_radius`, `r2b_C_opp_collar_eq_Mcap_parSubCap`, `r2b_Mcap_outer_clear_MB1_of_compact_off_zero` |
| 3 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_08C_CloseChildAPiece2_4D.lean` | 4.4M | `66f05ae6b2ad61118e015cef0b01c71a215327338ad198060b0d660355f6ba05` | `r2b_08c_childA_piece2_uncond`, `r2b_08c_sub25_childA_of_piece1` |
| 4 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_09A_Sub25ChildAAssembly4D.lean` | 6.8M | `6ca094c9ee714cc2a3990fcec6da9291da5e66941fc41ede4b5aea380f5ee0d8` | `r2b_obstruction18_abstract_childAData_empty_of_bA_not_sub_Mcap`, `r2b_sub25_childA_of_pieces` |
| 5 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_09B_ChildAStraightenAndCoreInj4D.lean` | 10M | `aad8baa7a6215aced761a77c2da343b39956a492a799faa301bf0f11a749e3b3` | `r2b_09b_fiberMap_bijective_fderiv`, `r2b_09b_exists_straightened_entry` |
| 6 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D.lean` | 8.4M | `add0350f0f9a9af8b6c35adcbbf340af212b10d1fcda9924043c3786417a30f7` | `r2b_09c_C_opp_extMap_eq_M_opp_A_par`, `r2b_09c_exists_entry_bundle_threshold`, `r2b_09c_sub25_childA_concrete_uncond`, `r2b_09c_sub25Seal_concreteChildAFactory_v2` |
| 7 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1A_ChildATaperV3_4D.lean` | 11M | `ed4726518ef11f70a34a5c08dccce01e27257696f5418510f605a3f2bc975b67` | `R2BSub25ChildAShellSpecV3`, `r2b_09d1a_childA_modelTaper_of_specV3` |
| 8 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1B_ChildACloseSpecV3_4D.lean` | 3.5M | `03c137fc63f876dfd97c7bd659721b4f4c1181b3c7f73577d21d070c2c3f9b71` | `r2b_09d1b_sub25_childA_of_specV3_gen`, `r2b_09d1b_sub25_childA_of_specV3`, `r2b_09d1b_sub25Seal_concreteChildAFactory_v3`, `r2b_09d1b_sub25Seal_v3_of_body_and_childB_with_childAV3` |
| 9 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_09D2_SharpWidePlanAndAvoidBody4D.lean` | 14M | `7ef6cb5e33ffcf9290e5ca9ad9d83b45ec8d7dac4dc4f834f41a3c220899a14e` | `r2b_09d2_exists_globalShellPlan_sharp`, `r2b_09d2_exists_wideGlobalPlan_sharp_with_margin`, `r2b_09d2_exists_wideGlobalPlan_sharp_limitClear`, `r2b_09d2_exists_wideBodyData_avoid` |
| 10 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_09D3_CloseSelectedWideCaseAChildA4D.lean` | 13M | `1ac60ccd079bee7df5350ec4d785a107bb3a754b88dcb5f8928394278a751bc9` | `r2b_09d3_exists_theta_prox_radius`, `r2b_09d3_verticalSlab_clear_shell`, `r2b_09d3_exists_selectedWide_caseA_body_and_childA_reserve`, `r2b_09d3_exists_selectedWide_caseA_body_and_childA`, `r2b_09d3_selectedWide_caseA_body_and_childA_of_closedLoc`, `r2b_09d3_round1_of_selectedWide_caseA_and_direct_meridians` |
| 11 | `BKKPR15_16Stage4_SwarmP1AF3_R2B_09E1_V15Slot3AndReservedEndgame4D.lean` | 978K | `530e4cd8cc1d70efcf5284345eca0c68d86aec03d06e3f18ea54437623e2b86c` | `r2b_09e1_v15_slot3_uncond`, `r2b_09e1_selectedWide_caseA_body_childA_reserve_of_closedLoc`, `r2b_09e1_hP1A_v3_of_v15_caseA_and_childB_uncond_slot1_slot3`, `r2b_09e1_v15_joint_of_reserved_childB`, `r2b_09e1_hP1A_v3_of_v15_caseA_and_reserved_childB` |

---

## 3. Verbatim `#print axioms` Verification (55 / 55 Strictly Standard Axioms)

Verified via queued `lake env lean --stdin` importing `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D3_CloseSelectedWideCaseAChildA4D` (`exit 0`, zero warnings):

```text
'Poincare4DModern.Core.r2b_whitneySegLoop_comp_rotAngle2D_of_central' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_manifoldTransverseSign4D_comp_rotAngle2D' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_offset_vec_doublePoints_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_offset_vec_transfer_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_offset_vec_transfer_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_sep_simultaneous_childA_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_childA_cap_transfer_of_central_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_childA_doublePoints_finite_of_central_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_bodyEnv_lf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_bodyEnv_union_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2bChildAGlobalClosedObs_isClosed_of_bodyClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2bChildAGlobalClosedObs_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_MA1_core_disj_globalObs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_MB1_core_disj_globalObs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_MB1_innerHalf_nonzeroW1_clear_neckSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_exists_childA_tube_radius_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_exists_childA_tube_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_C_opp_collar_eq_Mcap_parSubCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_Mcap_outer_clear_MB1_of_compact_off_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_08c_childA_piece2_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_08c_sub25_childA_of_piece1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2bChildAMOppCap_range_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_obstruction18_abstract_childAData_empty_of_bA_not_sub_Mcap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2bChildACentralVec_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_sub25_childA_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09b_fiberMap_bijective_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09b_exists_straightened_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09c_Fin_bijective_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09c_exists_global_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09c_C_opp_extMap_eq_M_opp_A_par' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09c_exists_entry_bundle_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09c_childA_modelTaper_of_specV2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09c_sub25_childA_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09c_sub25Seal_concreteChildAFactory_v2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09c_sub25Seal_v3_of_body_and_childB_with_childAV2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d1a_childA_modelTaper_of_specV3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d1b_sub25_childA_of_specV3_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d1b_sub25_childA_of_specV3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d1b_sub25Seal_concreteChildAFactory_v3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d1b_sub25Seal_v3_of_body_and_childB_with_childAV3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d2_exists_globalShellPlan_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d2_exists_wideGlobalPlan_sharp_with_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d2_exists_wideGlobalPlan_sharp_limitClear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d2_exists_wideBodyData_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d3_exists_theta_prox_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d3_verticalSlab_clear_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d3_exists_selectedWide_caseA_body_and_childA_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d3_exists_selectedWide_caseA_body_and_childA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d3_selectedWide_caseA_body_and_childA_of_closedLoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09d3_round1_of_selectedWide_caseA_and_direct_meridians' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09e1_v15_slot3_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09e1_selectedWide_caseA_body_childA_reserve_of_closedLoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09e1_hP1A_v3_of_v15_caseA_and_childB_uncond_slot1_slot3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09e1_v15_joint_of_reserved_childB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.r2b_09e1_hP1A_v3_of_v15_caseA_and_reserved_childB' depends on axioms: [propext, Classical.choice, Quot.sound]
```
