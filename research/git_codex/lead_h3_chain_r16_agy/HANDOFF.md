# HANDOFF — LEAD-R16-AGY-H3-CHAIN

> Original theorem `poincare_4d_topological` is **INCOMPLETE**. All targets T1–T4 of this brief are completed and verified within scope `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_h3_chain_r16_agy` (prefix `H3X`), built on top of read-only base environment `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/environment/environment.json`.

## 1. Official Builds & Throwing Audit (All 10 Modules ≤ 300 Lines, Exit 0)

| Module | Lines | Latest Official Receipt | Role |
|---|---:|---|---|
| `source/H3XC2Ops.lean` | 194 | `build/H3XC2Ops-002.json` | C2 elementary handle-pass ops (`unitSlide`, `signFlip`, `swap`), `List.foldr` `evalOps` (zero `_unsafe_rec`), `invOps`, `liftSucc`, `repeatSlide` |
| `source/H3XC2Gen.lean` | 251 | `build/H3XC2Gen-002.json` | C2 `exists_elemOps_eq` (`GL_n(ℤ)` generation) + **NON-VACUOUS** `testGL2_generated` |
| `source/H3XC4Algebra.lean` | 181 | `build/H3XC4Algebra-001.json` | C4 sign-sum algebra (`exists_positive_hit_of_sum_one`, `even_card_of_sum_zero`, **NON-VACUOUS** tests) + post-pass comparison + C3 swap reindexing |
| `source/H3XStatementsR5.lean` | 230 | `build/H3XStatementsR5-001.json` | Frozen minimal R5 repair (`CanonicalMiddleR5`, `CanonicalPassR5`, `CanonicalTowersR5`, `H3aTargetR5`, `H3cTargetR5`, `H3dTargetR5`, `packageR3_of_canonicalR5`, `packageR4_of_canonicalR5`) |
| `source/H3XAuditT1.lean` | 299 | `build/H3XAuditT1-001.json` | T1 compiled refutations, zero-handles proofs, concrete models, and `packageR4_exposes_same_T` |
| `source/H3XC3State.lean` | 159 | `build/H3XC3State-002.json` | C3 `PassState`, PROVED `PassState.applySwap`, and the 4 named C3 geometric residue leaves |
| `source/H3XC3Assemble.lean` | 193 | `build/H3XC3Assemble-002.json` | C3 initial-state bookkeeping, `PassState.applyOps`, and full T2 assembly `canonicalPassR5_of_c3_leaves` |
| `source/H3XReduction.lean` | 264 | `build/H3XReduction-002.json` | T3 named H3a (5) & H3d (2) leaves, PROVED D4 & D6, and canonical-witness theorem `h3Target_of_named_leaves` |
| `source/H3XNonVacuity.lean` | 248 | `build/H3XNonVacuity-002.json` | Compiled R5 zero-handle inhabitance, counter-instance exclusion proofs, and T4 **NON-VACUOUS** 4-handle minimum & 6-handle slide models |
| `source/H3XAuditAll.lean` | 125 | `build/H3XAuditAll-001.json` | Throwing audit: `674 owned, 69920 closure, mainDeps 68701, axioms #[propext, Classical.choice, Quot.sound]` |

## 2. Summary of Findings (T1–T4)

### T1 — Soundness Audit (`H3_AUDIT.md`, `H3XAuditT1.lean`, `H3XStatementsR5.lean`, `H3XNonVacuity.lean`)
- **Actual blueprint input inhabitance**: **NONE** for all three leaves (`H2Read` has 20 open checks; H2 export leaves `MIDDLE`, `FLOW`, `SUPPORT`, `ORBITS`, `IDENT` have no producer; under `H345Leaves`/`H345LeavesR2`, `JointExportR4 + CompareTargetR2` forces `IsEmpty (Handle B.core)` via `H345.R2.joint_compare_has_no_handles`).
- **Quantifier & witness exposure**: Universal `H3cTargetR4`/`H3dTargetR4` prevent choosing a different `T` than `H3aTargetR4`; `PackageR4` exposes `p.toR3.T` by name at `Type` level (`packageR4_exposes_same_T`).
- **`H3aTargetR4`**: **FALSE** in `H3StatementR4` when `B.raw.slabCount < 5` (`h3aTargetR4_false_of_slabCount_lt_five`); consistent on `H2F.blueprintR2` (`slabCount = 6`), but **under-specified** for H3c/H3d/H5/H6 (omits constant `F.flow.height` on `N7`/`M1`/`M2`, B-tower frames/attachments/collars, `CassonExtensionLeaf`, smooth compatibility of `orient.ambient`, and non-separating `K \ mainSection`).
- **`H3cTargetR4`**: **PROVED** on zero handles (`h3cTargetR4_of_zero_handles`), but **over-quantified** (`no_sphere_crosses_wall_with_finite_hits`) and **seam-defective for H3d** (does not require `N.descending` to miss pushed B-tower collars or be `π₁`-negligible).
- **`H3dTargetR4`**: **PROVED** on zero handles (`h3dTargetR4_of_zero_handles`), **REFUTED / FALSE AS UNIVERSALLY QUANTIFIED** by 4 independent compiled obstructions on the literal frozen type:
  1. `h3d_empty_of_plus_root_hit`, `h3d_empty_of_minus_root_hit` (H3d-1: `CollarOff` vs unconstrained `N.descending`);
  2. `h3d_empty_of_nonconstant_{N7,M1,M2}_height` + `tilted_slice_no_constant_height` (H3d-2: `RelativeMorseData` height constancy vs `B_flow`/`X_flow`, triggered e.g. by a column with two excess hits);
  3. `h3d_empty_of_unjoined_Btower` (H3d-3: `T.Bconstructed` unbound to `cover.pair`);
  4. `h3d_empty_of_covered_M2_component` (H3d-4: `negligible` vs unconstrained `N.descending`).
- **Minimal repair (`H3XStatementsR5.lean`)**: freezes canonical-witness `CanonicalMiddleR5`, `CanonicalPassR5`, `CanonicalTowersR5`, with compiled zero-handle inhabitance (`H3XNonVacuity.lean`) and compiled proofs excluding every T1 refutation. Adapts verbatim to `PackageR3` (with `p.T = M.T`), `H345.R2.CassonExtensionLeaf`, and `PackageR4`.
- **Master-frame lines to update**: `H345JointR3.lean:60–64` (and legacy `H345Joint.lean:93–99`, `H345Leaves.lean:66–69`, `H345LeavesR2.lean:22–26`). `H345LeavesR3.lean:22–28` (`H345CertificateR3`) needs **NO change**.

### T2 — H3c Handle Passes (`H3XC2Ops`, `H3XC2Gen`, `H3XC4Algebra`, `H3XC3State`, `H3XC3Assemble`)
- **PROVED (NON-VACUOUS)**: C2 `exists_elemOps_eq` (`testGL2_generated`), C4 `exists_positive_hit_of_sum_one` (`test_exists_pos_three`), `card_eq_two_mul_pos_of_sum_zero` / `even_card_of_sum_zero` (`test_even_two_excess`).
- **PROVED (CONDITIONAL on canonical inputs)**: C3 swap/reindexing (`reindexRelative23`, `reindexExportR21`, `PassState.applySwap`), C4 post-pass configuration comparison (`coefficient_comparison_of_entrywise`, `postPass_entry_eq_delta`, `postPass_excess_sum_zero_matched`), initial-state bookkeeping (`initialPassState_of_leaves`), inductive word execution (`PassState.applyOps`), and full H3c reduction `canonicalPassR5_of_c3_leaves`.
- **4 named open C3 geometric residue leaves**: `InitialTransverseLiftLeaf` (F:3826–3840), `InitialJointNegligibleLeaf` (F:3830–3833, 3846–3852), `OneSignFlipStep` (F:3843), `OneSlideStep` (F:3843).

### T3 — H3a & H3d Reduction (`H3XReduction.lean`)
- **PROVED**: D4 (`requestFamilyOfR5`), D6 (`not_moved`, `same_height` by `rfl`), `canonicalMiddle_of_h3a_leaves`, `canonicalTowers_of_h3d_leaves`, and ONE canonical-witness theorem **`Poincare4D.H3X.Reduction.h3Target_of_named_leaves`** at `anchoredOriginalRealization seed` on ONE named `T : RawMiddle C.blueprint.core` (not `∃`), producing `PackageR3` with `p.T = T` and `H345.R2.CassonExtensionLeaf p`.
- **Cites by exact name**: H2 export (`H345.R3.ExportChecks`: `MIDDLE`, `FLOW`, `SUPPORT`, `ORBITS`, `IDENT`; `INIT`/`PAIRS` proved; `COMPARE` dropped), Rows 3–4 contract (`lead_row34_contract_r3/LEAVES_R3.md` — no import), and Row 10 Theorem 5.1 (`R10F.Corrected.Leaves`).

### T4 — Leaf Ledger & Minimal Active Instance (`LEAVES_H3.md`, `H3XNonVacuity.lean`)
- **Open H3 leaf count**: **11 named open H3 geometric leaves** (**5 H3a** + **4 H3c** + **2 H3d**), plus upstream H2 frame (20 checks) and 5 H2 export leaves (`MIDDLE`, `FLOW`, `SUPPORT`, `ORBITS`, `IDENT`).
- **Smallest ACTUAL active H3 instance (PROVED NON-VACUOUS)**: strictly **4 handles** (`minActive4_valid`, `minActive4_strict_minimum`: `B_1 = (1,1)`, `X_0 = (0,1)`, `X_1 = (0,1)`, `BT(1) = 1 > 0`, `slabCount = 6 ≥ 5`, `I_2` cellular boundary). Smallest instance also exercising a slide + X tower: **6 handles** (`minSlide6_single_slide`).

## 3. Lead Decisions Needed Next
1. **Adopt `H3XStatementsR5`** into `lead_h7_first_seam_r16/source/H345JointR3.lean:60–64` (replacing universal `H3aTargetR3`/`H3cTargetR3`/`H3dTargetR3` with canonical-witness `CanonicalMiddleR5`/`CanonicalPassR5`/`CanonicalTowersR5` or `h3Target_of_named_leaves`).
2. **Coordinate upstream producers** for the 5 H2 export leaves (`MIDDLE`, `FLOW`, `SUPPORT`, `ORBITS`, `IDENT`) and Rows 3–4 contract R3.2 before dispatching the 11 open H3 geometric leaves (start with `InitialTransverseLiftLeaf` and `OneSignFlipStep` / `OneSlideStep` against `lead_triad_contract_r51`).
