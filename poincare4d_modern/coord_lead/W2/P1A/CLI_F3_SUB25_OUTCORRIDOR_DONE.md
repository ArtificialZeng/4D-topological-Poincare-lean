# `CLI_F3_SUB25_OUTCORRIDOR` — Completion & Audit Report

- **Lane**: `CLI_F3_SUB25_OUTCORRIDOR` (dedicated `agy` sub-lemma lane, exclusive `OutCor_*` prefix; zero overlap with `CODEX_ULTRA_SUB25_MASTER`, `CODEX_SUB25_DETOUR_P1`, `CODEX_SUB25_CHILDB_CLOSE`, and `CLI_F3_SUB25_05E`)
- **Repository**: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern` (Lean `4.35.0`)
- **Write Scope Compliance**: ONLY `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_OutCor_*.lean` and `coord_lead/W2/P1A/CLI_F3_SUB25_OUTCORRIDOR_DONE.md` were created/edited (`git diff --name-only` is empty). Zero edits to `Inv2 = V0CanonicalInv2V3`, `CdxUltra25_*`, `Cdx25P1_*`, `Cdx25B_*`, `05E_*`, `S2B_*`, `Sub25Seal_*`, `V0_03*`, `lakefile.toml`, or any frozen files.
- **Build Queue**: Every `lake build` was executed through `zsh ../tmp/lean_slot_exec.sh env PATH=".../lean-4.35.0-darwin_aarch64/bin:$PATH" lake build ...`.
- **Closure Verification**:
  - Exit status `0` and fresh `.olean` artifacts on all 7 modules (`OutCor_01`, `OutCor_02`, `OutCor_03A`, `OutCor_03`, `OutCor_04A`, `OutCor_04B0`, `OutCor_04B`).
  - Strictly `< 600` lines per `.lean` file (`585`, `596`, `362`, `585`, `549`, `218`, `539`; `3,434` lines total).
  - Zero warnings or errors targeting any `OutCor_*.lean` file (`ZERO_TARGET_WARNINGS_OR_ERRORS`).
  - Zero banned tokens (`sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, `sorryAx`) after comment stripping (`BANNED_TOKEN_HITS: []`).
  - All 62 `#print axioms` entries across all 7 modules depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Compiled File Manifest & SHA256 Checksums

| Module | File | Lines | SHA256 |
| :--- | :--- | ---: | :--- |
| `OutCor_01` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_OutCor_01_SmoothExteriorTube4D.lean` | 585 | `b5c060e0a38adab76f4bac39b6b3044031a101755826603f0c6499bf9f6b7503` |
| `OutCor_02` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_OutCor_02_FullBBClearShell4D.lean` | 596 | `eea432109d16d811858c86a4640872a08ca84bc1f270957a4d88629429ec6ec0` |
| `OutCor_03A` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_OutCor_03A_Winding2D4D.lean` | 362 | `088960ac86290ba234de487042bc27597739124cf04217d5d94bf8c8e36e9c0c` |
| `OutCor_03` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_OutCor_03_CaseB4DLoopObstruction4D.lean` | 585 | `387cbc13d20a6f808ecad9ffcfea578a97d83c70239ba2c9a5d228af0be7fd40` |
| `OutCor_04A` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_OutCor_04A_TightGlobalShellPlan4D.lean` | 549 | `4f0663cf93843219821a32651509c67780ee448f6ea7b738452c7cbb11374e32` |
| `OutCor_04B0` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B0_TightWidePlan4D.lean` | 218 | `044f8d32852da96209a51092aaffb3ef4ff8ac2bfe87ba074385a7d7cf1c89c3` |
| `OutCor_04B` | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B_CaseAOutCorBodyCert4D.lean` | 539 | `7953ad5e7f3c2d5cbd461de69097f12fb6126674aad8f3358dcf875e071c352b` |

> Note on modularity splits:
> - `OutCor_03A`: upstream `S2B_04C_Obstruction16C_GlobalHomology4D.lean` (outside our write scope) failed to compile in `s2b_obstruction16C_diskBridge_Dtot`, so the 2D `S¹` angle-lift & winding homotopy invariance lemmas were factored into `OutCor_03A_Winding2D4D.lean` (362 lines).
> - `OutCor_04A` → `OutCor_04B0` → `OutCor_04B`: factored into three `< 550`-line modules with abstract control-radius polymorphism (`OutCorCaseAConcreteShellWitnessGen`, `OutCorCaseABodyCertWithMarginGen`) so every file stays strictly `< 600` lines and compiles cleanly in `< 20s` (top modules).

---

## 2. Exact Mathematical Summary & Honest Scope Audit

### A. Positive 4D Smooth Exterior-Corridor Constructions (`OutCor_01` & `OutCor_02`)

1. **4D Twisted Shifted Clifford Exterior Chart & Uniform Clearance (`OutCor_01`, §1)**:
   - `outCorCliffMap θ φ x y` extends `extra05E_04C1_meridianModel` across ALL `(θ, φ) ∈ S¹ × S¹` with exact norms `1 + (x ± y) / 64` and `cdxUltra25_radialSq = x^2 + y^2`.
   - `outCor_exactNeck_radialSq_le_one` and `outCor_archedCrescent_radialSq_le_one` prove that `v0ModelExactNeck` and `v0ModelArchedCrescent` both satisfy `cdxUltra25_radialSq ≤ 1` (joining `T₀` and `T₁` from `CdxUltra25_01`).
   - `outCorCliffMap_clear_4d`: for EVERY `(θ, φ) ∈ S¹ × S¹` and `(x, y)` with `1 < x^2 + y^2`, `-1 < x + y`, `x - y ≤ 0`, `|x|, |y| ≤ 8`, `outCorCliffMap θ φ x y` stays strictly inside `Metric.ball 0 2` and avoids `T₀` (full `b_B` & `b_A`), `T₁`, `v0ModelNeckAndSlab`, full `M_A.framing`, `M_B.core`, and `v0ModelArchedCrescent` (plus full `M_B.framing` whenever `-(13/16) < x + y`).
2. **Smooth 4D Embedded Orthogonal Seam-Departure Tube (`OutCor_01`, §2–§3)**:
   - `outCorSeamTube4D α ε` (`0 < α ≤ 1/16`, `0 < ε ≤ α/8`) orthogonally thickens `cdxUltra25_seamPath α t` by `(ε * s) • (sin α, cos α)` from `(-cos α, sin α)` to `(-1, 1/4)` (`y > sin(1/8)`, `x + y > -13/16`).
   - `outCorSeamTube4D_embedding` proves `ContDiffOn ℝ ∞`, bijective `fderiv`, and global `Set.InjOn` on `swarmParTorusOpenDom`.
   - `outCorSeamTube4D_openBody_clear` and `outCorSeamTube4D_lift_clear` (via generic `outCor_lift_clear_of_model_clear` + `cdx25p1_corner_chart_budget_v4`) lift the open body `[0, 1] × [-1, 1] \ {(0, 0)}` into `(Qv.Q.cornerChart m).chart.imgBall` with BOTH `stage4TwoRoundEta_v4` and `SwarmV5.swarmGuidePieceRadius` control budgets and disjointness from ALL `transverseSurface n` thickenings (hence ALL full `b_B n`), own `T₁`, ALL `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv n`, and lifted `v0ModelArchedCrescent`.
3. **Exterior-Pocket Smooth 4D Embedded Shells for Case A & Case B (`OutCor_02`, §1)**:
   - `outCorExtShellMap isB τ φ s ε_s ε_t0 ε_t1 r_c sgn := outCorPocketShift r_c ∘ s2bShellMid isB ...` (`0 < r_c ≤ 1/128`) embeds a smooth 4D thickened punctured torus around `(-1, 1/4)` (`y > 15/64 > sin(1/8)`, `cdxUltra25_radialSq > 4194/4096 > 1`, `∈ Metric.ball 0 2`) for BOTH `isB = false` (Case A) and `isB = true` (Case B).
   - `outCorExtShellMap_embedding`, `outCorExtShellMap_disj_of_eps_sep`, `outCorPocketShift_clear_4d`, and `outCorExtShellMap_lift_clear` certify `C^∞` regularity, bijective `fderiv`, global `InjOn`, pairwise radial separation disjointness (A/A, B/B, A/B), both corner-chart control budgets, and full avoidance of `T₀` (full `b_B`/`b_A`), `T₁`, ALL `exactNeckAndSlab`, full `M_A.framing`, full `M_B.framing`, and `v0ModelArchedCrescent`.
   - **Honest geometric scope**: `outCorExtShellMap` is an **unlinked** exterior-pocket shell centered at `(-1, 1/4)` (its meridian does not link `T₁` at `(0, sin α)`).
4. **Complete Model Obstacle Clearance Upgrade for Genuine `T₁`-Linking Case-A Shell (`OutCor_02`, §2)**:
   - `outCor_exists_bumpedPinchedA_full_clear` upgrades `CdxUltra25_08.cdxUltra25_exists_bumpedPinchedA_lift` by proving that for `ε_s < min (min a₀ (α / 16)) (ε_ext / 2)` its **entire open chart** ALSO avoids ALL `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l`, ALL lifted `v0ModelArchedCrescent`, ALL lifted `Set.range swarmModelMeridianA.core`, and ALL lifted `Set.range swarmModelMeridianB.core`.

### B. Genuine Unrestricted 4D Case-B Linking Obstruction (`OutCor_03A` & `OutCor_03`)

- Inside the 3D open half-hyperplane slice
  `outCorHalfHyperplaneB := {z : Euc4 | ∃ r₁ > 0, euc4FstCLM z = r₁ • rotAngle2D (1 / 16) torusBaseE0}`,
  the 2D radial profile `outCorRadialProfile z = (‖euc4FstCLM z‖, ‖euc4SndCLM z‖)` maps the four 3D barriers **surjectively over ALL second-factor directions `Φ ∈ S¹`** onto the continuous 4-segment barrier arc `outCorBarrierCurve α` (`outCor_Hplus_T1_mem`, `outCor_Hplus_fullBB_mem`, `outCor_Hplus_outerSlab_mem`, `outCor_Hplus_MBcore_mem`).
- **Theorem 1 (`outCor_caseB_4d_slice_loop_hits_T1_bB_or_neckSlab`)**: ANY continuous closed 4D loop `γ` in `outCorHalfHyperplaneB` with `63/128 < ‖euc4SndCLM (γ t)‖` (arbitrary varying `Φ(t)`, arbitrary `r₁(t) > 0`, ZERO upper bound on `‖γ t‖`) whose radial profile winds nontrivially around `outCorT1Center α` MUST hit `T₁ ∪ full b_B m ∪ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`.
- **Theorem 2 (`outCor_caseB_4d_slice_loop_hits_T1_bB_or_MBcore`)**: With ZERO lower bound on `‖euc4SndCLM (γ t)‖` and ZERO upper bound on `‖γ t‖`, ANY continuous closed 4D loop in `outCorHalfHyperplaneB` whose radial profile winds nontrivially around `outCorT1Center α` MUST hit `T₁ ∪ full b_B m ∪ scaledEmbed '' Set.range swarmModelMeridianB.core`.
- **Theorem 3 (`outCor_caseB_4d_bumped_torus_obstruction`)**: ANY continuous 4D Case-B torus `F (ϑ, ψ)` applying an arbitrary continuous Case-A-style first-angle bump `g : ℝ → ℝ` (`g (2π) = g 0`) restricts along `ϑ = 1/16 - g ψ` identically into `outCorHalfHyperplaneB`, triggering BOTH Theorem 2 (unconditionally) and Theorem 1 (when `63/128 < ‖euc4SndCLM‖`).

### C. Tight Case-A Wide Global Plans, Literal `Sub25SealOutCorBodyCert`, & Non-Vacuous Concrete Child Bridges (`OutCor_04A`, `OutCor_04B0`, `OutCor_04B`)

Directly addresses the coarse-parameter gap (`Cdx25P1_18.cdx25p1_coarse_params_do_not_imply_longitude_normal_bound`) and replaces the disproved unrestricted `∀ Body` child factories in `CdxUltra25_34` (ruled out by `CdxUltra25_35Child_GuardedFactoryScope4D`) with the concrete `Sub25Seal` / `OutCor` interfaces (`Frontier_Swarm_V11` Slots 2–4):

1. **Tight Global Shell Plan (`OutCor_04A`)**:
   - `OutCorTightShellBounds Plan` packages `0 < τ_star`, `|τ_star| ≤ 1/32`, `|φ_star| ≤ 1/64`, `|s_star| ≤ 1/64`, `|τ_star| + (5/4) * ε_t1 ≤ 1/16`, and same-torus radial separation `ε_t0 p + ε_t0 q < |ε_s p - ε_s q|`.
   - `outCor_exists_globalShellPlan_tight` constructs `Plan : S2BGlobalShellPlan` respecting an arbitrary positive torus-indexed normal-expansion ceiling `a : SwarmStage1ParPunctureIdx S1 → ℝ` AND certifying `OutCorTightShellBounds Plan`.
2. **Tight Wide Global Shell Plans (`OutCor_04B0`)**:
   - `outCor_exists_wideGlobalPlan_tight_with_margin`, `outCor_exists_wideGlobalPlan_tight_limitClear`, and `outCor_exists_wideGlobalPlan_tight_closedLoc` build `W : CdxUltra25WideGlobalPlan Sel V ρ_B` simultaneously satisfying `OutCorTightShellBounds W.old`, an arbitrary caller-selected positive ceiling `b : TorIdx → ℝ` (for downstream `ChildA`/`ChildB` entry/exit margins), and full Stage-1 external obstacle clearance under the weaker compact unit-normal limit guard `cdxUltra25_selectedLimitClear Sel` (or `V0Stage1ClosedLocalFillClear S1`).
3. **Certified Literal Case-A Body & Framed Meridian Exit (`OutCor_04B`, §1–§2)**:
   - `OutCorCaseAConcreteShellWitnessGen` / `OutCorCaseAConcreteShellWitness` and `OutCorCaseABodyCertWithMarginGen` / `OutCorCaseABodyCertWithMargin` pair literal `Sub25SealOutCorBodyCert Body` (`hBody_union_cl`, anti-Obstruction-18 `hBA_sub_Mopp`, Voronoi charts `V_inj`, and control-diameter neighborhoods `U_mer`) with exact Case-A shell parameters (`0 < τ`, `|τ| ≤ 1/32`, `|φ| ≤ 1/64`, `|s| ≤ 1/64`, `|τ| + (5/4)*ε_t1 ≤ 1/16`, `ε_s < b t`), exact attaching-region formulas for BOTH `bA` (in both `cdxUltra25_widePinchedA` and `s2bShellPinched false`, ready for `Cdx25P1_16B..19`) AND `bB` (in `cdxUltra25_widePinchedA`, ready for `CdxUltra25_WideMeridianExit4D`), and full wide open-domain regularity/injectivity/clearances/budgets.
   - `outCor_caseA_concreteBody_framed_meridian_exit` extracts an injective continuous framed `ChildB` meridian exit collar `H : C(unitInterval × attachingRegion, M)` on every puncture of any `OutCorCaseAConcreteShellWitnessGen`-certified body.
   - `outCor_literal_wide_body_with_cert_and_witness`, `outCor_exists_caseA_outCorCertifiedBody_limitClear`, `outCor_exists_caseA_outCorCertifiedBody_closedLoc`, and `outCor_exists_outCorCertifiedBody_of_initial_B_cores_closedLoc` construct literal certified bodies end-to-end.
4. **Non-Vacuous Round-1 & `V0Sub2_5_Stage2GropeResolution_V3` Bridges (`OutCor_04B`, §3)**:
   - `outCor_round1_of_caseA_limitClear_and_outCorChildren` and `outCor_round1_of_initial_B_cores_closedLoc_and_outCorChildren` replace `CdxUltra25_34.cdxUltra25_round1_of_initial_B_cores_closedLoc_children` by consuming the non-vacuous `Sub25SealConcreteChildAFactory sub25SealOutCorSpec` and `Sub25SealConcreteChildBFactory sub25SealOutCorSpec` (Slots 3–4 of `Frontier_Swarm_V11`).
   - `outCor_round1_of_caseA_limitClear_and_concreteShellChildren` and `outCor_sub25V3_of_initial_or_caseA_limitClear_concreteChildren` narrow the child obligations even further to concrete `OutCorCaseABodyCertWithMargin b Body` witnesses for any caller-selected margin `b`, assembling literal untouched `V0Round1WitnessV3` and `V0Sub2_5_Stage2GropeResolution_V3`.
- **Honest Scope Statement**: None of `OutCor_04A` / `OutCor_04B0` / `OutCor_04B` claims unconditional closure of `Sub25SealConcreteBodyFactory sub25SealOutCorSpec` or `V0Sub2_5_Stage2GropeResolution_V3`. All remaining positive-genus hypotheses—Case-A selection (or initial B-core collective injectivity `hB_core`), the compact limit guard `cdxUltra25_selectedLimitClear Sel` (or `V0Stage1ClosedLocalFillClear S1`), and the concrete `ChildA`/`ChildB` factories—are explicit theorem hypotheses.

---

## 3. Verbatim `#print axioms` Audit (All 62 Declarations)

### `OutCor_01_SmoothExteriorTube4D.lean` (21 declarations)
```text
'Poincare4DModern.Core.outCorCliffMap_at_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorCliffMap_eq_twist_torusThickMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorCliffMap_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorCliffMap_radialSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_exactNeck_radialSq_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_archedCrescent_radialSq_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_outerSlab_fst_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_meridianB_core_fst_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_meridianB_framing_fst_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorCliffMap_clear_4d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_embedding_of_raw_leftInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_sin_ge_three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorSeamDet_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorSeamAffine_zero_s' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorSeamAffine_leftInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorSeamAffine_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorSeamTube4D_on_thick' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorSeamTube4D_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorSeamTube4D_openBody_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_lift_clear_of_model_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorSeamTube4D_lift_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `OutCor_02_FullBBClearShell4D.lean` (10 declarations)
```text
'Poincare4DModern.Core.outCorPocketShift_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorPocketShift_clear_4d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorExtShellMap_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorExtShellMap_disj_of_eps_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorExtShellMap_lift_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_parTorus_fst_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_parTorus_snd_lt_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_parTorus_disj_exactNeck_crescent_MAcore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_bumpedShellCoord_disj_outerSlab_MBcore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_exists_bumpedPinchedA_full_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `OutCor_03A_Winding2D4D.lean` (7 declarations)
```text
'Poincare4DModern.Core.outCor_continuousOn_union_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorUnitVec_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCorUnitVec_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_exists_angle_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_angle_lift_diff_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_winding_homotopy_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_winding_zero_of_halfplane' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `OutCor_03_CaseB4DLoopObstruction4D.lean` (11 declarations)
```text
'Poincare4DModern.Core.outCor_halfHyperplaneB_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_radialProfile_cliffMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.continuous_outCorRadialProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_continuousOn_barrierCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_Hplus_T1_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_Hplus_fullBB_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_Hplus_outerSlab_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_Hplus_MBcore_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_caseB_4d_slice_loop_hits_T1_bB_or_neckSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_caseB_4d_slice_loop_hits_T1_bB_or_MBcore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_caseB_4d_bumped_torus_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `OutCor_04A_TightGlobalShellPlan4D.lean` (1 declaration)
```text
'Poincare4DModern.Core.outCor_exists_globalShellPlan_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `OutCor_04B0_TightWidePlan4D.lean` (3 declarations)
```text
'Poincare4DModern.Core.outCor_exists_wideGlobalPlan_tight_with_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_exists_wideGlobalPlan_tight_limitClear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_exists_wideGlobalPlan_tight_closedLoc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `OutCor_04B_CaseAOutCorBodyCert4D.lean` (9 declarations)
```text
'Poincare4DModern.Core.outCor_caseA_concreteBody_framed_meridian_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_literal_wide_body_with_cert_and_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_exists_caseA_outCorCertifiedBody_limitClear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_exists_caseA_outCorCertifiedBody_closedLoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_exists_outCorCertifiedBody_of_initial_B_cores_closedLoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_round1_of_caseA_limitClear_and_outCorChildren' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_round1_of_initial_B_cores_closedLoc_and_outCorChildren' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_round1_of_caseA_limitClear_and_concreteShellChildren' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.outCor_sub25V3_of_initial_or_caseA_limitClear_concreteChildren' depends on axioms: [propext, Classical.choice, Quot.sound]
```
