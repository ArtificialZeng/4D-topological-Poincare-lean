# CLI_P1B_S1_GRAFT_PRIVATE — `Sub25BInj_*` Closure, BKKPR Ch. 16 Prop. 16.2 Classification, Controlled B–B Transfer & Thinned-Donor V3 Top Caps

- **Lane**: `CLI_P1B_S1_GRAFT_PRIVATE` (`neon-xhigh` orthogonal leaf, retargeted to `Sub2.5` B-cap separation + BKKPR Ch. 16 Prop. 16.2 B–B classification, Fig. 16.12 push-down model, positive-genus joint `ChildA + ChildB` audit, controlled-diameter Stage-1-avoiding B–B transfer, and both-sides frozen-V3 Stage-2 top caps on normal-thinned reserved Prop. 16.2 donors)
- **Repo**: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern` (Lean `4.35.0`)
- **Exclusive Write Compliance**: ONLY `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_*.lean` (17 files) and `coord_lead/W2/P1A/CLI_P1B_S1_GRAFT_SUB25_DONE.md` were created/updated. `Inv2 = V0CanonicalInv2V3`, `V0_03*`, `Frontier_Swarm_V*`, Pillar B (`hP1B_v3`), `CaseASep_*`, `CdxUltra25_*`, `CdxUltra25B_*`, `CdxAstra25_*`, `Cdx25B_*`, `lakefile.toml`, and `sources/` were **NEVER** edited.
- **Closure Verification**: All 17 modules built via mandatory `zsh ../tmp/lean_slot_exec.sh ... lake build` queue (`Build completed successfully (4667 jobs)`, `exit 0`), ZERO target warnings, ZERO banned code tokens (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `native_decide`, `sorryAx`), every file `< 600` lines (max 583 lines), every `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

---

## 1. Compiled File Manifest & SHA256 Checksums

| # | Module (under `Poincare4DModern/Core/`) | Lines (`< 600`) | SHA256 | Build Status |
| :---: | :--- | :---: | :--- | :---: |
| 1 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean` | 553 | `0ddf941ff67425127d17b2e7713fb2961f9295fa7063805b1122b5b4e8d7da34` | PASS (`exit 0`, 0 warnings) |
| 2 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02A_EmbeddedWhitneyMove4D.lean` | 555 | `33a4fd03331437bb3ac3369ac2a5117bb78ce97ce2a964e1b07e90c6e845894f` | PASS (`exit 0`, 0 warnings) |
| 3 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02B_InnerHalfBBElim4D.lean` | 503 | `a08ef04ce86ddff03793d5e1dcef2ea15bcd80979758febf707d0001eaaf499b` | PASS (`exit 0`, 0 warnings) |
| 4 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03A_ParCopyPersistence4D.lean` | 337 | `b8081606504cd3667fdfbfc17ac6af055664ffe3d40dede835a31dac2d08eedb` | PASS (`exit 0`, 0 warnings) |
| 5 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03B_GlobalFreshSepObstruction4D.lean` | 492 | `301342a69a15b6bce727edef675fba5a249d0c56f69f321aebac96a4c652c662` | PASS (`exit 0`, 0 warnings) |
| 6 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04A_SmoothSliceObstruction4D.lean` | 389 | `2c08a71205cc95d0c1ef419f7c8964031b9bb21d7c5b2be6849952950a94baf3` | PASS (`exit 0`, 0 warnings) |
| 7 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D.lean` | 396 | `bba86c9a601f3e97bc071103f60611a8ff489cefb445fa4633c12227d8238828` | PASS (`exit 0`, 0 warnings) |
| 8 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D.lean` | 421 | `d9f51ccfdcd769acb0e13897fd20efb3282250b0c01c24aab66e54c13c0fcff1` | PASS (`exit 0`, 0 warnings) |
| 9 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_06_PositiveGenusJointBody4D.lean` | 215 | `691a4194a14f1eaa87c7e3da4e1061d70bc8acf60114101fb62c6573a36a2b6a` | PASS (`exit 0`, 0 warnings) |
| 10 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07A_ControlledDistinctBBTransfer4D.lean` | 537 | `113b80e6d78f4c9e3a84e92c5613d49931437fc381c78d5332227690b8c79e23` | PASS (`exit 0`, 0 warnings) |
| 11 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07B_ControlledSelfBBTransfer4D.lean` | 487 | `4bf9f26bddb33529c8ab366eb8da32cac23b01ef9c67ef1b98f34b82d336a6fd` | PASS (`exit 0`, 0 warnings) |
| 12 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08A_DonorRadialCollarCap4D.lean` | 583 | `af4830f5c0309b4c05cd771b8b56d5f45621b3c581766055c58d0e26a2678002` | PASS (`exit 0`, 0 warnings) |
| 13 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08B_ReservedDonorTopCapsV3_4D.lean` | 490 | `b62be68c3636d54cd62ed80d46c1ed806316a696f8ca8b1b3c59aaf8e62d876b` | PASS (`exit 0`, 0 warnings) |
| 14 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C1_ParSubCapPrimitives4D.lean` | 409 | `3929f1e1dbd7f6bbc390b72d72078d348c873fdb68796029a259a0aa0d6c6937` | PASS (`exit 0`, 0 warnings) |
| 15 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C2_M1HalfOffsetThresholds4D.lean` | 380 | `2740724884e022f8cf4b2b4a013fe8741f986bcecb46c7a6a8aff2fa896fab2f` | PASS (`exit 0`, 0 warnings) |
| 16 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08D_BothSidesReservedDonorCaps4D.lean` | 342 | `137dd81ecccc704d44d91d74639f20c8394a444fc6d6e9f6da3a727b8d90346d` | PASS (`exit 0`, 0 warnings) |
| 17 | `BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D.lean` | 539 | `a6a710a3e3707cad4c8935bb9bd77654786584f8f7f40583dc48d1591085b120` | PASS (`exit 0`, 0 warnings) |
| — | **Total** | **7,628** | **17 `.olean`s verified** | **17/17 PASS** |

Final verification build command:
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08D_BothSidesReservedDonorCaps4D Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D
```
`CloseInnerBInj4D` transitively imports and replays all 16 sub-modules (`01`, `02A`, `02B`, `03A`, `03B`, `04A`, `04B`, `05`, `06`, `07A`, `07B`, `08A`, `08B`, `08C1`, `08C2`, `08D`).

---

## 2. Executive Mathematical Findings (BKKPR Ch. 16 Prop. 16.2 Audit & Construction)

### 2.1 Smooth-Slice Obstruction Refuting V15 Slot 2 (`Sub25BInj_04A`)
- **Formal Lean Theorem (`sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc`, `sub25BInj_refute_active_caseA_targets_of_smoothSliceObstruction`)**:
  Any `CdxUltra25BSelectedCaseA sep` witness forces EVERY Stage-1 `.parallelTorus` B-attaching circle `basisB j` to bound a globally smoothly embedded framed disc (`Sub25BInjIsSmoothSliceDisc4D`) inside `M \ stage3WhitneyObstacle P Qv.Q.S.F'`. Consequently, whenever `Sub25BInjSmoothSliceObstructionCert` holds for even one `.parallelTorus` B-circle in `M \ stage3WhitneyObstacle` (or in `M \ Z_open`), ALL 9 active V15 Slot 2 / Case-A / B-separation targets are simultaneously uninhabited:
  1. `CdxUltra25BSelectedCaseA sep` for every `sep` in `CdxUltra25B_61`
  2. `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred`
  3. `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesPred`
  4. `CdxUltra25BClosedLocRestoreChoice CdxUltra25BInitialBCoreInjPred`
  5. `V0D03StageAwareCaseAChoice_ClosedLoc` (V15 Slot 2)
  6. `CdxUltra25BReselectedCaseAChoice_ClosedLoc`
  7. `CdxUltra25BSeparatedCapsBCoreInjChoice`
  8. `CdxUltra25BBCapElimChoice`
  9. `CdxUltra25BSub25BInjCleanBBWhitneyChoice`
- **4-Manifold Mathematical Interpretation (Gauge-Theoretic Witness Closing the $\pi_1 = 1$, $\mu = 0$ Gap)**:
  On $W = B^4 \cup_{\mathrm{Wh}^+(T_{2,3}),\, 0} h^2$, performing 1 finger move on the co-core $F$ along an arc $\alpha \subset B^4$ yields $W \setminus \nu(F') = B^4 \setminus \nu(\alpha) \hookrightarrow B^4 \subset \mathbb{R}^4$. Because $\mathrm{Wh}^+(T_{2,3})$ is topologically slice ($\mu = 0$, $\pi_1 = 1$) yet **not smoothly slice** (Donaldson / Ozsváth–Szabó $\tau = 1$ / Rasmussen $s = 2$), `Sub25BInjSmoothSliceObstructionCert` holds even where both `Sub25BInjGlobalWallCrossingCert` and `Sub25BInjGlobalSelfPlumbingCert` vanish.
  - **Honest distinction**: The conditional refutation from `Sub25BInjSmoothSliceObstructionCert` is 100% formally proved in Lean (`[propext, Classical.choice, Quot.sound]`); Donaldson/Heegaard-Floer non-sliceness of $\mathrm{Wh}^+(T_{2,3})$ is the external smooth 4-manifold witness explaining why `V0D03StageAwareCaseAChoice_ClosedLoc` is mathematically false for general smooth `P1APreparedStage3Output_v5` inputs.

### 2.2 Exact BKKPR Prop. 16.2 Fig. 16.12 vs Frozen `V0Round1WitnessV3` Seam (`Sub25BInj_04B`)
- **Flat Annulus Bridge (`sub25BInjParBBridge`, `sub25BInj_parBBridge_t1_eq_parB_attachCore`)**:
  For every `.parallelTorus` B-branch `((k, j), l, α)`, the flat annulus $A_{l,\alpha} = \{ b_B(l).\text{map}(u, (0, -8t\alpha)) \mid u \in S^1,\; t \in [0, 1] \} \subseteq \operatorname{range}(b_B(l).\text{map})$ connects $\partial M_B(l)$ ($t = 0$) to $\partial(S2.\text{GB}\ k\ j)$ ($t = 1$).
- **Exact V2 vs V3 Seam (`sub25BInj_parBBridgePos_disj_V2_barriers`)**:
  On the positive-offset half $A^+_{l,\alpha}$ ($t \in (0, 1]$, containing $\partial(S2.\text{GB}\ k\ j)$ at $w_1 = -8\alpha$), $A^+_{l,\alpha}$ is **100% disjoint** from `swarmRound2ModelExactNeckAndSlab Qv l`, `v0ModelArchedCrescent`, and `Set.range (W2.M_B l).disc.core` for **every** `V0Round1WitnessV2Gen` `W2`. BKKPR Fig. 16.12's push-down of a B–B intersection across $\partial(S2.\text{GB}\ k\ j)$ clears ALL V2 exact-dual barriers and **only** conflicts with frozen V3's `hGA/hGB_openBody_clear_bB`.
- **Global Genus-$g$ 2-Cycle Obstruction (`sub25BInj_v3_openBody_disj_closedBCycle`, `sub25BInj_v3_no_otherBranch_links_closedBCycle`)**:
  Generalizes `OutCor_03` from punctured discs to arbitrary global genus-$g$ Stage-2 surfaces.

### 2.3 BKKPR Fig. 16.12 Outer Shifted Clifford Torus Bank & Zero-Radius-Loss Star Budget (`Sub25BInj_05`)
- **Outer Shifted Clifford Tori (`sub25BInj_outerCliffordTorus_inter_whitneyQuarter`, `sub25BInj_outerCliffordTorus_disj_all_V3_model_barriers`, `sub25BInj_liftedOuterCliffordTorus_props`)**:
  For $1 + 1/32 < R_1, R_2 \le 5/4$, outer Clifford tori $T(R_1, R_2)$ are pairwise disjoint, meet `ModelWhitneyQuarter` in `(R₁, 0, R₂, 0)`, and avoid all 5 V3 corner-chart barriers.
- **Exact Frozen V3 Control-Radius Budget (`sub25BInj_fig16_12_star_diameter_le_etaBody`, `sub25BInj_fig16_12_parCopy_topCap_small`)**:
  Full 3-link Fig. 16.12 star union fits inside `extra05E_r1BodyRadius η_fill` (ZERO radius loss), and parallel-copy Stage-2 top caps fit inside `extra05_r1CapRadius η_fill`.
- **Relative-Whitney Upgrade (`sub25BInj_round1_of_relativeWhitney_closedLoc_children`)**:
  Upgrades `Sub25BInjCleanBBWhitneyData` to `CdxAstra25RelativeWhitneyData → V0Round1WitnessV3`.

### 2.4 Positive-Genus Same-`Body` Joint `ChildA + ChildB` Coexistence (`Sub25BInj_06`)
- **`sub25BInj_positive_genus_joint_ChildA_ChildB_sameBody` & `sub25BInj_physical_mixed_hit_positive_genus_joint_body`**:
  Constructs ONE concrete positive-genus `D : CdxUltra25SelectedWideBodyData Sel'` simultaneously carrying `Sub25SealOutCorBodyCert`, reserved `ChildA` interior corridor (`Cdx25P1GlobalBInteriorReservation` + `Cdx25P1SelectedPathRoom`), regular `ChildB` departure `E`, punctured dual sphere `Sph'`, radial-tapered `Cdx25BWideExitReady`, and narrow base turn `C_turn`.

### 2.5 Controlled-Diameter Stage-1-Avoiding B–B Transfer & Self-Hit Frontier Obstruction (`Sub25BInj_07A` + `07B`)
- **Distinct Branches (`x ≠ y`, `Sub25BInj_07A.sub25BInj_controlled_distinct_hit_to_retained_pole`)**:
  Unconditionally transfers any selected distinct-branch crossing `(x, u) ↔ (y, v)` (including B–B) to any prescribed retained donor pole `e = (Qv.Q.S.whitney y.1).core z` as a literal `SmoothCap4D (s2bParBdry x)` with **exact frozen V3 body diameter `extra05E_r1BodyRadius η_fill`**, avoiding ALL non-receiving Stage-1 shells `(S1.T k)` (`k ≠ y.1`, including own `(S1.T x.1)` whenever `x.1 ≠ y.1`), deleting the selected crossing, preserving all third-sheet intersections, and keeping Class-I main exact cores disjoint.
- **Self-Hits (`x = y`, `Sub25BInj_07B.sub25BInj_controlled_self_hit_to_retained_pole` & `sub25BInj_self_hit_must_cross_own_stage1_frontier`)**:
  Transfers any selected single-branch self-hit `(x, u) ↔ (x, v)` to `e = (Qv.Q.S.whitney x.1).core z` as a globally regular (`bij_fderiv`) `W' : CInfFramedDisc (s2bParBdry x)` with exact `extra05E_r1BodyRadius η_fill`, avoiding every foreign Stage-1 shell (`k ≠ x.1`) globally and own `(S1.T x.1)` on `OpenD2 \ ball u.1 a`. `sub25BInj_self_hit_must_cross_own_stage1_frontier` proves the sharp topological distinction: any continuous disc map sending one interior point into own `(S1.T x.1)` and another outside must cross `frontier (S1.T x.1)` on `OpenD2`, explaining why self-hits genuinely require excision + tubing onto a reserved Prop. 16.2 donor copy.

### 2.6 Both-Sides Frozen-V3 Stage-2 Top Caps on Thinned Reserved Donors (`Sub25BInj_08A..08D`)
- **Unique Radial-Collar Top-Cap Construction on Normal-Thinned Donors (`Sub25BInj_08A` + `08B`)**:
  The ONLY Pillar 1A modules using `thinCollarModel4D` (`BKKPR15_16Stage4_SwarmP1AF3_Sub24_05C_ThinCollarModel4D`) to build literal frozen-V3 Stage-2 top caps on normal-thinned Prop. 16.2 donors `F := T.torusMap ∘ torusNormalScale d` (`0 < d < 1`). `sub25BInj_donor_extendCapByRadialCollar_exactInner` extends any outer-injective cap `C_par` attached to `T.torusMap ∘ torusBasis{A,B}Map` across the radial collar `[d, 1]` to `sub25BInj_thinDonorBoundary T hd0 hd1 side` while fixing the inner core `{‖u‖ ≤ 1/2}` **identically** (`C_ext.disc.core u = C_par.disc.core u` and `discCoreMap4D C_ext.disc =ᶠ[𝓝 u.1] discCoreMap4D C_par.disc`). `sub25BInj_donor_topCap_v3_transport_of_parSubCap` transports ALL 9 frozen `V0Round1WitnessV3` top-cap clauses + closed external obstacle avoidance (`Z_ext`) with **ZERO radius loss**.
- **Both-Sides Per-Label Cutoff & Direct `CdxUltra25B_85` Integration (`Sub25BInj_08C1`, `08C2`, `08D`)**:
  - `sub25BInj_exists_reservedDonor_topCaps_bothSides_v3` computes ONE per-label cutoff `α_top : Qv.Q.S.κ → ℝ` (`0 < α_top l ≤ 1/200`) building BOTH A-side (`side = false`) and B-side (`side = true`) literal frozen-V3 Stage-2 top caps on ANY thinned reserved donor avoiding `⋃ k, (S1.T k)`.
  - `sub25BInj_adaptive_actual_selected_hit_transfers_with_v3_topCaps` directly feeds `cutoff := fun l => α_top l / 2` into compiled `CdxUltra25B_85.cdxUltra25B_adaptive_actual_selected_hit_transfers`, equipping EVERY thinned reserved donor `F p := (T p).torusMap ∘ torusNormalScale (1/2)` (`d = 1/2`) of an actual generic selection `(G, Sel)` with BOTH frozen-V3 Stage-2 top caps `(CA_ext p, CB_ext p)`.
- **Honest Scope & Remaining Open Seam**:
  - Every V3 top-cap clause + Stage-1 avoidance on BOTH sides is discharged **100% unconditionally** from `sep` + `hFull`, EXCEPT the 3 explicit hypotheses of `08D`:
    1. `hM1_inner_clear_resShell`: inner `{‖u‖ < 1/2}` cores of `sep.M_A1 l` and `sep.M_B1 l` clear `(Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell`,
    2. `hMA1_dp_inner`: self-intersections of `sep.M_A1 l` lie in `{‖u‖ < 1/2}` (A-side only; B-side already has `sep.hM1_hit_inner`),
    3. `hMA1_self_transv`: self-intersections of `sep.M_A1 l` are transverse (A-side only; B-side already has `sep.hM1_hit_transv`).
  - Remaining global assembly seam to full unconditional `V0Sub2_5_Stage2GropeResolution_V3` / `V0Round1WitnessV3`: discharging those 3 upstream `M_1` hypotheses + simultaneous multi-hit neck-tubing & excision gluing `CdxUltra25B_85`'s receiving annuli (`A p`) and `07A`/`07B`'s controlled-diameter hit transfers across all `p : S2BPuncIdx Sel` into a single `SwarmTorusStage2BranchHandoff` / `V0Round1WitnessV3`.

---

## 3. Complete 17-Module Theorem Index

1. **`Sub25BInj_01_OuterSlabAndStage0IO4D`**:
   `sub25BInjOuterBSlabUnion_isClosed`, `sub25BInj_initB_outer_mem_outerBSlab`, `sub25BInj_hIO_of_inner_disj_outerBSlabUnion`, `sub25BInj_initB_core_inj_of_inner_and_outerBSlab`, `sub25BInj_stage0_parCap0_B_hIO`, `sub25BInj_stage0_parCap0_B_outer_inj`, `sub25BInj_stage0_parCap0_B_core_inj_iff_inner`, `sub25BInj_stage0_parCap0_B_core_inj_of_capB_inner_slice_inj`, `sub25BInj_MB1_full_inj_of_inner`, `sub25BInj_MB1_disj_MA1_of_inner`, `sub25BInj_exists_embedded_B_sep_of_inner_MB1`, `sub25BInj_exists_embedded_B_sep_of_orig_inner_M1`.
2. **`Sub25BInj_02A_EmbeddedWhitneyMove4D`**:
   `sub25BInj_embedded_whitney_injOn_thickening`, `sub25BInj_single_embedded_whitney_move_cap`, `sub25BInj_seq_embedded_whitney_moves_cap`.
3. **`Sub25BInj_02B_InnerHalfBBElim4D`**:
   `Sub25BInjCleanBBWhitneyData`, `sub25BInj_exists_fresh_sep_of_cleanBBWhitney`.
4. **`Sub25BInj_03A_ParCopyPersistence4D`**:
   `sub25BInj_parSubCap_hits_of_transverse_self`, `sub25BInj_parSubCap_self_hit_of_transverse_self`.
5. **`Sub25BInj_03B_GlobalFreshSepObstruction4D`**:
   `Sub25BInjGlobalWallCrossingCert`, `sub25BInj_global_caps_intersect_of_wallCrossing`, `sub25BInj_no_fresh_sep_of_globalWallCrossing`, `Sub25BInjGlobalSelfPlumbingCert`, `sub25BInj_global_cap_self_hits_of_selfPlumbing`, `sub25BInj_no_fresh_sep_of_globalSelfPlumbing`, `sub25BInj_concrete_global_wallCrossing_obstruction`.
6. **`Sub25BInj_04A_SmoothSliceObstruction4D`**:
   `Sub25BInjIsSmoothSliceDisc4D`, `Sub25BInjSmoothSliceObstructionCert`, `sub25BInj_embedded_cap_yields_smoothSliceDisc`, `sub25BInj_no_embedded_cap_of_smoothSliceCert`, `sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc`, `sub25BInj_no_reselectedCaseA_of_smoothSliceObstruction`, `sub25BInj_no_reselectedCaseA_of_whitneyCompl_smoothSlice`, `sub25BInj_refute_active_caseA_targets_of_smoothSliceObstruction`.
7. **`Sub25BInj_04B_GlobalBBridge2Cycle4D`**:
   `sub25BInjParBBridge`, `sub25BInjParBBridgePos`, `sub25BInj_parBBridge_t1_eq_parB_attachCore`, `sub25BInj_parBBridgePos_disj_V2_barriers`, `sub25BInj_v3_openBody_disj_closedBCycle`, `sub25BInj_v3_no_otherBranch_links_closedBCycle`.
8. **`Sub25BInj_05_Fig16_12PushDownModel4D`**:
   `sub25BInjOuterCliffordTorus`, `sub25BInj_outerCliffordTorus_inter_whitneyQuarter`, `sub25BInj_outerCliffordTorus_disj_all_V3_model_barriers`, `sub25BInj_liftedOuterCliffordTorus_props`, `sub25BInj_fig16_12_star_diameter_le_etaBody`, `sub25BInj_fig16_12_parCopy_topCap_small`, `sub25BInj_round1_of_relativeWhitney_closedLoc_children`.
9. **`Sub25BInj_06_PositiveGenusJointBody4D`**:
   `sub25BInj_positive_genus_joint_ChildA_ChildB_sameBody`, `sub25BInj_physical_mixed_hit_positive_genus_joint_body`, `sub25BInj_round1_of_specV3_and_selected_incoming`.
10. **`Sub25BInj_07A_ControlledDistinctBBTransfer4D`**:
    `sub25BInj_cinfFramedDisc_mapDiffeoRel`, `sub25BInj_bodyRadius_pair_and_stage1_nhd`, `sub25BInj_stage1_disj_M1_core`, `sub25BInj_controlled_distinct_hit_to_retained_pole`.
11. **`Sub25BInj_07B_ControlledSelfBBTransfer4D`**:
    `sub25BInj_controlled_self_hit_to_retained_pole`, `sub25BInj_self_hit_must_cross_own_stage1_frontier`.
12. **`Sub25BInj_08A_DonorRadialCollarCap4D`**:
    `sub25BInj_thinDonorBoundary`, `sub25BInj_thinDonorBoundary_range_subset`, `sub25BInj_donor_extendCapByRadialCollar_exactInner`.
13. **`Sub25BInj_08B_ReservedDonorTopCapsV3_4D`**:
    `sub25BInj_sameOffset_inner_thresh`, `sub25BInj_compact_offset_clear_closed`, `sub25BInj_donor_topCap_v3_transport_of_parSubCap`.
14. **`Sub25BInj_08C1_ParSubCapPrimitives4D`**:
    `sub25BInj_parSubCap_framing_mem`, `sub25BInj_parSubCap_injOn_outer`, `sub25BInj_parSubCap_dp_inner_and_fin`, `sub25BInj_neckSlab_sub_imgBall`, `sub25BInj_exactNeck_sub_body_union_punc`, `sub25BInj_MB_par_outer_clear_neckSlab`, `sub25BInj_MA_par_outer_clear_neckSlab`.
15. **`Sub25BInj_08C2_M1HalfOffsetThresholds4D`**:
    `sub25BInj_M1_half_offset_thresholds`.
16. **`Sub25BInj_08D_BothSidesReservedDonorCaps4D`**:
    `sub25BInj_exists_reservedDonor_topCaps_bothSides_v3`, `sub25BInj_adaptive_actual_selected_hit_transfers_with_v3_topCaps`.
17. **`Sub25BInj_CloseInnerBInj4D`**:
    `sub25BInj_caseA_literal_body_limitClear_of_inner_B_cores`, `sub25BInj_caseA_literal_body_closedLoc_of_inner_B_cores`, `sub25BInj_fresh_caseA_literal_body_of_inner_MB1`, `sub25BInj_fresh_caseA_literal_body_of_cleanBBWhitney`, `sub25BInj_round1_of_cleanBBWhitney_closedLoc_children`, `sub25BInj_global_obstruction_dichotomy_summary`, `sub25BInj_prop162_classification_and_fig1612_master`, `sub25BInj_prop162_controlledTransfer_and_reservedDonorTopCaps_master`.

---

## 4. Verbatim `#print axioms` Outputs (All 17 Modules — Strictly `[propext, Classical.choice, Quot.sound]`)

### 4.1 `Sub25BInj_01_OuterSlabAndStage0IO4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:540:0: 'Poincare4DModern.Core.sub25BInjOuterBSlabUnion_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:541:0: 'Poincare4DModern.Core.sub25BInj_initB_outer_mem_outerBSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:542:0: 'Poincare4DModern.Core.sub25BInj_hIO_of_inner_disj_outerBSlabUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:543:0: 'Poincare4DModern.Core.sub25BInj_initB_core_inj_of_inner_and_outerBSlab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:544:0: 'Poincare4DModern.Core.sub25BInj_stage0_parCap0_B_hIO' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:545:0: 'Poincare4DModern.Core.sub25BInj_stage0_parCap0_B_outer_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:546:0: 'Poincare4DModern.Core.sub25BInj_stage0_parCap0_B_core_inj_iff_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:547:0: 'Poincare4DModern.Core.sub25BInj_stage0_parCap0_B_core_inj_of_capB_inner_slice_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:548:0: 'Poincare4DModern.Core.sub25BInj_MB1_full_inj_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:549:0: 'Poincare4DModern.Core.sub25BInj_MB1_disj_MA1_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:550:0: 'Poincare4DModern.Core.sub25BInj_exists_embedded_B_sep_of_inner_MB1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D.lean:551:0: 'Poincare4DModern.Core.sub25BInj_exists_embedded_B_sep_of_orig_inner_M1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.2 `Sub25BInj_02A_EmbeddedWhitneyMove4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02A_EmbeddedWhitneyMove4D.lean:551:0: 'Poincare4DModern.Core.sub25BInj_embedded_whitney_injOn_thickening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02A_EmbeddedWhitneyMove4D.lean:552:0: 'Poincare4DModern.Core.sub25BInj_single_embedded_whitney_move_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02A_EmbeddedWhitneyMove4D.lean:553:0: 'Poincare4DModern.Core.sub25BInj_seq_embedded_whitney_moves_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.3 `Sub25BInj_02B_InnerHalfBBElim4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02B_InnerHalfBBElim4D.lean:501:0: 'Poincare4DModern.Core.sub25BInj_exists_fresh_sep_of_cleanBBWhitney' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.4 `Sub25BInj_03A_ParCopyPersistence4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03A_ParCopyPersistence4D.lean:334:0: 'Poincare4DModern.Core.sub25BInj_parSubCap_hits_of_transverse_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03A_ParCopyPersistence4D.lean:335:0: 'Poincare4DModern.Core.sub25BInj_parSubCap_self_hit_of_transverse_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.5 `Sub25BInj_03B_GlobalFreshSepObstruction4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03B_GlobalFreshSepObstruction4D.lean:486:0: 'Poincare4DModern.Core.sub25BInj_global_caps_intersect_of_wallCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03B_GlobalFreshSepObstruction4D.lean:487:0: 'Poincare4DModern.Core.sub25BInj_global_cap_self_hits_of_selfPlumbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03B_GlobalFreshSepObstruction4D.lean:488:0: 'Poincare4DModern.Core.sub25BInj_no_fresh_sep_of_globalWallCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03B_GlobalFreshSepObstruction4D.lean:489:0: 'Poincare4DModern.Core.sub25BInj_no_fresh_sep_of_globalSelfPlumbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03B_GlobalFreshSepObstruction4D.lean:490:0: 'Poincare4DModern.Core.sub25BInj_concrete_global_wallCrossing_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.6 `Sub25BInj_04A_SmoothSliceObstruction4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04A_SmoothSliceObstruction4D.lean:382:0: 'Poincare4DModern.Core.sub25BInj_embedded_cap_yields_smoothSliceDisc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04A_SmoothSliceObstruction4D.lean:383:0: 'Poincare4DModern.Core.sub25BInj_no_embedded_cap_of_smoothSliceCert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04A_SmoothSliceObstruction4D.lean:384:0: 'Poincare4DModern.Core.sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04A_SmoothSliceObstruction4D.lean:385:0: 'Poincare4DModern.Core.sub25BInj_no_reselectedCaseA_of_smoothSliceObstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04A_SmoothSliceObstruction4D.lean:386:0: 'Poincare4DModern.Core.sub25BInj_no_reselectedCaseA_of_whitneyCompl_smoothSlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04A_SmoothSliceObstruction4D.lean:387:0: 'Poincare4DModern.Core.sub25BInj_refute_active_caseA_targets_of_smoothSliceObstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.7 `Sub25BInj_04B_GlobalBBridge2Cycle4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D.lean:391:0: 'Poincare4DModern.Core.sub25BInj_parBBridge_t1_eq_parB_attachCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D.lean:392:0: 'Poincare4DModern.Core.sub25BInj_parBBridgePos_disj_V2_barriers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D.lean:393:0: 'Poincare4DModern.Core.sub25BInj_v3_openBody_disj_closedBCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D.lean:394:0: 'Poincare4DModern.Core.sub25BInj_v3_no_otherBranch_links_closedBCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.8 `Sub25BInj_05_Fig16_12PushDownModel4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D.lean:414:0: 'Poincare4DModern.Core.sub25BInj_outerCliffordTorus_inter_whitneyQuarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D.lean:415:0: 'Poincare4DModern.Core.sub25BInj_outerCliffordTorus_disj_all_V3_model_barriers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D.lean:416:0: 'Poincare4DModern.Core.sub25BInj_liftedOuterCliffordTorus_props' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D.lean:417:0: 'Poincare4DModern.Core.sub25BInj_fig16_12_star_diameter_le_etaBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D.lean:418:0: 'Poincare4DModern.Core.sub25BInj_fig16_12_parCopy_topCap_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D.lean:419:0: 'Poincare4DModern.Core.sub25BInj_round1_of_relativeWhitney_closedLoc_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.9 `Sub25BInj_06_PositiveGenusJointBody4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_06_PositiveGenusJointBody4D.lean:211:0: 'Poincare4DModern.Core.sub25BInj_positive_genus_joint_ChildA_ChildB_sameBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_06_PositiveGenusJointBody4D.lean:212:0: 'Poincare4DModern.Core.sub25BInj_physical_mixed_hit_positive_genus_joint_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_06_PositiveGenusJointBody4D.lean:213:0: 'Poincare4DModern.Core.sub25BInj_round1_of_specV3_and_selected_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.10 `Sub25BInj_07A_ControlledDistinctBBTransfer4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07A_ControlledDistinctBBTransfer4D.lean:533:0: 'Poincare4DModern.Core.sub25BInj_cinfFramedDisc_mapDiffeoRel' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07A_ControlledDistinctBBTransfer4D.lean:534:0: 'Poincare4DModern.Core.sub25BInj_bodyRadius_pair_and_stage1_nhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07A_ControlledDistinctBBTransfer4D.lean:535:0: 'Poincare4DModern.Core.sub25BInj_controlled_distinct_hit_to_retained_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.11 `Sub25BInj_07B_ControlledSelfBBTransfer4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07B_ControlledSelfBBTransfer4D.lean:484:0: 'Poincare4DModern.Core.sub25BInj_controlled_self_hit_to_retained_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07B_ControlledSelfBBTransfer4D.lean:485:0: 'Poincare4DModern.Core.sub25BInj_self_hit_must_cross_own_stage1_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.12 `Sub25BInj_08A_DonorRadialCollarCap4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08A_DonorRadialCollarCap4D.lean:580:0: 'Poincare4DModern.Core.sub25BInj_thinDonorBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08A_DonorRadialCollarCap4D.lean:581:0: 'Poincare4DModern.Core.sub25BInj_donor_extendCapByRadialCollar_exactInner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.13 `Sub25BInj_08B_ReservedDonorTopCapsV3_4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08B_ReservedDonorTopCapsV3_4D.lean:486:0: 'Poincare4DModern.Core.sub25BInj_sameOffset_inner_thresh' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08B_ReservedDonorTopCapsV3_4D.lean:487:0: 'Poincare4DModern.Core.sub25BInj_compact_offset_clear_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08B_ReservedDonorTopCapsV3_4D.lean:488:0: 'Poincare4DModern.Core.sub25BInj_donor_topCap_v3_transport_of_parSubCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.14 `Sub25BInj_08C1_ParSubCapPrimitives4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C1_ParSubCapPrimitives4D.lean:403:0: 'Poincare4DModern.Core.sub25BInj_parSubCap_framing_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C1_ParSubCapPrimitives4D.lean:404:0: 'Poincare4DModern.Core.sub25BInj_parSubCap_injOn_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C1_ParSubCapPrimitives4D.lean:405:0: 'Poincare4DModern.Core.sub25BInj_parSubCap_dp_inner_and_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C1_ParSubCapPrimitives4D.lean:406:0: 'Poincare4DModern.Core.sub25BInj_MB_par_outer_clear_neckSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C1_ParSubCapPrimitives4D.lean:407:0: 'Poincare4DModern.Core.sub25BInj_MA_par_outer_clear_neckSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.15 `Sub25BInj_08C2_M1HalfOffsetThresholds4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C2_M1HalfOffsetThresholds4D.lean:378:0: 'Poincare4DModern.Core.sub25BInj_M1_half_offset_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.16 `Sub25BInj_08D_BothSidesReservedDonorCaps4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08D_BothSidesReservedDonorCaps4D.lean:339:0: 'Poincare4DModern.Core.sub25BInj_exists_reservedDonor_topCaps_bothSides_v3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08D_BothSidesReservedDonorCaps4D.lean:340:0: 'Poincare4DModern.Core.sub25BInj_adaptive_actual_selected_hit_transfers_with_v3_topCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.17 `Sub25BInj_CloseInnerBInj4D`
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D.lean:530:0: 'Poincare4DModern.Core.sub25BInj_caseA_literal_body_limitClear_of_inner_B_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D.lean:531:0: 'Poincare4DModern.Core.sub25BInj_caseA_literal_body_closedLoc_of_inner_B_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D.lean:532:0: 'Poincare4DModern.Core.sub25BInj_fresh_caseA_literal_body_of_inner_MB1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D.lean:533:0: 'Poincare4DModern.Core.sub25BInj_fresh_caseA_literal_body_of_cleanBBWhitney' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D.lean:534:0: 'Poincare4DModern.Core.sub25BInj_round1_of_cleanBBWhitney_closedLoc_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D.lean:535:0: 'Poincare4DModern.Core.sub25BInj_global_obstruction_dichotomy_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D.lean:536:0: 'Poincare4DModern.Core.sub25BInj_prop162_classification_and_fig1612_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_CloseInnerBInj4D.lean:537:0: 'Poincare4DModern.Core.sub25BInj_prop162_controlledTransfer_and_reservedDonorTopCaps_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
