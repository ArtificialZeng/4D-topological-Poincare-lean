# CLI_F3_SUB25_CASEA_BSEP_DONE — Slot #2 Attacker Audit (`CLAUDE_LEAD_MSG_32/33`: Wall-Cert Parity Exclusion & `Euc4` Separation, Positive-Genus `p`-Origin, BKKPR Prop. 16.2 Transfer Audit, `V15`/`GPT`/`V14`), B-Side Separation & Exact 4D Obstructions (`CaseASep_*`)

**Date:** 2026-12-08 (UTC+8) | **Toolchain:** Lean 4.35.0 | **Exclusive Lane:** `BKKPR15_16Stage4_SwarmP1AF3_CaseASep_*`

---

## MSG 32 / MSG 33 EXECUTIVE AUDIT (`CaseASep_08A1/08A2/08A`, `08B1/08B1B/08B2/08B`, `08C`)

All Msg 32/33 findings below are formally proved and compiled across **8 new modular files** (every file strictly `< 600` lines, zero warnings, zero raw banned tokens, **103 / 103** total `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`), exported via **`CaseASep_CloseBGeneric4D.caseASep_msg32_wallCert_separation_and_positive_audit`** and **`CaseASep_CloseBGeneric4D.caseASep_msg33_stage4_parity_and_prop162_V3_audit`**.

### A. UNCOVERED WALL-CERT PARITY EXCLUSION vs COVERED SEPARATION IN `Euc4` (`08A1/08A2/08A` + `08B1/08B1B/08B2`)
- **Strict Honest Verdict (Msg 32 §2 / §13):** Because **NO** obstruction certificate (uncovered wall-crossing, covered wall-crossing, self-plumbing, or smooth-slice) has yet been instantiated on a literal full legal `TwoScaleGenuineSmoothCInfDETInput`, we explicitly **do NOT claim** `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred` is refuted.
- **Unconditional Even-Parity / `λ_M = 0` Exclusion of Uncovered `Sub25BInjGlobalWallCrossingCert` (`CaseASep_08A1`, `08A2`, `08A`):**
  - `caseASep08A_localSphereDegree_pm_one_of_localHomeo` & `caseASep08A_crossing_localDegree_pm_one`: Using only **continuous** `H.coords` (zero smoothness assumption!), constructs the local crossing homotopy `H_t(du, dv) = h(du, -t • dv) - h(0, (1 - t) • dv)` and proves each transverse intersection contributes local degree `±1` to the `S³` boundary-extension map of `H.coords` (whose global degree is `+1` via `caseASep08A_sphereExt_degree_one`).
  - `caseASep_globalWallCrossing_forces_odd_transverse_hits`: Any `Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open` forces every pair of smooth `Z_open`-clear caps meeting transversely in a finite set `S` to have `Odd S.ncard`.
  - `caseASep_no_globalWallCrossing_of_even_transverse_caps`, `caseASep_no_globalWallCrossing_of_paired_transverse_caps`, and `caseASep_no_globalWallCrossing_stage4_of_even_parB`: **ANY** even-cardinality or fixed-point-free-paired (`λ_M = 0`) transverse cap pair unconditionally yields `IsEmpty (Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open)`! Thus uncovered `Sub25BInjGlobalWallCrossingCert` CANNOT be realized on actual `λ_M = 0` Stage-4 pairs (matching `Sub25BInj_02B`'s `Euc4` parity observation at full generality on any smooth 4-manifold `M`).
- **Covered Wall-Crossing Separation in `Euc4` (`CaseASep_08B1`, `08B1B`, `08B2`):**
  - `CaseASepCoveredWallCrossingCert b₁ b₂ Z_open` lifts the wall-crossing obstruction to a covering space `proj : W_cov → M` with `embed : W_cov → Euc2 × Euc2` (`caseASep_coveredWallCrossing_caps_intersect` proves it still forces every `Z_open`-clear pair of smooth caps on `b₁, b₂` to intersect).
  - On `Z_open := {z : Euc4 | 1 ≤ (‖euc4FstCLM z‖ - 2)² + ‖euc4SndCLM z‖²}` (closed exterior of open `S¹ × int(B³)`), we construct globally `C^∞` polynomial+trig embedded caps `caseASep08B_C0`, `caseASep08B_C1` meeting transversely in **EXACTLY 2** points (`u = v = 0` and `u = (u_*, 0), v = (-u_*, 0)` with `u_* = (-3 + √21) / 2 ∈ (0, 1)`), proving `caseASep08B_no_uncovered_wallCert : IsEmpty (Sub25BInjGlobalWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen)`.
  - On the universal cover `caseASep08B_Wcov = ℝ × B³` with continuous globally injective `caseASep08B_embed` (`t = s / (1 + x₁ / 3)`, `D = √(1 + max 0 (t² - x₁²))`), lifting every `Z_open`-clear cap via `SwarmV5Close.v5c_exists_rect_angle_lift` + IVT integer-constancy proves **`caseASep_euc4_even_inter_separates_covered_from_uncovered`**:
    `IsEmpty (Sub25BInjGlobalWallCrossingCert b₀ b₁ Z_open) ∧ Nonempty (CaseASepCoveredWallCrossingCert b₀ b₁ Z_open)`.
  - `caseASep_no_reselectedCaseA_of_coveredWallCrossing` & `caseASep_refute_GPT_singleHyp_of_coveredWallCrossing` (`08B`) lift covered certificates to conditional Stage-4 refutations (still conditional — NOT instantiated on a full legal `TwoScaleGenuineSmoothCInfDETInput`).

### B. POSITIVE-GENUS UPSTREAM & `p`-ORIGIN AUDIT (`CaseASep_08B`, `CLAUDE_LEAD_MSG_33.md` §2)
- **`caseASep_empty_stage2_punctures_of_empty_parTorus`**: If `IsEmpty (SwarmV5.SwarmStage1ParPunctureIdx S1)`, then BOTH `SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq` and `S2BPuncIdx Sel` are empty — so downstream `Cdx25P1_52` cannot be instantiated on any `p`.
- **`caseASep_positiveJoint_upstream_and_p_origin_audit`**:
  1. `a4WitnessDETInput` (`CdxUltra25_67C.cdxUltra25_positiveJoint_actual_noPar_separator`) unconditionally yields positive Stage-1 genus (`∃ k, 0 < (S1.T k).stage.toThickened.genus`) + `V0Stage1ClearV3_ClosedLoc` + `Extra05Round1SeparatedCapsV2_NoPar`, originating from Stage-0 `F' 0 ∩ F' 1` disc intersections — **distinct** from Stage-1 Whitney-core collisions `(Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney l).core v`.
  2. Only an actual Whitney-core collision forces `Nonempty (SwarmV5.SwarmStage1ParPunctureIdx S1)` (`cdxUltra25_positiveJoint_stage1_collision_forces_parallel`), and obtaining an actual Stage-2 puncture `p : S2BPuncIdx Sel` additionally requires a full `sep : Extra05Round1SeparatedCapsV2` and an actual generic cap hit `(G.C x).disc.core u = (G.C y).disc.core v`.
  3. Downstream consumer verified: whenever an actual `p : S2BPuncIdx Sel` is supplied under `hCaseA`, `Cdx25P1_52.cdx25p1_positive_actual_childA_and_meridian_endpoints` delivers a SINGLE wide body `D` carrying `0 < (D.B.branch p.1).g`, full `ChildA`, `Cdx25p1ChildAPathSpec D.Body`, `Sub25SealOutCorBodyCert D.Body`, and both regular meridian endpoints.

### C. BKKPR CH. 16 PROP. 16.2 (FIGS. 16.10–16.13) AUDIT & BOOK ↔ LEAN CORRESPONDENCE (`CaseASep_08C`)
Formally audited in **`CaseASep_08C_Prop162TransferAudit4D`** (275 lines, 4 theorems):
- **`caseASep_prop162_prestage_donor_distinct_vs_self_audit`**: Verifies `CdxUltra25B_79_PrestageExactDonorAssignment4D` reserves pairwise-disjoint transverse donors before Stage-1 clearing Stage-1 thickenings, exact B-dual cores, and `v0AllCapBdy Qv`, and executes exact donor-pole cap transfer for **distinct-branch B–B hits (`p.1 ≠ y`)**; **single-branch self-hits (`p.1 = y`)** route through `CdxUltra25B_75_SelfHitDomainTransfer4D` (domain-localized trimming landing in `modelPuncturedTorus4DInt` — piping trimmed boundaries to the donor pole + simultaneous global multi-puncture surgery into literal `S2_r1` remain open).
- **`caseASep_prop162_star_and_topCap_zero_radius_loss_audit`**: Verifies `Sub25BInj_05` proves zero-radius-loss star (`extra05E_r1BodyRadius η_fill`) and top-cap (`extra05_r1CapRadius η_fill`, 12× headroom) diameter budgets plus lifted outer Clifford torus clearance.
- **`caseASep_prop162_frozen_V3_contract_audit`**: Directly reads frozen `Stage2Surgery_V5:878,884–887` & `V0_03B:161,164` (`V0Round1WitnessV3` / `V0CanonicalInv2V3`), certifying frozen V3 requires ONLY `openCapsAvoidAllBodies`, `finiteAA..BB`, `hGA/hGB_openBody_clear_bB`, `hS2Body_clear_exact`, and `hTop_pair` — NEVER mutual disjointness of Stage-2 top caps `{C''_p}` or all-Case-A selection.
- **`caseASep_prop162_positive_stage1_donor_reserve_witness`**: Wraps `CdxUltra25B_80.cdxUltra25B_positive_stage1_noPar_countable_reserve` on `a4WitnessDETInput`, verifying non-vacuity of the countable pre-Stage-1 donor bank on a positive Stage-1 genus Euclidean DET input.

#### Exact Book ↔ Lean Object Correspondence Table (BKKPR Ch. 16 Prop. 16.2, PDF pp. 245 & 252–256)

| BKKPR Book Object / Step | Mathematical Role (PDF pp. 245, 252–256) | Lean Formalization Object / Module | Audit Status |
|---|---|---|---|
| Base surfaces `{W'_k}` | Stage-1 thickened punctured tori after tubing `W_k` | `(S1.T k).stage.toThickened.thickening` (`SwarmTorusStage1NeckHandoff`) | Exact match (`08C`) |
| Embedded Stage-0 transverse `{Σ_k}` | Embedded Stage-0 dual/transverse surfaces (`Σ_k ∩ W'_l = δ_{kl}`) | `Qv.Q.transverseSurface k` + pre-Stage-1 lifted parallel donor tori `SwarmLiftedParallelTorus` (`CdxUltra25B_79/80`) | Pre-Stage-1 reserve verified on `a4WitnessDETInput` (`08C`) |
| Stage-1 caps `{C_ℓ}` | Original outward A/B caps on `Σ_k` | `sep.M_A1 l`, `sep.M_B1 l` (`Extra05Round1SeparatedCapsV2`) | Exact match (`01..05`) |
| Parallel Stage-1 caps `{C'_n}` | Parallel caps pushed off `{C_ℓ}` (Figs. 16.10–16.11) | `sep.C_parA`, `sep.C_parB` / `extra05E_sub25_initCap sep x` | Class I `{C_ℓ} ∩ {C'_n} = ∅` = `sep.hCpar_disj_M1` |
| Lemma 15.3 warning (p. 245) | Finger moves cannot realize `μ(f) = 0` geometrically | `CaseASep_07A` + `08A/08B2`: all-Case-A `CdxUltra25WideGlobalPlanGen` forces `μ(C_parB) = 0` geometrically; uncovered wall cert excluded on `λ_M = 0`, covered cert survives | Proved & separated in `Euc4` (`07A`, `08A`, `08B2`) |
| Fig. 16.12 distinct-branch B–B (`p.1 ≠ y`) | Push `{C'_n} ∩ {C'_m}` down to `W'_k` and tube into parallel copy of `Σ_k` | `CdxUltra25B_75_DonorPoleExactTransfer4D` + `79_PrestageExactDonorAssignment4D` + `Sub25BInj_05` (`η_body` star budget) | Local exact donor-pole transfer & zero-radius-loss verified (`08C`) |
| Fig. 16.12 self-hit (`p.1 = y`) | Resolve self-intersection of `C'_n` via push-down + parallel `Σ_k` | `CdxUltra25B_75_SelfHitDomainTransfer4D` (domain-localized trimming in `modelPuncturedTorus4DInt`) | **OPEN:** piping trimmed boundary to donor pole + global multi-puncture surgery |
| Fig. 16.13 contraction `{S'_k}` & `{C''_p}` | Contract fresh `Σ^c_k` into `S'_k` to separate `{C''_p}` from `{C_ℓ}`, **allowing `{C''_p} ∩ {C''_q} ≠ ∅`** | `Stage2Surgery_V5:878,884–887` (`openCapsAvoidAllBodies`, `finiteAA..BB`), `V0_03B:161,164` (`hGA/hGB_openBody_clear_bB`, `hTop_pair`, `V0CanonicalInv2V3`) | Frozen V3 contract already matches Prop. 16.2 (`08C`) |

---

## RED-ALERT #1 (PREVIOUS — `CaseASep_07A` + `CaseASep_07`): `Frontier_Swarm_V15`, GPT Single-Hypothesis Target & BKKPR Ch. 16 Prop. 16.2 Classification

All findings below are formally proved and compiled in **`CaseASep_07A_WidePlanCaseACollapse4D`** (300 lines, 4 declarations) and **`CaseASep_07_V15AndGPTJointAudit4D`** (353 lines, 8 declarations), exported via **`CaseASep_CloseBGeneric4D.caseASep_v15_and_GPT_collapse_summary`** (`[propext, Classical.choice, Quot.sound]`, zero warnings, zero banned tokens). *(Note: Per `CaseASep_08A` above, uncovered `Sub25BInjGlobalWallCrossingCert` in `07` is excluded on `λ_M = 0` / even-intersection transverse caps; `08B` extends the conditional refutation to `CaseASepCoveredWallCrossingCert`, still conditional until instantiated on a full legal `TwoScaleGenuineSmoothCInfDETInput`.)*

### A. UNCONDITIONAL ALL-CASE-A COLLAPSE OF `CdxUltra25WideGlobalPlanGen` & GPT's SINGLE-HYPOTHESIS TARGET
Despite `CdxUltra25_46D_JointCoreEntryClosure4D.lean` (lines 165–168) stating *"No separate all-Case-A obligation is asserted once the actual wide data are given"*, we prove **unconditionally** — with **ZERO** glued-neck (`GN`), Voronoi-escape, `ClosedLoc`, or shell-radius hypotheses (strictly stronger than `CdxUltra25B_66.cdxUltra25B_wide_B_radius_lower_bound`) — that:
- **`caseASep_wideGlobalPlan_forces_all_caseA`**: EVERY `W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B` forces `∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false`.
  - *Proof mechanism:* `cdxUltra25_widePlanTEnd W.old p false` uses the Case-A bumped shell `cdxUltra25_widePinchedA`. If `y := (Sel.partner p.1 p.2).1` were Case-B (`y.2.1.isRight = true`), then its opposite branch `y_opp ≠ y` is Case-A (`!true = false`), and `W.old.hShell_col_opp p` forces `ε_s p < δ_col_opp t true < 1/2`. By Brouwer's fixed-point theorem (`brouwer_fixed_point_closedBall`) on the opposite collar slice `w ↦ s2bCollarOutPt false (rotAngle2D (τ_star p) (-e₀)) w (ε_s p)`, the slice hits `(G.C y_opp).disc.core`, and lies in the unbumped region `|v₁| ≤ (65/64) · (1/8) ≤ 15/32` (`cdxUltra25_widePinchedA_agrees_near_axis`), contradicting `W.core_other p false y_opp`.
- **`caseASep_jointWideCoreEntry_implies_selectedCaseA`** & **`caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA`**:
  - `CdxUltra25JointWideCoreEntry sep → CdxUltra25BSelectedCaseA sep`
  - `CdxUltra25BNoPuncturesOrCoreEntry sep → CdxUltra25BSelectedCaseA sep`
- **`caseASep_noPuncturesOrCoreEntry_implies_B_embedded_generic`**: GPT's `CdxUltra25BNoPuncturesOrCoreEntry sep` forces a generic family `G` whose B-side cores are **collectively smoothly embedded and pairwise disjoint** inside `M \ Z_open` (geometrically realizing `μ(C_parB) = 0`, contradicting BKKPR p. 226 / PDF p. 245 that Lemma 15.3 finger moves cannot realize `μ(f) = 0` geometrically!).

### B. UNIFIED REFUTATION OF ALL 10 ACTIVE GPT / V15 SLOT 2 / B-SEPARATION TARGETS
Combining `CaseASep_07A` with `CdxUltra25B_61`'s fixed-stage B-boundary wall-crossing and self-plumbing obstructions (`caseASep_active_targets_collapse_to_reselectedCaseA`, `caseASep_refute_GPT_singleHyp_of_wallCrossing`, `caseASep_refute_GPT_singleHyp_of_selfPlumbing`, `caseASep_refute_all_ten_targets_of_wallCrossing`, `caseASep_refute_all_ten_targets_of_selfPlumbing`), **ANY** admissible `ClosedLoc` Stage-1 configuration carrying a Stage-1 B-boundary `Sub25BInjGlobalWallCrossingCert` or `Sub25BInjGlobalSelfPlumbingCert` simultaneously refutes ALL TEN active targets:
1. **`CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred`** (**GPT single-hypothesis `JointReview` target** — takes ONLY `hNoPar`, no separate `Nonempty sep`!)
2. **`V0D03StageAwareCaseAChoice_ClosedLoc`** (**`Frontier_Swarm_V15` Slot 2**)
3. `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred`
4. `CdxUltra25BClosedLocRestoreChoice CdxUltra25BSeamComponentPred`
5. `CdxUltra25BClosedLocRestoreChoice CdxUltra25BVisibleComponentPred`
6. `CdxUltra25BClosedLocPostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred`
7. `CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedTaperSphereAnnuliPred`
8. `CdxUltra25BSelectedCleanWhitneyChoice` (plus **`caseASep_no_cleanBBWhitney_of_inner_hits_outerBSlab`** wrapping `CdxAstra25_InnerObstruction4D.cdxAstra25_whitney_requires_initial_slab_clearance`: `Sub25BInjCleanBBWhitneyData sep` is already empty whenever any strict-inner B-cap hits `sub25BInjOuterBSlabUnion Qv`!)
9. `CdxUltra25BInnerCandidateFactory`
10. `CdxUltra25BPostSeparationChoice (fun ... sep => Nonempty (CdxAstra25RelativeWhitneyData sep))`

### C. BKKPR CH. 16 PROP. 16.2 CLASSIFICATION vs FROZEN `V0Round1WitnessV3` (`SwarmTorusStage2BranchHandoff`)
Cross-checked verbatim against `sources/The+Disc+Embedding+Theorem+(Stefan+Behrens,+Boldizsar+Kalmar+etc.).pdf` (pp. 245 & 251–256, Lemma 15.3 & Proposition 16.2 Figs. 16.10–16.13):
- **Class I (`{C_ℓ}` vs `{C'_n}`, Figs. 16.10–16.11):** `sep.M_A1/M_B1` vs `sep.C_parA/C_parB`. Must be separated (`sep.hCpar_disj_M1`); Lemma 15.3 pushes `{C'_n}` off `{C_ℓ}` at the cost of creating new Class II intersections within `{C'_n}` (including B–B and B-self).
- **Class II (`{C'_n}` vs `{C'_n}`, Fig. 16.12):** BKKPR p. 226 (PDF p. 245) explicitly warns Lemma 15.3 **cannot** realize `μ(f) = 0` geometrically. Instead, Fig. 16.12 resolves cap–cap and self-intersections (A–A, A–B, **B–B**) by **pushing them down into the Stage-1 base surface `W'_k` (`S1.T k`) and tubing into parallel copies of the EMBEDDED Stage-0 transverse surfaces `Σ_k` (`Qv.Q.transverseSurface k`)**, then contracting a fresh copy of `Σ^c_k` into `S'_k` (Fig. 16.13) to keep Stage-2 caps `{C''_p}` off `{C_ℓ}` while **explicitly allowing `{C''_p}` to intersect each other**.
- **Frozen `V0Round1WitnessV3` / `SwarmTorusStage2BranchHandoff` ALREADY MATCHES BKKPR PROP. 16.2!** `SwarmTorusStage2BranchHandoff` requires pairwise-disjoint Stage-2 *bodies* and open caps avoiding all *bodies*, plus `finiteAA..BB` and `hTop_pair` against `M_B k`, placing **ZERO** mutual disjointness condition on Stage-2 caps `{C''_p}` and **ZERO** requirement that `S2_r1` come from `CdxUltra25WideBodyData` or all-Case-A `Sel`!
- **Architectural Recommendation (Zero Edits to Frozen `Inv2 = V0CanonicalInv2V3`):** Forcing `CdxUltra25WideGlobalPlan` or `V0D03StageAwareCaseAChoice_ClosedLoc` is **strictly stronger than BKKPR Prop. 16.2**. Genuine B–B resolution without hitting Wall/self-plumbing obstructions requires the book's Fig. 16.12 push-down to `S1.T k` + tubing into parallel copies of Stage-0 `Σ_k` (consistent with `CdxAstra25_DualSupport4D` and `CdxUltra25B_63_ExactDualNoBBHit4D`, which independently showed Stage-1 exact duals `M_B1` cannot tube B–B hits and push-downs must enter `S1.T k`).

### D. `Frontier_Swarm_V15` SLOT 3/4 HABITABILITY & POSITIVE-GENUS SAME-`Body` COEXISTENCE WITNESS
- **Not vacuous (fixed V14 defect):** Unlike retired V14 Slot 4 (`SpecV2`, vacuously true), V15 Slot 3/4 (`R2BSub25ChildAShellSpecV3`, `V0D04SelectedCaseAChildBOnWideBodyV3`, `V0D04JointCaseAR2BV3AndChildB`) eliminated the unbounded `‖fst q‖ < 1` vertical-slab contradiction.
- **Compiled Positive-Genus Same-`Body` Coexistence Witness (`caseASep_v15_positive_genus_sameBody_coexistence`):** On ANY legal `ClosedLoc` all-Case-A `(sep, G, Sel)` carrying a positive puncture `p : S2BPuncIdx Sel` (plus `hDual : S31CSub25DualSpherePieceV2`), constructs ONE concrete positive-genus selected wide body `D : CdxUltra25SelectedWideBodyData Sel'` (`0 < (D.B.branch p.1).g`) carrying SIMULTANEOUSLY on THAT SAME `D`:
  1. `Nonempty (Sub25SealOutCorBodyCert D.Body)`,
  2. Reserved `Cdx25P1` `ChildA` interior corridor disjoint from `⋃ x, (D.Body.branch x).bodyEnv`,
  3. Full regular `ChildB` meridian departure `E : Cdx25B2RegularAnnulus M` matching `((D.Body.branch p.1).bB i).map`,
  4. Punctured dual sphere `Sph'` on `⋃ y, (D.B.branch y).bodyEnv`,
  5. Radial-tapered `ChildB` exit `Cdx25BWideExitReady D.B p.1 (D.f p.1 i) Sph' d_tap`, AND
  6. Regular sphere-to-base `ChildB` turn annulus `C_turn` from `Sph'.b_punc` onto the retained base.
- **Honest Remaining Local Pieces (Not Yet Closed on Positive Genus):**
  - `ChildA`: constructing `R2BSub25ChildAShellSpecV3 D.Body` on positive genus (must thin the opposite generic cap `G.C y_opp` strictly below `1 - c_Lam / 64`, recorded in `caseASep_specV3_opposite_thinning_audit`),
  - `ChildB`: bridging the vertical base exit face of `C_turn` to the positive-time shell exit (`Cdx25BWideIncomingCorridor D.B p.1 (D.f p.1 i) Sph' d_tap`).

---

## RED-ALERT #2 (HISTORICAL — `CaseASep_06`, Accepted in `CLAUDE_LEAD_MSG_28`): `Sub25Seal` 3-Factory & Retired `V14` Audit

All findings below are formally proved and compiled in **`CaseASep_06_FactoryAndV14Audit4D`** (595 lines, 15 declarations, `[propext, Classical.choice, Quot.sound]`) and exported via **`CaseASep_CloseBGeneric4D.caseASep_factory_and_v14_audit_summary`**.

### 1. CRITICAL LIVE DEFECT IN `Frontier_Swarm_V14` / `Poincare4DTopological.lean` (`V0_03D_03`)
`Poincare4DTopological.lean` currently routes through `Frontier_Swarm_V14.poincare_4d_topological_of_four_witness_chain_sublemmas_SwarmV14`, whose Slot 3 (`V0D03CaseABodyWithR2BChildASpecV2`), Slot 4 (`V0D03SelectedCaseAChildBOnWideBody`), and 3-Slot (`V0D03JointCaseAR2BAndChildB`) still use the obsolete `R2BSub25ChildAShellSpecV2 D.Body`. Because `Cdx25P1_33.cdx25p1_childA_specV2_no_positive_genus` proves `R2BSub25ChildAShellSpecV2 D.Body` is impossible whenever any branch has positive genus:
- **V14 Slot 4 is VACUOUSLY TRUE (`caseASep_v14_slot4_vacuously_true : V0D03SelectedCaseAChildBOnWideBody`)** — proved unconditionally in 3 lines by contradiction on `D.hSpecV2` + `0 < (D.Body.branch x).genus`! **WARNING: This is a VACUITY DEFECT, NOT a geometric `ChildB` closure.** Any claim that V14 Slot 4 closes `ChildB` is vacuous.
- **V14 Slot 3 & V14 3-Slot are DIRECTLY OBSTRUCTED (`caseASep_v14_slot3_forces_global_core_inj`, `caseASep_no_v14_slot3_of_crossingOrSelf`)**: either `V0D03CaseABodyWithR2BChildASpecV2` or `V0D03JointCaseAR2BAndChildB` forces EVERY admissible `ClosedLoc` all-Case-A `sep` to possess a generic family `G'` over the SAME `sep` with **zero punctures** (`∀ z, Sel'.P z = ∅`) and **global collective core injectivity** across ALL A–A, A–B, and B–B pairs. Hence BOTH are **directly refuted** on any `ClosedLoc` all-Case-A input carrying **any** Hopf-linked crossing slab (even A–B!) or single-cap self-plumbing!
- **Recommended V14 Owner Fix (do NOT edit V14 from `CaseASep_*`):** replace `R2BSub25ChildAShellSpecV2 D.Body` in `V0_03D_03` / `Frontier_Swarm_V14` with compiled `Cdx25P1_35.Cdx25p1ChildAPathSpec D.Body` (`cdx25p1_childA_of_pathSpec`), `R2B_09D1B.R2BSub25ChildAShellSpecV3 D.Body` (once compiled), or directly `CdxUltra25_46D`'s `CdxUltra25WideCoreEntryCap`.

### 2. Exact Catch-22 of `Sub25SealConcrete{Body,ChildA,ChildB}Factory` on `sub25SealOutCorSpec` & Arbitrary `Spec`
- **Why `sub25SealOutCorSpec` is TOO WEAK for `ChildA` and `ChildB`:**
  - `Sub25SealOutCorBodyCert` places **zero geometric constraints** on the `ChildB` attaching circle `bB` (`caseASep_no_outCorChildBFactory_of_remote_attachment` lifts `Cdx25P1_11` to `¬ Sub25SealConcreteChildBFactory sub25SealOutCorSpec` whenever any admissible input exhibits a `Sub25SealOutCorBodyCert`-certified positive-genus body whose `bB` has a point outside `outCaps.toF3S2.clean.M_opp`).
  - `Sub25SealOutCorBodyCert` also omits any corridor/unlinking guard in `M_opp \ (Body ∪ S1 ∪ Ext)` (`caseASep_childA_empty_of_linked_obstacle` proves `Sub25SealConcreteChildACap` is empty whenever `bA` links a closed obstacle inside `M_opp`; `caseASep_childA_implies_target_eligible` proves every `Sub25SealConcreteChildACap` forces `CdxUltra25OutCorTargetEligible`).
- **Why tightening `Spec` to ANY Case-A-only shell spec breaks `BodyFactory` (even given `CdxUltra25_53B`):**
  - While `CdxUltra25_53B.cdxUltra25_B_self_target_eligible` shows every B-side branch has a **Case-B** self-target under `CdxUltra25OutCorTargetEligible` (making `CdxUltra25_52B`'s `¬ ∃ z, CdxUltra25OutCorTargetEligible` vacuous on B-branches), `CdxUltra25_53B` does **NOT** supply a **Case-A** target.
  - `caseASep_no_caseABodyFactory_of_A_isolated_crossingOrSelf` and `caseASep_no_outCorCaseACertFactory_of_A_isolated_crossingOrSelf` prove that **ANY** Case-A-only concrete `Spec` (including `OutCorCaseABodyCertWithMargin`) refutes `Sub25SealConcreteBodyFactory Spec` on any A-isolated B–B crossing slab or single-cap self-plumbing (using `caseASep_selfPlumbing_forces_genus` + `caseASep_branch_genus_pos_has_hitting_target`).
- **Exact Universal Compatibility Theorem (`caseASep_exists_compatible_spec_iff_jointFactory`):**
  - Across **ALL** `Spec : Sub25SealBodySpecFamily`, simultaneous 3-factory compatibility
    `(∃ Spec, Sub25SealConcreteBodyFactory Spec ∧ Sub25SealConcreteChildAFactory Spec ∧ Sub25SealConcreteChildBFactory Spec)`
    is **logically equivalent** to `Cdx25BJointBodyCapsFactory` (witnessed by `caseASepCanonicalJointSpec`), which **still** universally quantifies over `∀ S1` (without `V0Stage1ClosedLocalFillClear`) and `∀ sep G Sel` (fixed `sep` with arbitrary B–B crossings and Case-B targets).
  - By contrast, **`CdxUltra25_45` (`CdxUltra25WideDirectCaps`)**, **`CdxUltra25_46D` (`cdxUltra25_sub25V3_of_initial_or_joint_coreEntry`)**, and **`CdxUltra25B_02C`** bypass BOTH the universal `∀ Body` split AND the universal `∀ sep G Sel` quantifier.

---

## Strict Closure & Honesty Disposition

- **Frozen integrity preserved:** `Inv2 = V0CanonicalInv2V3` and all frozen/sibling/synced files (`V0_03*`, `Frontier_Swarm_V*`, `Poincare4DTopological.lean`, `CdxUltra25_*`, `OutCor_*`, `Sub25Seal_*`, `R2B_*`, `Cdx25P1_*`, `05E_*`, Pillar B files, `lakefile.toml`, `sources/`) were **never edited**.
- **Scope — do NOT promote conditional constructions to unconditional V3 closure:**
  - Unconditional outer-collar (`1/2 ≤ ‖u‖`) collective B-core injectivity for **every** `sep`, unconditional inner-only reduction of `M_B1` cleanliness, constructive `thinHalfCollar_v5` B-replacement from inner-clean `sep.M_B1` (eliminating ALL Case-B shells with zero hypotheses on original `sep.C_parB`), and guard-free bridges into `CdxUltra25_23/27/28/45/46D` and `CdxUltra25B_03C/07` are **formally proved**.
  - **Exact 4D topological obstructions proved:** For an **arbitrary** fixed `sep : Extra05Round1SeparatedCapsV2`, an unconditional B-core-injective `Extra05EGenericCapFamily` confined inside `Set.range (extra05E_sub25_initCap sep x).disc.framing` (`G.sub`) **cannot exist in general**: both two-cap Hopf-linked B–B crossing slabs (`CaseASepBBCrossingSlabCert`, witnessed non-vacuously by smooth embedded caps in `Euc4`) and single-cap self-plumbings (`CaseASepSelfPlumbingCert`) force a B-side core collision in **every** `G` (and positive genus `0 < (Body.branch x).genus` in **every** `Body`) over fixed `sep`.
  - **Sharp converse obstructions** prove that BOTH `hMB1_inj` (`M_B1` self-hits and `M_B1`–`M_B1` pair hits) AND `hMB1_disj_MA1` (`M_A1`–`M_B1` cross-hits) are strictly necessary for small-offset parallel push-off `(sep.M_B1 l).swarmParSubCap`: any core collision of `sep.M_B1` is automatically interior and transverse (by `sep.hM1_hit_inner` + `sep.hM1_hit_transv`), forcing all sufficiently small-offset parallel subcaps to retain self-intersections, pairwise B–B intersections, or `sep.M_A1` collisions (via `CdxUltra25_46C`).
  - Therefore, **unconditional** B-separation for arbitrary immersed `sep.M_B1` (with algebraically cancelling, non-empty intersections) requires genuinely cancelling those intersections (embedded framed Whitney moves or macro detours leaving `M_B1`'s small framing tube), not mere `G.sub`-confined perturbation or small-offset parallel push-off.

---

## 1. Mathematical & Formal Results (`CaseASep_01` → `CaseASep_CloseBGeneric4D`)

### Positive Constructions (Eliminating All Case-B Shells)

1. **`CaseASep_01_OuterCollarBInj4D`** (298 lines; imported read-only by sibling `CdxUltra25B_03B`):
   - `caseASep_capB_outer_injOn`: `outCaps.toF3S2.clean.capB l` is globally injective on its entire outer half-collar `{1/2 ≤ ‖p.1‖}`.
   - `caseASep_initB_outer_collar_collective_inj`: **Unconditionally** for any `sep`, ALL initial B-side caps `extra05E_sub25_initCap sep x` (`x.2.1.isRight = true`) are collectively injective on `{u : ClosedD2 | 1/2 ≤ ‖u‖}`.
   - `caseASep_initB_core_inj_iff_inner` & `caseASep_exists_B_core_inj_generic_of_inner_B_cores`: reduces full-disk B-core injectivity (and `CdxUltra25_27` Case-A-only selection) to `{‖u‖ < 1/2}` collective injectivity plus inner-to-outer avoidance.

2. **`CaseASep_02_HalfThinInjectivity4D`** (360 lines):
   - `caseASep_exists_open_nhd_injOn`, `caseASep_thinHalfCollar_monotone_nhd`, `caseASep_thinHalfCollar_inner_monotone_nhd`, and `caseASep_exists_thinHalfCollar_family_inj_pw_avoid`: simultaneous outer-half-collar-preserving family thinning yielding globally injective, pairwise disjoint full framings avoiding per-index closed inner obstacles on `{‖p.1‖ ≤ 1/2}`.

3. **`CaseASep_03A_InnerPushoffObs4D`** (498 lines) & **`CaseASep_03B_BReplacementPushoff4D`** (504 lines):
   - Constructs the complete closed inner push-off obstacle `caseASepInnerPushoffObs`, thins clean `sep.M_B1` via `CaseASep_02`, and replaces `sep.C_parB` by its parallel subcaps, producing a literal `sep' : Extra05Round1SeparatedCapsV2Gen` preserving `(hG_eq, M_A1, M_B1, Z_fill_sep)` identically whose initial B-side caps are globally collectively core-injective — with **zero** hypotheses on original `sep.C_parB`.

4. **`CaseASep_05_DirectV3AndSharpPushoff4D`** (501 lines — Sections 1–2):
   - `caseASep_MB1_inj_iff_inner` & `caseASep_MB1_disj_MA1_iff_inner`: unconditional inner-only equivalence via `sep.hM1_hit_inner`.
   - `caseASep_innerCandidateGeom_of_clean_MB1` & `caseASep_innerCandidateGeom_of_orig_M1_clean`: directly inhabit `CdxUltra25BInnerCandidateGeom sep` (`CdxUltra25B_03C`).
   - `caseASep_round1_direct_of_inner_B_cores`, `caseASep_round1_coreEntry_of_clean_MB1`, `caseASep_round1_of_clean_MB1_and_selectedDirectChildLeaf`: **guard-free** literal `V0Round1WitnessV3` closures via `CdxUltra25_45`, `CdxUltra25_46D`, and `CdxUltra25B_07`.

### Exact 4D Obstructions, Sharp Converse Necessity & Slot #2 Factory / V14 Audit

5. **`CaseASep_04_BBLinkingObstruction4D`** (586 lines; imported read-only by siblings `CdxUltra25_46C` & `CdxUltra25_52B`):
   - `caseASep_crossing_disks_intersect`: self-contained 4D Brouwer fixed-point crossing-disk theorem in `ClosedD2 × ClosedD2`.
   - `CaseASepBBCrossingSlabCert` / `caseASep_generic_pair_hits_of_crossingSlab` / `caseASep_no_caseA_only_of_crossingSlab`.
   - `CaseASepSelfPlumbingCert` / `caseASep_generic_self_hits_of_selfPlumbing` / `caseASep_no_caseA_only_of_selfPlumbing`.
   - `caseASep_local_crossing_B_pair_obstruction`: concrete smooth non-vacuity in `M = Euc4`.

6. **`CaseASep_05_DirectV3AndSharpPushoff4D`** (Section 3):
   - `caseASep_swarmParSubCap_uniform_close`, `caseASep_MB1_selfHit_forces_small_parSubCap_selfHit`, `caseASep_MB1_pairHit_forces_small_parSubCap_pairHit`, `caseASep_MA1_MB1_hit_forces_small_parSubCap_hit_MA1`.

7. **`CaseASep_06_FactoryAndV14Audit4D`** (595 lines — `Msg 27 §3.2` / `V14` Audit):
   - **Section 1 (Self-Plumbing Genus Forcing):** `caseASep_selfPlumbing_arbitrary_cap_hits`, `caseASep_selfPlumbing_forces_genus` — extends `CaseASep_04` self-plumbing to arbitrary smooth caps without genericity/`Z_open`, forcing `0 < (Body.branch x).genus` in every `Body`.
   - **Section 2 (All-Case-A Body & Factory Refutations):** `caseASep_branch_genus_pos_has_hitting_target`, `caseASep_no_allCaseA_body_of_A_isolated_crossingSlab`, `caseASep_no_allCaseA_body_of_A_isolated_selfPlumbing`, `caseASep_no_caseABodyFactory_of_A_isolated_crossingOrSelf`, `caseASep_no_outCorCaseACertFactory_of_A_isolated_crossingOrSelf`.
   - **Section 3 (3-Factory Compatibility Equivalence & `sub25SealOutCorSpec` Refutations):** `caseASepCanonicalJointSpec`, `caseASep_exists_compatible_spec_iff_jointFactory`, `caseASep_childA_implies_target_eligible`, `caseASep_childA_empty_of_linked_obstacle`, `caseASep_no_outCorChildBFactory_of_remote_attachment`.
   - **Section 4 (`Frontier_Swarm_V14` / `V0_03D_03` Audit):** `caseASep_v14_slot4_vacuously_true`, `caseASep_v14_slot3_forces_global_core_inj`, `caseASep_no_v14_slot3_of_crossingOrSelf`.

8. **`CaseASep_07A_WidePlanCaseACollapse4D`** (300 lines — **NEW Unconditional Wide-Plan Collapse**):
   - `caseASep_wideGlobalPlan_forces_all_caseA`: EVERY `W : CdxUltra25WideGlobalPlanGen` unconditionally forces all punctures to be Case-A (via Brouwer fixed-point on `W.old.tr y_opp` + `cdxUltra25_widePinchedA_agrees_near_axis` + `W.core_other`).
   - `caseASep_jointWideCoreEntry_implies_selectedCaseA`, `caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA`, `caseASep_noPuncturesOrCoreEntry_implies_B_embedded_generic`.

9. **`CaseASep_07_V15AndGPTJointAudit4D`** (353 lines — **NEW `V15` & GPT Joint Habitability Audit**):
   - **Section 1 (Unified 10-Target Refutation):** `caseASep_active_targets_collapse_to_reselectedCaseA`, `caseASep_refute_GPT_singleHyp_of_wallCrossing`, `caseASep_refute_GPT_singleHyp_of_selfPlumbing`, `caseASep_refute_all_ten_targets_of_wallCrossing`, `caseASep_refute_all_ten_targets_of_selfPlumbing`, `caseASep_no_cleanBBWhitney_of_inner_hits_outerBSlab`.
   - **Section 2 (`V15` Positive-Genus Same-`Body` Coexistence & `SpecV3` Audit):** `caseASep_v15_positive_genus_sameBody_coexistence`, `caseASep_specV3_opposite_thinning_audit`.

10. **`CaseASep_08A1_LocalHomeoDegree4D`** (534 lines), **`CaseASep_08A2_CrossingHomotopy4D`** (317 lines), & **`CaseASep_08A_WallCertParityExclusion4D`** (513 lines — **NEW Unconditional Even-Parity Wall-Cert Exclusion**):
    - `caseASep08A_localSphereDegree_pm_one_of_localHomeo`, `caseASep08A_stereo_localHomeo_of_open_injOn`, `caseASep08A_sphereExt_degree_one`, `caseASep08A_crossing_localDegree_pm_one`.
    - `caseASep_globalWallCrossing_forces_odd_transverse_hits`, `caseASep_no_globalWallCrossing_of_even_transverse_caps`, `caseASep_no_globalWallCrossing_of_paired_transverse_caps`, `caseASep_no_globalWallCrossing_stage4_of_even_parB`.

11. **`CaseASep_08B1_CoveredCertAndModelCaps4D`** (584 lines), **`CaseASep_08B1B_Euc4EvenTransv4D`** (215 lines), **`CaseASep_08B2_CoveredLiftAndSeparation4D`** (569 lines), & **`CaseASep_08B_CoveredCertAndPositiveAudit4D`** (217 lines — **NEW Covered Wall-Cert `Euc4` Separation & Positive-Genus `p`-Origin Audit**):
    - `CaseASepCoveredWallCrossingCert`, `caseASep_coveredWallCrossing_caps_intersect`, `caseASep08B_no_uncovered_wallCert`, `caseASep_euc4_even_inter_separates_covered_from_uncovered`.
    - `caseASep_no_reselectedCaseA_of_coveredWallCrossing`, `caseASep_refute_GPT_singleHyp_of_coveredWallCrossing`, `caseASep_empty_stage2_punctures_of_empty_parTorus`, `caseASep_positiveJoint_upstream_and_p_origin_audit`.

12. **`CaseASep_08C_Prop162TransferAudit4D`** (275 lines — **NEW BKKPR Ch. 16 Prop. 16.2 Transfer & Frozen V3 Contract Audit**):
    - `caseASep_prop162_prestage_donor_distinct_vs_self_audit`, `caseASep_prop162_star_and_topCap_zero_radius_loss_audit`, `caseASep_prop162_frozen_V3_contract_audit`, `caseASep_prop162_positive_stage1_donor_reserve_witness`.

13. **`CaseASep_CloseBGeneric4D`** (389 lines):
    - End-to-end bridges (`caseASep_round1_of_inner_B_cores_and_caseA_build`, `caseASep_round1_of_clean_MB1_and_caseA_build`, `caseASep_widePlan_of_clean_MB1`, `caseASep_round1_of_orig_M1_clean_and_caseA_build`) and master obstruction/audit summaries (`caseASep_fixed_sep_obstructions_summary`, `caseASep_sharp_pushoff_converse_summary`, `caseASep_factory_and_v14_audit_summary`, `caseASep_v15_and_GPT_collapse_summary`, `caseASep_msg32_wallCert_separation_and_positive_audit`, `caseASep_msg33_stage4_parity_and_prop162_V3_audit`).

---

## 2. Build Verification, Hashes & Frozen Integrity

Final single-target queued build command (executed via mandatory `../tmp/lean_slot_exec.sh`):
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D
```

- **Result:** `exit 0` (`Build completed successfully (4698 jobs).`)
- **Modules compiled:** **18 / 18** (all `< 600` lines; max 595 lines; 7,608 total lines)
- **Target warnings / errors:** **0**
- **Raw whole-word banned-token scan (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `native_decide`):** **0** across all 18 files (including comments!)
- **Verified `#print axioms` endpoints:** **103 / 103** strictly `[propext, Classical.choice, Quot.sound]`

| Module (`Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_...`) | Lines | Source SHA-256 | `.olean` SHA-256 |
|---|---:|---|---|
| `CaseASep_01_OuterCollarBInj4D` | 298 | `0d8a05e95e7b4725c5b7bd77d2a429925a556e64d8b92cf1dd56940b316b4993` | `1010d068434431e7a503d0e0f896e7bb3f54fd13af43ce037c66c79352479d70` |
| `CaseASep_02_HalfThinInjectivity4D` | 360 | `2887ca72f8da2a9103b9d1da846e0a85f41be3b71e365384b609e2b3166dc4ff` | `b56a37f566b9d13cdcd841f56f348b5f8a7099659bc36a97016a0f44c39582f6` |
| `CaseASep_03A_InnerPushoffObs4D` | 498 | `3cbe82c8a94f87b653760a4447c16676e3a1f2a362ad8297a3e247b2f92b20a9` | `5f8b303552580eacd2f36d55d3b385c793ee1c26d1be1592f413c0a4ad6029d0` |
| `CaseASep_03B_BReplacementPushoff4D` | 504 | `fc917f67764ca3b9eba0a29897f77f8c26dfe46795cb5c05d2fe619446a25168` | `0f5b6499a0a717884ab0442a90810814fdabf13e063d610da54e5a93fc66843f` |
| `CaseASep_04_BBLinkingObstruction4D` | 586 | `d3a2a71464e04b955eb4b50c928b263e3133cd8c807d6b654f1565e0d50c1898` | `85319fd8e448a5d2cb7a820c6e99211ffa7baa43a9ef91a5bf81cde8aedd07e0` |
| `CaseASep_05_DirectV3AndSharpPushoff4D` | 501 | `c4fc6652499b7816a82781aea3edbae30b9392706f4725af25cc9f26b931b9ec` | `857caaa31086048188b37ad399b997c2b479f80522392daa30c3c5fde5667b3f` |
| `CaseASep_06_FactoryAndV14Audit4D` | 595 | `96125b93246854f90c3c85c002c0f45750e5683976ef74870672db8f6f9ea20f` | `0a6563cb873fe43b04715623cd660e7cff1bcca518b2ca69c9f83e2698941387` |
| `CaseASep_07A_WidePlanCaseACollapse4D` | 300 | `45b595ad0695c7db4ac0f47d9a81cb8214e71ec9909cf01a552bf2ff2dd5165a` | `a714b23f7547aa7f6fe4cb9dffa839167ddffccbedb9daa92a9655bd412f0c1c` |
| `CaseASep_07_V15AndGPTJointAudit4D` | 353 | `7855850341972e2341b27f4bc1bfb6d9ca74d08a2ffabd6df5b19361d49a51fe` | `f952f1dfefcc6f310775f4c529cd93a88e08c0824530c34c48a963f0a462d190` |
| `CaseASep_08A1_LocalHomeoDegree4D` | 534 | `7065bd6bcd6ea1127d9bd50c0fd9581a0dcd5d3775ba085bf88e0e202edbdb62` | `b6965aecd1fbaad58ab7cc72a2e19147d8ca125284d7850dbff2a55b843cb9e7` |
| `CaseASep_08A2_CrossingHomotopy4D` | 317 | `7468c14f7dd6e7113c8c79a3d6beded7aef95ad99b274287ead0c8303d90a2da` | `2e346a8627475ec55f59acec7ffa6372f88945a9f18980958e7e7b562f0bd602` |
| `CaseASep_08A_WallCertParityExclusion4D` | 513 | `4bda0505597f0adc7d33e41b3e381b38de3bfd457f4c51998e07d62b76d5c2c5` | `bae9d19b377d9427728384a0649b91f8173f7d37fd9410ce563d8de456fb7d0d` |
| `CaseASep_08B1_CoveredCertAndModelCaps4D` | 584 | `c6920a747c81e23510b66264567c85a21a7cb47c980d785cac7a50f7ee03417e` | `d793060ca585f8c5519b0beea8c3240130524d7e33bc511ecfdf2a284200e465` |
| `CaseASep_08B1B_Euc4EvenTransv4D` | 215 | `59aa7d384259e1a1fba8fd1896ed2a09dc4960428b19c919b2bd576475d48eaf` | `05146c9354a5e45331f96c96b541b2dd4ec16c3b3679053c444efc75de3e2f8e` |
| `CaseASep_08B2_CoveredLiftAndSeparation4D` | 569 | `76a7d017f976498b138c68e6cfc2d58e5f37c0bc8ef44e1037083dec616be726` | `58dd28dba94c956701b43ad0980afd4296e4fbd56e895977f3e23eb106b3cfd9` |
| `CaseASep_08B_CoveredCertAndPositiveAudit4D` | 217 | `fc6401c293b83ad93a842a62c9f98637b24abef7c032ec55b22eb272c32b43b2` | `911a8621c388531650bb13647ba8622507255795cc0cfff810ed6ce379b1598a` |
| `CaseASep_08C_Prop162TransferAudit4D` | 275 | `c1047d9f54bc3939116dc7ac424e594f45e67cbd08e85c095e508c59b76be6b3` | `4420d91829a187e8395a8a9f67ed176f64aacbdbf3682a80d5deb9205dedc73c` |
| `CaseASep_CloseBGeneric4D` | 389 | `e2db1a737be836485b66df574cba46202435b3624ccaadade6eb93994e3b5421` | `f8972991ee41999e4a9b1f73a7e87e3ae729cbb7f8cb6b356d9d3da124dd3573` |

### Frozen Interface Integrity
- `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D.lean`: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185` (unchanged)
- `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D.lean`: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136` (unchanged)
- `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D.lean`: `57f0bc3384ebd57ae9b2a5f461b523d0258ccece6f13296c5c7b06236cfdacf9` (unchanged)
- `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery_V5.lean`: `4f780f03ce81f4245bcfb23b8d4418e70d4abb031be1a908e99bab6cd779f35c` (unchanged)
- `Poincare4DModern/Final/Frontier_Swarm_V15.lean`: `a55784ee04b5d3e1eec47d6a55f9928d884b82e74d19f8b8133990eab73663e6` (unchanged)
- `Poincare4DModern/Final/Poincare4DTopological.lean`: `cc2d50a6e69551b002c8cd09a0a47b04012f310d03e3f06d74c9ac035b059d1c` (unchanged)

---

## 3. Verbatim `#print axioms` Output (All 18 Modules, 103 Declarations)

```text
ℹ [4201/4317] Replayed Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D.lean:291:0: 'Poincare4DModern.Core.caseASep_modelMeridianB_mem_imgBall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D.lean:292:0: 'Poincare4DModern.Core.caseASep_capB_outer_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D.lean:293:0: 'Poincare4DModern.Core.caseASep_initB_outer_mem_cornerBall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D.lean:294:0: 'Poincare4DModern.Core.caseASep_initB_outer_collar_collective_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D.lean:295:0: 'Poincare4DModern.Core.caseASep_initB_core_inj_iff_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D.lean:296:0: 'Poincare4DModern.Core.caseASep_exists_B_core_inj_generic_of_inner_B_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4202/4317] Replayed Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:348:0: 'Poincare4DModern.Core.caseASepSHalf_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:349:0: 'Poincare4DModern.Core.caseASepSHalf_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:350:0: 'Poincare4DModern.Core.caseASepSInner_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:351:0: 'Poincare4DModern.Core.caseASepSInner_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:352:0: 'Poincare4DModern.Core.caseASep_exists_open_nhd_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:353:0: 'Poincare4DModern.Core.caseASepThinHandle_apply_framing' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:354:0: 'Poincare4DModern.Core.caseASepThinHandle_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:355:0: 'Poincare4DModern.Core.caseASep_thinHalfCollar_monotone_nhd' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:356:0: 'Poincare4DModern.Core.caseASep_thinHalfCollar_inner_monotone_nhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:357:0: 'Poincare4DModern.Core.caseASep_exists_thinHalfCollar_inj_room_avoid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D.lean:358:0: 'Poincare4DModern.Core.caseASep_exists_thinHalfCollar_family_inj_pw_avoid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4203/4317] Replayed Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D.lean:488:0: 'Poincare4DModern.Core.caseASep_swarmParSubCap_framing_congr_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D.lean:489:0: 'Poincare4DModern.Core.caseASep_swarmParSubCap_range_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D.lean:490:0: 'Poincare4DModern.Core.caseASep_swarmParSubCap_core_eq_framing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D.lean:491:0: 'Poincare4DModern.Core.caseASep_replace_sep_CparB' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D.lean:492:0: 'Poincare4DModern.Core.caseASepInnerPushoffObs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D.lean:493:0: 'Poincare4DModern.Core.caseASep_innerPushoffObs_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D.lean:494:0: 'Poincare4DModern.Core.caseASep_MB1_half_eq_capB' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D.lean:495:0: 'Poincare4DModern.Core.caseASep_innerPushoffObs_disj_SInner' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D.lean:496:0: 'Poincare4DModern.Core.caseASep_MB1_half_inj_and_pw' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [4227/4317] Replayed Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03B_BReplacementPushoff4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03B_BReplacementPushoff4D.lean:499:0: 'Poincare4DModern.Core.caseASep_exists_embedded_B_sep_preserve_base_of_clean_MB1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03B_BReplacementPushoff4D.lean:500:0: 'Poincare4DModern.Core.caseASep_exists_embedded_B_sep_of_clean_MB1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03B_BReplacementPushoff4D.lean:501:0: 'Poincare4DModern.Core.caseASep_exists_B_core_inj_generic_of_clean_MB1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03B_BReplacementPushoff4D.lean:502:0: 'Poincare4DModern.Core.caseASep_exists_B_core_inj_generic_of_orig_M1_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4369/4372] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D.lean:579:0: 'Poincare4DModern.Core.caseASep_crossing_disks_intersect' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D.lean:580:0: 'Poincare4DModern.Core.caseASep_generic_pair_hits_of_crossingSlab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D.lean:581:0: 'Poincare4DModern.Core.caseASep_generic_self_hits_of_selfPlumbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D.lean:582:0: 'Poincare4DModern.Core.caseASep_no_caseA_only_of_crossingSlab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D.lean:583:0: 'Poincare4DModern.Core.caseASep_no_caseA_only_of_selfPlumbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D.lean:584:0: 'Poincare4DModern.Core.caseASep_local_crossing_B_pair_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4371/4372] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:489:0: 'Poincare4DModern.Core.caseASep_MB1_inj_iff_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:490:0: 'Poincare4DModern.Core.caseASep_MB1_disj_MA1_iff_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:491:0: 'Poincare4DModern.Core.caseASep_innerCandidateGeom_of_clean_MB1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:492:0: 'Poincare4DModern.Core.caseASep_innerCandidateGeom_of_orig_M1_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:493:0: 'Poincare4DModern.Core.caseASep_round1_direct_of_inner_B_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:494:0: 'Poincare4DModern.Core.caseASep_round1_coreEntry_of_clean_MB1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:495:0: 'Poincare4DModern.Core.caseASep_round1_of_clean_MB1_and_selectedDirectChildLeaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:496:0: 'Poincare4DModern.Core.caseASep_swarmParSubCap_uniform_close' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:497:0: 'Poincare4DModern.Core.caseASep_MB1_selfHit_forces_small_parSubCap_selfHit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:498:0: 'Poincare4DModern.Core.caseASep_MB1_pairHit_forces_small_parSubCap_pairHit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean:499:0: 'Poincare4DModern.Core.caseASep_MA1_MB1_hit_forces_small_parSubCap_hit_MA1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4428/4429] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:579:0: 'Poincare4DModern.Core.caseASep_selfPlumbing_arbitrary_cap_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:580:0: 'Poincare4DModern.Core.caseASep_selfPlumbing_forces_genus' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:581:0: 'Poincare4DModern.Core.caseASep_branch_genus_pos_has_hitting_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:582:0: 'Poincare4DModern.Core.caseASep_no_allCaseA_body_of_A_isolated_crossingSlab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:583:0: 'Poincare4DModern.Core.caseASep_no_allCaseA_body_of_A_isolated_selfPlumbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:584:0: 'Poincare4DModern.Core.caseASep_no_caseABodyFactory_of_A_isolated_crossingOrSelf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:585:0: 'Poincare4DModern.Core.caseASep_no_outCorCaseACertFactory_of_A_isolated_crossingOrSelf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:586:0: 'Poincare4DModern.Core.caseASepCanonicalJointSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:587:0: 'Poincare4DModern.Core.caseASep_exists_compatible_spec_iff_jointFactory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:588:0: 'Poincare4DModern.Core.caseASep_childA_implies_target_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:589:0: 'Poincare4DModern.Core.caseASep_childA_empty_of_linked_obstacle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:590:0: 'Poincare4DModern.Core.caseASep_no_outCorChildBFactory_of_remote_attachment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:591:0: 'Poincare4DModern.Core.caseASep_v14_slot4_vacuously_true' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:592:0: 'Poincare4DModern.Core.caseASep_v14_slot3_forces_global_core_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_06_FactoryAndV14Audit4D.lean:593:0: 'Poincare4DModern.Core.caseASep_no_v14_slot3_of_crossingOrSelf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4578/4580] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D.lean:295:0: 'Poincare4DModern.Core.caseASep_wideGlobalPlan_forces_all_caseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D.lean:296:0: 'Poincare4DModern.Core.caseASep_jointWideCoreEntry_implies_selectedCaseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D.lean:297:0: 'Poincare4DModern.Core.caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D.lean:298:0: 'Poincare4DModern.Core.caseASep_noPuncturesOrCoreEntry_implies_B_embedded_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4579/4580] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D.lean:344:0: 'Poincare4DModern.Core.caseASep_active_targets_collapse_to_reselectedCaseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D.lean:345:0: 'Poincare4DModern.Core.caseASep_refute_GPT_singleHyp_of_wallCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D.lean:346:0: 'Poincare4DModern.Core.caseASep_refute_GPT_singleHyp_of_selfPlumbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D.lean:347:0: 'Poincare4DModern.Core.caseASep_refute_all_ten_targets_of_wallCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D.lean:348:0: 'Poincare4DModern.Core.caseASep_refute_all_ten_targets_of_selfPlumbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D.lean:349:0: 'Poincare4DModern.Core.caseASep_no_cleanBBWhitney_of_inner_hits_outerBSlab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D.lean:350:0: 'Poincare4DModern.Core.caseASep_v15_positive_genus_sameBody_coexistence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D.lean:351:0: 'Poincare4DModern.Core.caseASep_specV3_opposite_thinning_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4580/4698] Replayed Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A1_LocalHomeoDegree4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A1_LocalHomeoDegree4D.lean:530:0: 'Poincare4DModern.Core.caseASep08A_localSphereDegree_pm_one_of_localHomeo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A1_LocalHomeoDegree4D.lean:531:0: 'Poincare4DModern.Core.caseASep08A_stereo_localHomeo_of_open_injOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A1_LocalHomeoDegree4D.lean:532:0: 'Poincare4DModern.Core.caseASep08A_sphereExt_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [4581/4698] Replayed Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A2_CrossingHomotopy4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A2_CrossingHomotopy4D.lean:315:0: 'Poincare4DModern.Core.caseASep08A_crossing_localDegree_pm_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4582/4698] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A_WallCertParityExclusion4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A_WallCertParityExclusion4D.lean:508:0: 'Poincare4DModern.Core.caseASep_globalWallCrossing_forces_odd_transverse_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A_WallCertParityExclusion4D.lean:509:0: 'Poincare4DModern.Core.caseASep_no_globalWallCrossing_of_even_transverse_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A_WallCertParityExclusion4D.lean:510:0: 'Poincare4DModern.Core.caseASep_no_globalWallCrossing_of_paired_transverse_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A_WallCertParityExclusion4D.lean:511:0: 'Poincare4DModern.Core.caseASep_no_globalWallCrossing_stage4_of_even_parB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4583/4698] Replayed Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B1_CoveredCertAndModelCaps4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B1_CoveredCertAndModelCaps4D.lean:582:0: 'Poincare4DModern.Core.caseASep_coveredWallCrossing_caps_intersect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4584/4698] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B1B_Euc4EvenTransv4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B1B_Euc4EvenTransv4D.lean:213:0: 'Poincare4DModern.Core.caseASep08B_no_uncovered_wallCert' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [4585/4698] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B2_CoveredLiftAndSeparation4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B2_CoveredLiftAndSeparation4D.lean:567:0: 'Poincare4DModern.Core.caseASep_euc4_even_inter_separates_covered_from_uncovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4696/4698] Replayed Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08C_Prop162TransferAudit4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08C_Prop162TransferAudit4D.lean:270:0: 'Poincare4DModern.Core.caseASep_prop162_prestage_donor_distinct_vs_self_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08C_Prop162TransferAudit4D.lean:271:0: 'Poincare4DModern.Core.caseASep_prop162_star_and_topCap_zero_radius_loss_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08C_Prop162TransferAudit4D.lean:272:0: 'Poincare4DModern.Core.caseASep_prop162_frozen_V3_contract_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08C_Prop162TransferAudit4D.lean:273:0: 'Poincare4DModern.Core.caseASep_prop162_positive_stage1_donor_reserve_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4697/4698] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B_CoveredCertAndPositiveAudit4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B_CoveredCertAndPositiveAudit4D.lean:212:0: 'Poincare4DModern.Core.caseASep_no_reselectedCaseA_of_coveredWallCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B_CoveredCertAndPositiveAudit4D.lean:213:0: 'Poincare4DModern.Core.caseASep_refute_GPT_singleHyp_of_coveredWallCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B_CoveredCertAndPositiveAudit4D.lean:214:0: 'Poincare4DModern.Core.caseASep_empty_stage2_punctures_of_empty_parTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B_CoveredCertAndPositiveAudit4D.lean:215:0: 'Poincare4DModern.Core.caseASep_positiveJoint_upstream_and_p_origin_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [4698/4698] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:378:0: 'Poincare4DModern.Core.caseASep_round1_of_inner_B_cores_and_caseA_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:379:0: 'Poincare4DModern.Core.caseASep_round1_of_clean_MB1_and_caseA_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:380:0: 'Poincare4DModern.Core.caseASep_widePlan_of_clean_MB1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:381:0: 'Poincare4DModern.Core.caseASep_round1_of_orig_M1_clean_and_caseA_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:382:0: 'Poincare4DModern.Core.caseASep_fixed_sep_obstructions_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:383:0: 'Poincare4DModern.Core.caseASep_sharp_pushoff_converse_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:384:0: 'Poincare4DModern.Core.caseASep_factory_and_v14_audit_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:385:0: 'Poincare4DModern.Core.caseASep_v15_and_GPT_collapse_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:386:0: 'Poincare4DModern.Core.caseASep_msg32_wallCert_separation_and_positive_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:387:0: 'Poincare4DModern.Core.caseASep_msg33_stage4_parity_and_prop162_V3_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4698 jobs).
```
