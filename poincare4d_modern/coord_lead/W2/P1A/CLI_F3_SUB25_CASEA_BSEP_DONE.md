# CLI_F3_SUB25_CASEA_BSEP_DONE — Slot #2 Attacker Audit (`Frontier_Swarm_V15` & GPT Single-Hypothesis Red-Alert, BKKPR Prop. 16.2 Classification, `Sub25Seal`/`V14`), B-Side Separation & Exact 4D Obstructions (`CaseASep_*`)

**Date:** 2026-12-08 (UTC+8) | **Toolchain:** Lean 4.35.0 | **Exclusive Lane:** `BKKPR15_16Stage4_SwarmP1AF3_CaseASep_*`

---

## RED-ALERT #1 (NEW — `CaseASep_07A` + `CaseASep_07`): `Frontier_Swarm_V15`, GPT Single-Hypothesis Target & BKKPR Ch. 16 Prop. 16.2 Classification

All new findings below are formally proved and compiled in **`CaseASep_07A_WidePlanCaseACollapse4D`** (300 lines, 4 declarations) and **`CaseASep_07_V15AndGPTJointAudit4D`** (353 lines, 8 declarations), exported via **`CaseASep_CloseBGeneric4D.caseASep_v15_and_GPT_collapse_summary`** (`[propext, Classical.choice, Quot.sound]`, zero warnings, zero banned tokens).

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

10. **`CaseASep_CloseBGeneric4D`** (304 lines):
    - End-to-end bridges (`caseASep_round1_of_inner_B_cores_and_caseA_build`, `caseASep_round1_of_clean_MB1_and_caseA_build`, `caseASep_widePlan_of_clean_MB1`, `caseASep_round1_of_orig_M1_clean_and_caseA_build`) and master obstruction/audit summaries (`caseASep_fixed_sep_obstructions_summary`, `caseASep_sharp_pushoff_converse_summary`, `caseASep_factory_and_v14_audit_summary`, `caseASep_v15_and_GPT_collapse_summary`).

---

## 2. Build Verification, Hashes & Frozen Integrity

Final single-target queued build command (executed via mandatory `../tmp/lean_slot_exec.sh`):
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D
```

- **Result:** `exit 0` (`Build completed successfully (4580 jobs).`)
- **Modules compiled:** **10 / 10** (all `< 600` lines; max 595 lines; 4,299 total lines)
- **Target warnings / errors:** **0**
- **Raw whole-word banned-token scan (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `native_decide`):** **0** across all 10 files
- **Verified `#print axioms` endpoints:** **82 / 82** strictly `[propext, Classical.choice, Quot.sound]`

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
| `CaseASep_CloseBGeneric4D` | 304 | `ae282cf4b240b443f3006be328fb9578196253d4660bfcc39998334899daea13` | `711d32f57e8cbb7d6873707a5721836fd8dbeb93a9e727debdbf4ec03a4f1606` |

### Frozen Interface Integrity
- `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D.lean`: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185` (unchanged)
- `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D.lean`: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136` (unchanged)
- `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D.lean`: `57f0bc3384ebd57ae9b2a5f461b523d0258ccece6f13296c5c7b06236cfdacf9` (unchanged)

---

## 3. Verbatim `#print axioms` Output (All 10 Modules, 82 Declarations)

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
ℹ [4580/4580] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:295:0: 'Poincare4DModern.Core.caseASep_round1_of_inner_B_cores_and_caseA_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:296:0: 'Poincare4DModern.Core.caseASep_round1_of_clean_MB1_and_caseA_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:297:0: 'Poincare4DModern.Core.caseASep_widePlan_of_clean_MB1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:298:0: 'Poincare4DModern.Core.caseASep_round1_of_orig_M1_clean_and_caseA_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:299:0: 'Poincare4DModern.Core.caseASep_fixed_sep_obstructions_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:300:0: 'Poincare4DModern.Core.caseASep_sharp_pushoff_converse_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:301:0: 'Poincare4DModern.Core.caseASep_factory_and_v14_audit_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_CloseBGeneric4D.lean:302:0: 'Poincare4DModern.Core.caseASep_v15_and_GPT_collapse_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (4580 jobs).
```
