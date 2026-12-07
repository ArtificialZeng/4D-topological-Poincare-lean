STATUS: ATTACK ROUND 2 DONE (5 defects)

# W2-A10 — Round 2 Independent Attack of Every Open Residual Statement

**Date (UTC):** 2026-12-05T14:24Z  
**Scope:** Independent adversarial audit (as typed, not docstrings) of all six prompt groups AND all moved live frontier replacements (tracked through LEAD Decisions 11–15 and `coord_lead/W2/*/REPORT.md` as of 14:21Z).  
**Compiled Refutation / Obstruction Artifacts:**
- `Poincare4DModern/Final/Attack_A10_Round2_P1A.lean` (SHA-256 `36c4e5f1cb0e068236347b1bc514811c341e69091239353ebed66de45d21f294`)
- `Poincare4DModern/Final/Attack_A10_Round2_Step1B.lean` (SHA-256 `bad6b59823d3b15dbbeb19c3c5aa3aea0ff168069312bbff80c0ac73b100fddc`)
- Zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `opaque` / `implemented_by`, zero `instance` declarations (Decision 11), no `Accept/A10.lean`, no edits to other lanes' or frozen files.

---

## Master Verdict Table (All 6 Groups — Prompt Targets & Live Moved Replacements)

| Grp | Statement (File:Line) | Frontier Status (14:24Z) | Verdict | Key Audit Findings / Compiled Evidence |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `P1BGeometricTowerAssemblyV3` (`Core/OAIGeometricTowerAssemblyV3_4D.lean:21`) | Retired 13:39Z → `P1BPreparedGeometricTowerAssemblyV3` | **SURVIVES** | Checked adversarial fills `H`, caps `CA`/`CB`, collar chart `W`/`inv`, handoff `Q`, quantifier order, `OAIWhitneyFixedCollar`, local finiteness. No defect; logically equivalent to the prepared version. |
| 1* | `P1BPreparedGeometricTowerAssemblyV3` (`Core/OAIPreparedGeometricTowerAssemblyV3_4D.lean:19`) | **ACTIVE** (`Accept/P1B.lean`) | **SURVIVES** | All 4 extra inputs (`H`, `CA`, `CB`, `Q`) are unconditionally produced by `P1BGeometricTowerAssemblyV3_of_prepared`; fixed common collar `b_W k` matches OAI attaching germ (consistent with FAB2 13:56Z / Decision 12). |
| 1* | `P1CSecondLayerSeparated` (`Core/OAI_P1C_SecondLayer4D.lean:25`) | **ACTIVE** sub-residual (`P1C/REPORT.md`) | **SURVIVES** | Checked adversarial `V ⊂ ℂ²` & crossing level-4 spanning discs `D₀, D₁`: tubing into the level-3 Clifford torus + pushing meridians down the 2 `.uncapped` body levels to `HasTrivialMeridian` separates them inside `V \ G.support` (BKKPR Prop. 17.8). Note: P1C's stronger intermediate `P1CSelectedDisjointRootMeridians` is FALSE (BKKPR Prop. 11.8 p.165; Decision 15). |
| 2 | `hP1A_v3` (`Core/TwoScaleProp16InterfaceV3_4D.lean:103`) | Adopted interface | **SURVIVES** | Scale quantifier `∀ η_fill, ∃ δ_in, ∀ P, ∃ OG, P1BGeometricHandoffV3` is in the correct order; `OG` and `H` are existentially co-chosen, so P1A controls clearance & scales. |
| 2 | `hP1B_v3` (`Core/TwoScaleProp16InterfaceV3_4D.lean:131`) | Adopted interface | **SURVIVES** | Consumes any `(OG, P1BGeometricHandoffV3)` with the exact V3 transverse/collar invariants; no adversarial counter-instantiation breaks controlled tower construction. |
| 2 | `P1BGeometricHandoffV3` (`Core/TwoScaleProp16InterfaceV3_4D.lean:21`) | Adopted handoff | **SURVIVES** | Producible by Pillar A (P1A compiled local normalized genus-1 V3 meridian/inward models 14:17Z); `collar_inward_match`, `transverse_full_collar_clear`, and `disjoint_collar_union` are mutually consistent. |
| 3 | `P1ACassonPreparedActualCancellationHyp` (`Core/BKKPR15_16Stage3ActualLocalCancellation4D.lean:17`) | Retired 14:09Z → `P1ACassonSequentialPendingHyp` | **SURVIVES** | Checked `actualInnerGenericity`, `SingleCancellationRule`, fixed envelopes `stage3WhitneyEnvelope`, 2nd-gen `W k₁ ∩ W k₂` hits, boundary twist `m`, transition-band perturbation inside open 4D thickening `compactCarrier`. Pushing `G`-sheets along 1D arcs avoiding 0D `W'-W'` hits and doing Whitney moves only on `F`-sheets preserves `E i` and clean pairs. |
| 3* | `P1ACassonSequentialPendingHyp` (`Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20`) | **ACTIVE** (`Accept/P1A.lean`) | **SURVIVES** | Strengthens hypotheses (`actualWholeGenericity`, finite interior hits, W-W transversality, no W-W-sheet or W-W-W triples, finite `foreignHitSet`); `PendingLabelCancellationRule` edits stay away from remaining original double points, preserving exact source parameters `D.pendingMixed L i j`. |
| 3 | `P1AWhitneyCompletionHyp_fineTorus` (`Core/BKKPR15_16Stage4V3FineInput4D.lean:103`) | Retired 13:35Z → `P1AWhitneyCompletionHyp_piece` | **FALSE (DEFECT 1)** | **Compiled refutation:** `p1aWhitneyCompletionHyp_fineTorus_false_A10` (+ `p1aWhitneyCompletionHyp_prepared_false_A10`) in `Attack_A10_Round2_P1A.lean`. Contradicts `preparedStage3Output_disjoint_distinct_disc_cores` on a concrete intersecting 2-disc `Stage3CassonGeometricData` witness on `Euc4`. |
| 3* | `P1AWhitneyCompletionHyp_piece` (`Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:126`) | **ACTIVE** (`Accept/P1A.lean`) | **SURVIVES** | Drops the contradictory `C.center`/`C.ray` fields in favor of `P1ARelativeCollarExcision`; A4 machine-verified the exact model retraction `a4ModelRetract` (`BKKPR15_16_A4_RelativeExcision4D.lean`, 14:20Z). |
| 3 | `P1AStage4TorusAttachments_v3` (`Core/BKKPR15_16Stage4V3TorusHandoff4D.lean:83`) | Retired 13:35Z → `P1AStage4TorusAttachments_piece` | **UNPROVABLE-AS-TYPED (DEFECT 2)** | **Compiled obstruction:** `p1aStage4TorusAttachments_v3_obstructions_A10` in `Attack_A10_Round2_P1A.lean`. Forces uncertified own/foreign collar clearance on every retained Whitney core (`stage4_v3_requires_collar_clearance_A3`) and fails the Stage 4 meridional-piping scale budget (`p1aFineStage3Radius_not_le_stage4PipingBudget_A3`). |
| 3* | `P1AStage4TorusAttachments_piece` (`Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:29`) | **ACTIVE** (`Accept/P1A.lean`) | **SURVIVES** | Fixes collar clearance via `transverse_full_collar_clear` and scale ladder via `stage4PieceRadius_A3 = target / 7680`; fresh dual can be formed near `(transverseSurface k).carrier` avoiding all `outerCollar l`. |
| 4 | `Step3PreparedSmoothProducerResidual5D` (`Outer/BKKPR20_Step3_PreparedSmoothGeometryResidual5D.lean:15`) | Retired 13:42Z → `FixedRaw` → `SelectedA7Raw` | **SURVIVES** | Checked quantifier order (`∃ A'`, then `∀ θ_S θ_T p`, then `∃ χ pairX pairY F`, then `∀ δ_det`), all-scale recontrol, orientation, local finiteness. |
| 4* | `Step3FixedRawProducerResidual5D` (`Outer/BKKPR20_Step3_FixedRawProducer5D.lean:13`) | Retired 13:48Z → `Step3SelectedA7RawNeckProducerResidual5D` | **SURVIVES** | Drops redundant inner `∀ δ_det` using compiled all-scale recontrol (`exists_step3_fixedSmoothWitness_allScales`). |
| 4* | `Step3SelectedA7RawNeckProducerResidual5D` (`Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14`) | **ACTIVE** (`Accept/S3.lean`) | **SURVIVES** | Co-selects `(A', G)` once; `BKKPR20Step2Data5D` binds `A'.R` to `Regular23HandleCobordism5D (CappedCylinder U)` (non-vacuous); `Col` from compiled `exists_step3_outerCollarAvoidingDuals_5d` avoids `G` cores and allows shrinking regular `G` framing (`exists_step3_alignedPartnerDuals`, 13:58Z). |
| 4 | `Step3FingerMoveProducer_A7` & `Step3GeometricDualPackage_A7` (`Outer/BKKPR20_Step3_A7_*.lean`) | Active A7 target | **SURVIVES** | Checked dual disjointness (`dual_belt ∩ att = ∅`, `dual_att ∩ belt = ∅`), local finiteness, Kronecker pairing preservation; note A7 should expose regular derivative certificates on `G` as requested by S3 (13:49Z) so S3 can shrink `G`'s framing off closed collars. |
| 5 | `Step2SingleAnnularHandleSlideUpperHalf5D_A5` (`Outer/BKKPR20_Step2_A5_SingleSlideBlockIter5D.lean:26`) | **CLOSED & GATED** (Decision 12) | **SURVIVES (PROVED)** | Independently proved and gated in BOTH `Accept/S2.lean : step2_closed` and `Accept/A5c.lean : a5c_closed` (0 hypotheses, standard axioms), with full Decision 8 non-vacuity (`bkkpr20_step2_data_nonvacuous`). |
| 6 | `W2ZeroFivePlanHyp5D` (`Outer/BKKPR20_Step1_W2Reduction5D.lean:172`) | **DISCHARGED & GATED** (13:45Z) | **SURVIVES (PROVED)** | Discharged unconditionally by S1B's extremal elimination (`exists_w2_no05_capFree_wallTrapped_topShellPaths_5d`, gated 13:45Z). |
| 6 | `W2OneFourPlanHyp5D` (`Outer/BKKPR20_Step1_W2Reduction5D.lean:184`) | Retired 14:16Z → `W2WallTrappedOneFourTrade5D` | **FALSE (DEFECT 3)** | **Compiled obstruction:** `w2OneFourPlanHyp5D_of_zigZag_false_A10` + `w2_zigZag_invariants_A10` in `Attack_A10_Round2_Step1B.lean`. Finite-layer pairwise-disjoint `FlowBoxBarrierData5D` traps an infinite index-1 zig-zag tail accumulating at height `1`. |
| 6 | `W2SameLevelPlanHyp5D` (`Outer/BKKPR20_Step1_W2Reduction5D.lean:196`) | Retired 14:16Z → `W2WallTrappedSameLevel5D_A1` | **FALSE (DEFECT 4)** | **Compiled obstruction:** `w2SameLevelPlanHyp5D_of_zigZag_false_A10` + `w2_zigZag_invariants_A10` in `Attack_A10_Round2_Step1B.lean`. Same `FlowBoxBarrierData5D` barrier traps an infinite index-2 zig-zag tail accumulating at height `2`. |
| 6* | `W2WallTrappedOneFourTrade5D` (`Outer/BKKPR20_Step1_W2TradeStatement5D.lean:41`) | **ACTIVE** (`Accept/S1B.lean`; **UNDER ATTACK**, Decision 14a) | **FALSE / OBSTRUCTED (DEFECT 5)** | **Compiled obstruction:** `w2WallTrappedOneFourTrade5D_of_mergingChamber_false_A10` in `Attack_A10_Round2_Step1B.lean`. Demands `T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut`, impossible whenever a backward-trapping chamber merges two distinct clopen bottom components (realized by S1B's 14:19Z smooth `t`-dependent radial bump model). |
| 6* | `W2WallTrappedSameLevel5D_A1` (`Outer/BKKPR20_Step1_A1_SameLevelStatement5D.lean:30`) | **ACTIVE** (`Accept/S1B.lean`) | **SURVIVES** | Works directly on `WallTrappedSelfIndexedStructure` without `W2SurgeryPlan5D`; preserves `Wctrl, r_sm, slabCut, δ_wall, critIdx` and critical set; A5's single-critical-point move `Accept/A5d.lean` is already gated (14:21Z). |

`*` denotes moved/replacement residuals introduced after the Round 2 prompt was issued.

---

## Detailed Defect Specifications & Proposed Repairs

### Defect 1 — `P1AWhitneyCompletionHyp_fineTorus` (`FALSE`, retired → `P1AWhitneyCompletionHyp_piece`)
- **Compiled refutation theorems (`Poincare4DModern/Final/Attack_A10_Round2_P1A.lean`):**
  ```lean
  theorem Poincare4DModern.Final.p1aWhitneyCompletionHyp_fineTorus_false_A10 :
      ¬ P1AWhitneyCompletionHyp_fineTorus

  theorem Poincare4DModern.Final.p1aWhitneyCompletionHyp_prepared_false_A10 :
      ¬ P1AWhitneyCompletionHyp_prepared
  ```
- **Mechanism:** Any `Q : P1APreparedStage3Output η_fill P` carries the old `C.center` / `C.ray` fields, which force `Disjoint (Set.range (Q.S.F' i₀).core) (Set.range (Q.S.F' i₁).core)` for `i₀ ≠ i₁` (`preparedStage3Output_disjoint_distinct_disc_cores`), while `P1AWhitneyCompletionHyp_fineTorus` preserves `(Q.S.F' i).core = (A.F i).core`. Our self-contained concrete witness on `Euc4` (`r = shellControlAt 20`, `ι = Fin 2`) supplies two intersecting framed discs `witnessDisc 0, witnessDisc 1` meeting transversely with balanced signs `+1` at `xPosEuc4` and `-1` at `xNegEuc4`, globally injective standard round dual 2-spheres `a10Dual`, and universal two-scale complement `1`-connectedness `a10_one_connected_compl_all` (via `Outer.exists_disc_avoid_codim3_circleTubes_4d`).
- **Repair:** Already adopted by P1A (`P1AWhitneyCompletionHyp_piece`, `Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:126`), which **SURVIVES**.

### Defect 2 — `P1AStage4TorusAttachments_v3` (`UNPROVABLE-AS-TYPED`, retired → `P1AStage4TorusAttachments_piece`)
- **Compiled obstruction theorem (`Poincare4DModern/Final/Attack_A10_Round2_P1A.lean`):**
  ```lean
  theorem Poincare4DModern.Final.p1aStage4TorusAttachments_v3_obstructions_A10 : ...
  ```
- **Mechanism:** Combines A3's compiled uncertified own/foreign collar-clearance obstruction (`stage4_v3_requires_collar_clearance_A3`) and Stage 4 meridional-piping scale-budget obstruction (`p1aFineStage3Radius_not_le_stage4PipingBudget_A3`).
- **Repair:** Already adopted by P1A (`P1AStage4TorusAttachments_piece`, `Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:29`, with `stage4PieceRadius_A3 = target / 7680` and `transverse_full_collar_clear`), which **SURVIVES**.

### Defects 3 & 4 — `W2OneFourPlanHyp5D` & `W2SameLevelPlanHyp5D` (`FALSE`, retired 14:16Z)
- **Compiled obstruction theorems (`Poincare4DModern/Final/Attack_A10_Round2_Step1B.lean`):**
  ```lean
  theorem Poincare4DModern.Final.w2OneFourPlanHyp5D_of_zigZag_false_A10 (...) : ¬ W2OneFourPlanHyp5D
  theorem Poincare4DModern.Final.w2SameLevelPlanHyp5D_of_zigZag_false_A10 (...) : ¬ W2SameLevelPlanHyp5D
  theorem Poincare4DModern.Final.w2_zigZag_invariants_A10 ...
  ```
- **Mechanism:** Both residuals demand a finite/well-founded `W2SurgeryPlan5D` whose every `edit`/`cancel` step is gated by a finite-layer pairwise-disjoint `FlowBoxBarrierData5D`. Because `B.χ i` is flow-invariant on `W i`, any compact edit hitting an infinite zig-zag tail accumulating at height `1` (`HasIndex1ZigZagTail5D_A2`) or at height `2` (`HasIndex2ZigZagTail5D`) traps the entire tail inside one open box `W i`, making the zig-zag tail a strict invariant of every step.
- **Repair:** Drop `W2SurgeryPlan5D` and work directly on S1B's prepared `WallTrappedSelfIndexedStructure` (same-level repair `W2WallTrappedSameLevel5D_A1` **SURVIVES**; for 1/4 trade see Defect 5).

### Defect 5 — `W2WallTrappedOneFourTrade5D` (`FALSE` / obstructed, **STILL ACTIVE on `Accept/S1B.lean`**)
- **Compiled obstruction theorem (`Poincare4DModern/Final/Attack_A10_Round2_Step1B.lean`):**
  ```lean
  theorem Poincare4DModern.Final.w2WallTrappedOneFourTrade5D_of_mergingChamber_false_A10 (...) :
      ¬ W2WallTrappedOneFourTrade5D
  ```
- **Mechanism:** `W2WallTrappedOneFourTrade5D` demands `T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut` while its hypotheses (`W2No05`, `W2CapFreeSlabs5D`, `W2LocalDistinctCriticalHeights5D`, `HasControlledEndPaths5D S.toBoundedSpread 1`, `δ ≤ 1/8`) permit a backward-trapping chamber `slabWindow S n R` (`Even (n+R)`) that connects two distinct clopen bottom components `Q` and `Qᶜ`. By S1B's compiled `w2_no_pure23_same_walls_of_merging_bottom_colors`, NO `W2Pure23` structure with the same `(r_sm, slabCut)` can exist, and S1B's explicit smooth `t`-dependent radial bump model `r = r₀ - A(t) b(u) ψ` (14:19Z) realizes every input clause with a merging chamber.
- **Proposed Repaired Statement (two options for S1B / A1 / A2):**
  1. **Option A (controlled wall motion):** replace `T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut` by controlled radial wall motion preserving `T.Wctrl = S.Wctrl` and bounded spread (sufficient for `bkkpr20Step1BObligation5D_v2_of_wallTrappedTradesAndLevels` once `W2WallTrappedSameLevel5D_A1` runs on `T` afterward); OR
  2. **Option B (chamber-color-preserving prepared source):** add to `W2WallTrappedOneFourTrade5D` the hypothesis that every clopen partition of the bottom (resp. top) of every backward- (resp. forward-) trapping chamber extends to the chamber — automatic whenever S1B's prepared source chooses a `t`-independent radial wall function `r_sm(x, t) = r₀(x)`.

---

## Build Commands, Results & `#print axioms` Output

### 1. `Poincare4DModern/Final/Attack_A10_Round2_P1A.lean`
- **Command:**
  ```sh
  PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Final.Attack_A10_Round2_P1A
  ```
- **Result:** Exit `0`, `Build completed successfully (3703 jobs)`, 0 errors, 0 warnings (`lean_count=2` before build).
- **`#print axioms` output:**
  ```text
  'Poincare4DModern.Final.p1aWhitneyCompletionHyp_fineTorus_false_A10' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Poincare4DModern.Final.p1aWhitneyCompletionHyp_prepared_false_A10' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Poincare4DModern.Final.p1aStage4TorusAttachments_v3_obstructions_A10' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

### 2. `Poincare4DModern/Final/Attack_A10_Round2_Step1B.lean`
- **Command:**
  ```sh
  PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Final.Attack_A10_Round2_Step1B
  ```
- **Result:** Exit `0`, `Build completed successfully (3782 jobs)`, 0 errors, 0 warnings (`lean_count=0` before build).
- **`#print axioms` output:**
  ```text
  'Poincare4DModern.Final.w2OneFourPlanHyp5D_of_zigZag_false_A10' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Poincare4DModern.Final.w2SameLevelPlanHyp5D_of_zigZag_false_A10' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Poincare4DModern.Final.w2WallTrappedOneFourTrade5D_of_mergingChamber_false_A10' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Poincare4DModern.Final.w2_zigZag_invariants_A10' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
