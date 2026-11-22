# Row 10 Continuation 8 — Handoff (`HANDOFF.md`)

- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation8`
- **Namespace / naming**: `Poincare4D.R10F.R45`; all 13 modules in `source/` have prefix `R10F`, suffix `R45`, length ≤ 296 lines, built strictly under `continuation8/environment/environment.json` (zero upstream edits; `STATEMENT_FREEZE.sha256` verified).
- **Headline**: `REDUCED` — frame R4.5 built officially; own open leaves **13 → 8** (`4` dead binders removed, `2` statements repaired, `1` smoothness leaf relocated into `J`, `0` leaves closed) + `1` external Row 8 leaf (`P`).
- **Companion documents in scope**:
  - Leaf ledger, exact types, non-vacuity, verdicts & honest counts: `LEAVES_ROW10_R45.md`
  - Attack log & soundness verdicts: `TRUTH.md`
  - Cross-frame & H3/H4/master-frame analysis (`H4WhitneyFramingCert` unchanged): `FOR_MASTER.md`
  - Timestamped progress log: `PROGRESS.md`

---

## 1. GATE ROOTS (Officially Built, Exit 0)

All 13 modules in `source/` have passing latest receipts (`exit_code = 0`, matching `source_sha256`), zero `sorry`/`admit`/`unsafe`/`partial`/`_unsafe_rec`/`implemented_by`/`native_decide`/`termination_by`, and axioms ⊆ `{propext, Classical.choice, Quot.sound}` verified across all 347 owned declarations and 100,020 transitive constants by `R10FAudit8R45` (`build/R10FAudit8R45-002.json`).

| Target | Fully Qualified Theorem | Module | Receipt | Class |
|---|---|---|---|---|
| **T1** | `Poincare4D.R10F.R45.unary_r45_inputs_nonvacuous` | `R10FNonVacuityR45` | `build/R10FNonVacuityR45-001.json` | PROVED |
| **T1** | `Poincare4D.R10F.R45.unaryPos_r45_inputs_nonvacuous` | `R10FNonVacuityR45` | `build/R10FNonVacuityR45-001.json` | PROVED |
| **T1** | `Poincare4D.R10F.R45.binaryMixed_r45_inputs_nonvacuous` | `R10FNonVacuityR45` | `build/R10FNonVacuityR45-001.json` | PROVED |
| **T1/T2** | `Poincare4D.R10F.R45.engulfed_protected_strict_R45` | `R10FStatementsR45` | `build/R10FStatementsR45-001.json` | PROVED |
| **T1/T2** | `Poincare4D.R10F.R45.protectedEngulfingR45_interior` / `_protected` / `_strict` | `R10FStatementsR45` | `build/R10FStatementsR45-001.json` | PROVED |
| **T1/T2** | `Poincare4D.R10F.R45.frontierControl_of_repaired_iteration_R45` | `R10FSmoothSourceR45` | `build/R10FSmoothSourceR45-001.json` | PROVED |
| **T1/T2** | `Poincare4D.R10F.R45.smooth_regular_of_smooth_iteration` / `smooth_retained_of_smooth_iteration` | `R10FSmoothSourceR45` | `build/R10FSmoothSourceR45-001.json` | PROVED |
| **T1/T2** | `Poincare4D.R10F.R45.liftConditions_of_closed_range_R45` | `R10FCollarLiftR45` | `build/R10FCollarLiftR45-001.json` | PROVED |
| **T2** | `Poincare4D.R10F.R45.row10Target_of_named_leaves_R45` | `R10FFrameR45` | `build/R10FFrameR45-001.json` | REDUCED (frame gate root) |
| **T3** | `Poincare4D.R10F.R45.canonical_joint_chain_R45` | `R10FJointR45` | `build/R10FJointR45-001.json` | PROVED |
| **T3** | `Poincare4D.R10F.R45.unaryPos_joint_chain_R45` / `binaryMixed_joint_chain_R45` | `R10FJointR45` | `build/R10FJointR45-001.json` | PROVED |
| **T4** | `Poincare4D.R10F.R45.exists_supported_stretch_E4` / `smooth_ball_engulf_tube_step` / `tube_engulfing_E4_nonvacuous` | `R10FSmoothPushR45` | `build/R10FSmoothPushR45-001.json` | PROVED |
| **T4** | `Poincare4D.R10F.R45.smooth_engulf_finite_steps_R45` / `protectedUpperCharts_of_spine_and_slit_disks_R45` / `multi_step_tube_engulfing_E4_nonvacuous` | `R10FSpineEngulfingR45` | `build/R10FSpineEngulfingR45-001.json` | PROVED / REDUCED (see §3) |
| **T4** | `Poincare4D.R10F.R45.exists_supported_arc_push_prod` / `exists_supported_arc_push_prod_rev` / `extendPartialChartProd` | `R10FArcPushR45` | `build/R10FArcPushR45-001.json` | PROVED |
| **T4** | `Poincare4D.R10F.R45.smooth_engulf_embedded_arc_R45` | `R10FArcEngulfingR45` | `build/R10FArcEngulfingR45-002.json` | PROVED |
| **T4** | `Poincare4D.R10F.R45.smooth_engulf_finite_tree_R45` / `boundaryless_protected_open_stage_R45` / `smooth_engulf_arc_in_protected_stage_R45` / `curved_arc_engulfing_E4_nonvacuous` | `R10FArcStageR45` | `build/R10FArcStageR45-001.json` | PROVED |
| **T4** | `Poincare4D.R10F.R45.smooth_engulf_finite_tree_in_protected_stage_R45` / `exists_supported_rect_push_prod` / `smooth_engulf_chart_disk_R45` / `smooth_disk_push_E4_nonvacuous` | `R10FTreeStageR45` | `build/R10FTreeStageR45-001.json` | PROVED |
| **Audit** | `Poincare4D.R10F.Audit8R45` (`R10F_AUDIT8_R45_PASS`) | `R10FAudit8R45` | `build/R10FAudit8R45-002.json` | PROVED (gate check) |

---

## 2. Non-Vacuity Labels & Producers

- **`unary_r45_inputs_nonvacuous`, `unaryPos_r45_inputs_nonvacuous`, `binaryMixed_r45_inputs_nonvacuous`** (`R10FNonVacuityR45`): **NON-VACUOUS** (unconditional; explicit witnesses `canonicalRepairedFramedTower`, `closedFrameOnCorrectedStage`, `sourceHost`, `sourceHostPin`, `CollarAlignmentR45.id`, `unaryOrdered` / `unaryPosOrdered` / `binaryMixedOrdered`, `actualRetainedSeed`, `explicitRetainedGeometryR4`, all carrying `DefinesActual`).
- **`canonical_joint_chain_R45`, `unaryPos_joint_chain_R45`, `binaryMixed_joint_chain_R45`** (`R10FJointR45`): **NON-VACUOUS** up to the exact stopping point `P : R41.PlacementFamilyLeaf` (Row 8 has no producer yet); **CONDITIONAL** below `P` on the remaining open leaves (`U, J, O, M, Bind, SphereSource, B8`), threaded in exact frame binder order.
- **`row10Target_of_named_leaves_R45`** (`R10FFrameR45`): **CONDITIONAL** on the 8 R4.5 own open leaves (`CF, U, J, O, M, Bind, SphereSource, B8`) + external Row 8 leaf `P`; input types jointly verified non-vacuous up to `P` by `canonical_joint_chain_R45`.
- **`smooth_regular_of_smooth_iteration`, `smooth_retained_of_smooth_iteration`, `frontierControl_of_repaired_iteration_R45`** (`R10FSmoothSourceR45`): **CONDITIONAL** on `SmoothIterationDataR45` + `RepairedBallControl` (waiting on `P, U, J`).
- **`liftConditions_of_closed_range_R45`** (`R10FCollarLiftR45`): **CONDITIONAL** on `CF`, `S : R41.SourceChoice Q hQ`, and `range CF.map ⊆ range S.source.intoTower` (`CF` inhabited unconditionally on canonical/opposite-sign/branching trees; `S` waits on `P, U, J`).
- **`exists_supported_stretch_E4`, `smooth_ball_engulf_tube_step`, `smooth_engulf_finite_steps_R45`**: **NON-VACUOUS** via `tube_engulfing_E4_nonvacuous` and `multi_step_tube_engulfing_E4_nonvacuous`.
- **`protectedUpperCharts_of_spine_and_slit_disks_R45`** (`R10FSpineEngulfingR45`): **CONDITIONAL** on `P : PlacementThirteen G`, protected disjoint open cover `U`, per-component smooth spine contraction onto `S v ⊆ U v`, and `SlitDiskEngulfingDataR45`.
- **`exists_supported_arc_push_prod`, `exists_supported_arc_push_prod_rev`, `extendPartialChartProd`, `smooth_engulf_embedded_arc_R45`, `smooth_engulf_finite_tree_R45`**: **NON-VACUOUS** via `curved_arc_engulfing_E4_nonvacuous` (curved parabolic arc `t ↦ (3*t, t^2, 0, 0)` in `E₄` engulfed into `unitOpen E₄` fixing `{x | x 0 ≤ -1}`).
- **`boundaryless_protected_open_stage_R45`, `smooth_engulf_arc_in_protected_stage_R45`, `smooth_engulf_finite_tree_in_protected_stage_R45`**: **NON-VACUOUS** on every protected open set `U : Opens (Stage Q 5)` avoiding `physicalBoundary Q 5` (e.g. `U v` from `R44.finite_protected_nullity_smooth_cover`, or any interior ball of `sourceHost Q hQ`).
- **`exists_supported_rect_push_prod`, `smooth_engulf_chart_disk_R45`**: **NON-VACUOUS** via `smooth_disk_push_E4_nonvacuous` (2-disk `[0, 3] × [-1/4, 1/4] × {0}` in `E₄` engulfed into `unitOpen E₄` fixing `{x | x 0 ≤ 0}`).

---

## 3. REDUCED Results & Exact Remaining Hypotheses

1. **Row 10 Main Target (`Poincare4D.R10F.R45.row10Target_of_named_leaves_R45`)**:
   - Frozen conclusion: `R41.row10Target F.base hQ` (for `F : R44.RepairedFramedTower N Q`).
   - Exact remaining hypotheses (`telescope=[F, CF, P, U, J, O, M, Bind, SphereSource, B8]`):
     - **8 own open Row 10 leaves**:
       1. `CF : ClosedFrameLeafR45 F`
       2. `U : R43.ProtectedUpperChartLeaf P`
       3. `J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF`
       4. `O : OrderedAssociation S₅₁.source.tree`
       5. `M : MeetingChoice O S₅₁.source.defining`
       6. `Bind : FullCollarBinding M.meeting (placementOfRepairedIterationR45 U CF J)`
       7. `SphereSource : SphereSourceLeaf M.meeting.B S₅₁.defining_actual`
       8. `B8 : SphereResidualOn M.meeting.B SphereSource.chart (targetOnRepairedPlacementR45 U CF J M Bind)`
     - **1 external Row 8 leaf**: `P : R41.PlacementFamilyLeaf`.
   - Honest count vs R4.4: own open leaves **13 → 8** (`k = 4` dead binders removed [`S, B, Fork, _Frontier`], `2` statements repaired [`J`, `L`/`F`], `1` smoothness leaf relocated into `J` [`Charts`], `m = 0` leaves newly closed).

2. **T4 Engulfing Leaf `U : ProtectedUpperChartLeaf P`**:
   - Still **OPEN** (`m = 0` leaves closed).
   - Reduced via `R10FSpineEngulfingR45.protectedUpperCharts_of_spine_and_slit_disks_R45` (and supported unconditionally for smooth embedded arcs, finite embedded trees, and chart-straightened 2-disks on protected open sets `U v ⊆ (physicalBoundary Q 5)ᶜ` by `R10FArcEngulfingR45`, `R10FArcStageR45`, `R10FTreeStageR45`) to:
     1. Smooth deformation retraction / ambient contraction of the 6-layer plumbing `placedUpperSix P.into v` into any open neighborhood of its finite smooth 1-complex spine `S v ⊆ U v` (combinatorics + smooth collar/plumbing radial contraction on `upperSix`).
     2. Smooth 4D general-position immersion/piping of the `KillsPi1` null-homotopy disks for the non-tree loops of `S v` inside `U v` (yielding disjoint slit arcs engulfed by `smooth_engulf_arc_in_protected_stage_R45` and embedded slit-complement 2-disks engulfed by `smooth_engulf_chart_disk_R45`).

---

## 4. REFUTED Statements

No statement of R4.5 is refuted or known empty. The upstream R4.4 refutations (compiled in `continuation7/source/R10FAttackR44.lean` and `R10FNonVacuity4.lean`) that motivated R4.5 remain intact:
- `R44.finiteBallIteration_empty_of_strictUpperInterior`, `R44.protected_strictEngulfing_empty_iteration`, `R44.stage5_cell_frontier_escapes` (repaired in R4.5 by `RepairedBallIterationLeafR45`).
- `R44.offTower_framedTower_no_markedLift` (repaired in R4.5 by `RepairedFramedTower` + `CF` before `J`).
- `R10FNonVacuity4.repeated_unary_first_fork_empty` (dead binder `Fork` removed with `S, B, _Frontier`).
- Wild-input / opaque-choice failure of `RegularReadLeaf J.selected` (repaired in R4.5 by `SmoothIterationDataR45` + `explicitRetainedGeometryR4` + `smooth_regular_of_smooth_iteration`).

---

## 5. NOT BUILT Material

- None in `source/` (every single file in `source/` is officially built and audited).
- Scratch probes used during exploration live strictly in `dev/probe/` (zero claims attached).

---

## 6. Next Steps & Lead Decisions

### Next technical steps (to close `U : ProtectedUpperChartLeaf P` first)
1. **Smooth 1-complex spine contraction of `upperSix`**: formalize the explicit finite smooth 1-complex spine `S v` of a 6-layer `Stage T 6` plumbing (`kinkHandle` radial retraction onto its core `S¹`-bouquet + attaching arcs) and prove the smooth ambient contraction of `placedUpperSix P.into v` into any open neighborhood `N ⊇ S v` inside `U v`.
2. **4D general-position null-homotopy piping**: from `KillsPi1` on each loop of `S v` inside the 4-manifold `U v`, smooth-approximate the null-homotopy disk into general position (finite transverse self-intersections in dimension 4, avoiding the 1-complex `S v` on its interior), run slit arcs from the double points to the boundary via `smooth_engulf_arc_in_protected_stage_R45`, and push across the resulting embedded slit-complement 2-disk via `smooth_engulf_chart_disk_R45` to close `U`.
3. **Once Row 8 delivers `P`**: instantiate `J : RepairedBallIterationLeafR45` using `P.smooth`, `protectedEngulfingR45 U`, and `CollarAlignmentR45`.

### Lead decisions needed
1. **Accept R4.5 (`continuation8`) as the new Row 10 frame**: adopts `RepairedBallControl`, `RepairedFramedTower`, dead-binder removal (`S, B, Fork, _Frontier`), smoothness relocation (`SmoothIterationDataR45` + `explicitRetainedGeometryR4`), and `CF`-before-`J` ordering (`8` own open leaves + external Row 8 `P`).
2. **Master-frame H3 adapter (`FOR_MASTER.md`)**: confirm that the H3 → Row 10 bridge supplies `frame_in_tower` (from `ActualFramedTower` / `ChosenHandle`) and `CF : ClosedFrameLeafR45 F` (from `ActualFrame.frameExtension`), while leaving `H4WhitneyFramingCert` and all Row 11 belts untouched.
3. **Priority for next Row 10 round**: proceed with closing `U : ProtectedUpperChartLeaf P` (spine contraction + 4D piping on top of `R10FTreeStageR45`) while Row 8 produces `P`.
