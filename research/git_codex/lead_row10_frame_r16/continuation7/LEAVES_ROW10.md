# Row 10 obligations after continuation 7

Terminal theorem on the protected-engulfing route:
`Poincare4D.R10F.R44.row10Target_of_protected_engulfing_leaves_R44`
in [R10FFrameR44.lean](source/R10FFrameR44.lean) ([receipt 002](build/R10FFrameR44-002.json); audit [R10FAudit7-001.json](build/R10FAudit7-001.json) PASS).
`BareGapCompactLeaf M.meeting` (Leaf #12) is **CLOSED OUTRIGHT** for every `MeetingR4 O D Y`
on actual defining data (`DefinesActual D`) via `R10FProperProofR44.bareGapCompact_of_meeting`
([receipt 002](build/R10FProperProofR44-002.json)).

| Terminal route | Open own before | Open own after | Waits for Row 8 |
|---|---:|---:|---:|
| Protected engulfing construction (`R10FFrameR43` → `R10FFrameR44`) | 14 | 13 | 1 (`P`) |

Note on T1 counter-instances: Two of the 13 remaining open leaves (`J` and `L`) have
**compiled refutations** as currently stated in R4.3/R4.4 (`R10FAttackR44.lean`) together
with **compiled minimal repairs** (`R10FRepairsR44.lean`), awaiting lead approval to replace
those two frozen statements.

## Ledger of All 14 Prior Own Leaves + Row 8 Leaf (`P`)

| # | R4.3 / R4.4 binder | Owner | Before | After | Status & Inhabitance |
|---:|---|---|---|---|---|
| 0 | `P : PlacementFamilyLeaf` | Row 8 | WAITS | WAITS | Waits for Row 8. Actual unary pinned host inhabited; selected 13-layer family UNKNOWN. |
| 1 | `U : ProtectedUpperChartLeaf P` | Row 10 | OPEN | OPEN (REDUCED) | T3 sharpened: `finite_protected_nullity_smooth_cover` supplies simultaneous finite smooth covers inside the pairwise disjoint protected `π₁`-nullity neighborhoods `U v`; `protectedUpperCharts_of_component_engulfing` & `protectedUpperCharts_of_spine_engulfing` reduce `U` to per-component smooth engulfing of a Freedman §5 1-complex spine inside `U v`. |
| 2 | `J : FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ` | Row 10 | OPEN | OPEN (REFUTED AS STATED) | **T1 Rank 1**: `finiteBallIteration_empty_of_strictUpperInterior` + `protected_strictEngulfing_empty_iteration` prove `IsEmpty (FiniteBallIterationLeaf P E Q hQ)` for any `StrictUpperInterior E` (constructible from any `U`). Minimal repair compiled in `R10FRepairsR44.RepairedBallControl` (still yields `IterationControl I`). |
| 3 | `Charts : RegularReadLeaf J.selected` | Row 10 | OPEN | OPEN | Smoothness + full rank into host; requires smooth `J.selected.finite n` (not forced by `IterationData`). |
| 4 | `L : MarkedLiftLeaf F S₅₁` | Row 10 | OPEN | OPEN (REFUTED AS STATED) | **T1 Rank 2**: `offTower_framedTower_no_markedLift` proves `IsEmpty (ClosedFrame F)` and `IsEmpty (MarkedLiftLeaf F S)` for explicit off-tower `F : FramedTower (Stage Q 5 × ℝ) Q` and every `S`. Minimal repair compiled in `R10FRepairsR44.RepairedFramedTower` (`range F.frame ⊆ range F.intoLevel`, proved necessary by `frame_in_tower_of_closedFrame`). |
| 5 | `O : OrderedAssociation S₅₁.source.tree` | Row 10 | OPEN | OPEN | Choice of Cantor branching trees; must be chosen jointly with `S` / `M`. |
| 6 | `S : MarkedSiblingFamily O` | Row 10 | OPEN | OPEN | Dead binder in `R10FFrameR43`/`R10FFrameR44` (retained for honest ledger accounting); over-constrained if `O` fixed before `S`. |
| 7 | `B : BranchChartFamily O D` | Row 10 | OPEN | OPEN | Dead binder in terminal theorem; mathematically feeds `M`. |
| 8 | `Fork : ForkExtensionFamily S B` | Row 10 | OPEN | OPEN | Dead binder in terminal theorem; empty on repeated unary (`repeated_unary_first_fork_empty`). |
| 9 | `M : MeetingChoice O D` | Row 10 | OPEN | OPEN | Equivalent to `Nonempty (MeetingCore O D)`; standalone explicit β witness cannot inhabit it (`no_meeting_with_explicit_beta`). |
| 10 | `_Frontier : BranchBinding ... M.meeting` | Row 10 | OPEN | OPEN | Dead binder in terminal theorem; mathematically part of `M` construction. |
| 11 | `Bind : FullCollarBinding M.meeting p` | Row 10 | OPEN | OPEN | Full pointwise collar matching at original cut on `M` and `p`. |
| 12 | `Gaps : BareGapCompactLeaf M.meeting` | Row 10 | OPEN | **CLOSED** | **T2 DONE**: `bareGapCompact_of_meeting` proves `BareGapCompactLeaf M` unconditionally for every `MeetingR4 O D Y` with `DefinesActual D`, via one-endedness of `D.Retained` (`exists_connected_end_retained`) + noncompactness of `M.B.openDesign` (`not_compact_openDesign`) + compact frontier (`designFiber_compact`). Eliminated from `R10FFrameR44`. |
| 13 | `SphereSource : SphereSourceLeaf M.meeting.B S₅₁.defining_actual` | Row 10 | OPEN | OPEN | Freedman Theorem 2.1 (`OnePoint B.Interior ≃ₜ S⁴`). |
| 14 | `B8 : SphereResidualOn M.meeting.B SphereSource.chart ...` | Row 10 | OPEN | OPEN | Countable-null large fibers + nowhere-dense singular values (Bing shrinking). |

## New Separate Certificate (T4: Whitney Framing Preservation)

Indexed by existing `Ho : R10F.H4R4.H4Output Pk.toR3` and fixed boundary reads
`M : H4BoundaryPhaseReads Pk Ho gB gX` (no import cycle with Row 11):
- `H4WhitneyFramingCert Pk Ho M` carries `whitneyFraming : H4WhitneyFramingLeaf Pk Ho M`, whose body is
  `(∀ i j, (M.b i j).defect (FiniteKinkPorts.outerRadius_pos _) = 0) ∧ (∀ i j, (M.x i j).defect (FiniteKinkPorts.outerRadius_pos _) = 0)`,
  matching `FOR_ROW10.md` verbatim.
- `same_track_preserves_defect` & `h4WhitneyFramingCert_of_source_towers` prove that the literal same-track H4 return
  (`ReturnedHandle.transport_eq`, `ReturnedHandle.exact_return_frame`, `TowerTube.frame_eq`, `ChosenHandle.exact_frame`)
  preserves `seamGauge`, `outerGauge`, and `defect` identically from upstream H3d source-tower attaching-framing reads to `M`.

## VACUOUS / NON-VACUOUS Classification of Every Proved Statement in `continuation7`

| Module & Proved Statements | Classification & Producer / Inhabitant Witness |
|---|---|
| `R10FStrictEngulfingR44`: `shrink_chart_compact_strict`, `open_ball_image_in_interior` | **NON-VACUOUS**. Euclidean `E₄` charts and `smoothUnitBall` are inhabited (`unary_interior_euclidean_chart_nonvacuous`); invariance of domain applies to any `ClosedFourBall` in `Stage Q 5`. |
| `R10FStrictEngulfingR44`: `strictEngulfing_of_protected_charts` | **CONDITIONAL** on `U : ProtectedUpperChartLeaf P` (inhabitance of `P` waits for Row 8, `U` open). |
| `R10FAttackR44`: `stage5_cell_frontier_escapes`, `unary_stage5_cell_frontier_escapes`, `offTower_framedTower_no_markedLift`, `unary_offTower_no_markedLift` | **NON-VACUOUS**. Explicitly instantiated on `JointAssociation.unary` (`R4NonVacuity.unary_nonterminal`). |
| `R10FAttackR44`: `finiteBallIteration_empty_of_strictUpperInterior`, `protected_strictEngulfing_empty_iteration` | **VACUITY REFUTATION (EMPTY HYPOTHESIS)** for `FiniteBallIterationLeaf P E Q hQ`: proves `IsEmpty (FiniteBallIterationLeaf P E Q hQ)` universally in `Q, hQ` whenever `StrictUpperInterior E` (in particular for `E` built from any `U : ProtectedUpperChartLeaf P`). |
| `R10FRepairsR44`: `RepairedBallControl.toIterationControl`, `RepairedBallControl.ofFiniteBallControl` | **CONDITIONAL** reduction on `RepairedBallControl I` (strictly weaker than `FiniteBallControl I` and consistent with `StrictUpperInterior E`). |
| `R10FRepairsR44`: `frame_in_tower_of_closedFrame`, `canonicalRepairedFramedTower`, `unary_repairedFramedTower_nonvacuous` | **NON-VACUOUS**. Explicitly inhabited on `Stage JointAssociation.unary 5`. |
| `R10FSubStageConnR44`, `R10FLocalBoxesR44`, `R10FOneEndedR44`, `R10FEndConnR44`, `R10FRetainedEndR44`: `isPreconnected_sdiff_of_local`, `isPreconnected_open_annulus`, `isPathConnected_subStage`, `region_child_base_bound`, `half3_box_pos_preconnected_dense`, `outer_collar_preconnected_dense`, `isPreconnected_subStage_sdiff_rim`, `isPreconnected_regionRetained`, `open_region_image_and_dense`, `isPreconnected_retained_end_in_K`, `exists_connected_end_retained` | **NON-VACUOUS**. Every theorem holds universally for every nonterminal `T : LevelTree`, inhabited by `JointAssociation.unary` (`unary_retained_one_ended_nonvacuous`). |
| `R10FProperProofR44`: `not_compact_handle`, `unary_retained_one_ended_nonvacuous` | **NON-VACUOUS**. Concrete proof on `IdealHandleModel.Handle` and `JointAssociation.unary`. |
| `R10FProperProofR44`: `not_compact_openDesign`, `bareGapCompact_of_meeting`, `proper_of_meeting`, `gapAvoidsPositive_of_meeting` | **CONDITIONAL** on `M : MeetingR4 O D Y` (whose inhabitance is open leaf #9; `DefinesActual D` is NON-VACUOUS via `unary`, and `actualBetaPresentationR4` cannot witness `M` by `no_meeting_with_explicit_beta`). |
| `R10FFrameR44`: `row10Target_of_protected_engulfing_leaves_R44` | **CONDITIONAL** terminal assembly on 13 own leaves + Row 8 leaf `P` (note T1 refutation of `J` and `L` as stated). |
| `R10FFramingGaugeR44`: `relativeGaugeExtension_iff_homotopic`, `relativeGaugeExtension_iff_winding`, `RelativePhaseRead.defect_zero_iff_extensions` | **NON-VACUOUS**. Explicitly witnessed by `relativePhaseRead_nonvacuous_defect_zero` on `ℂ × ℂ`. |
| `R10FFramingReturnR44`, `R10FFramingCertR44`: `sourceFrameProbe_eq_native`, `returned_seam_probe_native`, `chosen_seam_probe_eq_source`, `returned_seam_probe_same_track`, `returned_seam_on_same_track`, `towerTube_frame_probe_same_track`, `same_track_preserves_gauges`, `same_track_preserves_defect`, `same_track_preserves_defect_zero`, `h4WhitneyFramingCert_of_source_towers` | **CONDITIONAL** on `ReturnedChartR3 ρ` / `TowerTube ρ` / `H4Output Pk.toR3` (whose inhabitance is upstream H1–H4); gauge and `RelativePhaseRead` machinery is **NON-VACUOUS** via `relativePhaseRead_nonvacuous_defect_zero`. |
| `R10FEngulfingR44`: `euclidean_chart_of_diffeo_into_ball_abstract`, `euclidean_chart_of_diffeo_into_ball`, `euclidean_chart_transport_nonvacuous` | **NON-VACUOUS**. Explicitly inhabited on `E₄` with `smoothUnitBall` and `Diffeomorph.refl`. |
| `R10FEngulfingR44`: `finite_protected_nullity_smooth_cover`, `componentSmoothEngulfing_of_spine`, `protectedUpperCharts_of_component_engulfing`, `protectedUpperCharts_of_spine_engulfing` | **CONDITIONAL** on `P : PlacementThirteen G` (Row 8) and per-component smooth spine engulfing. |
