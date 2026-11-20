# Wave 2 Dispatch Queue (10 × 90-Minute Worker Tasks, Priority Order)

1. **W2-01 — Repair `RetainedGeometry.regular_eq`, close `RetainedGeometry`, & bridge R3→R2/R1**
   - Target: Replace `regular_eq` with `offLimit` (DEFECT #7), prove `Nonempty (RetainedGeometry (actualSBDefiningData T hT))`, and add R3→R2/R1 adapters (DEFECT #9).
   - Read: `lead_placement_contract_r3/source/PlacementGeometryR3.lean`, `lead_casson_actual_off_limit_smooth_atlas/REPORT-20261119.md`, `lead_joint_association/source/JointAssociationTarget.lean`.
   - Done: Official exit 0 + std-3 audit closing `RetainedGeometry` and formally retiring the 36k-line Whitehead/Loop/Moise detour.
2. **W2-02 — Refreeze `SubTower`/`Graft` (DEFECTS #1–#2) & re-verify `R4DAssembly`**
   - Target: Replace `SubTower` by `TopologicalSubTower` and `Graft.upper_eq` by compressed-collar placement in `R4DStatements.lean`; re-prove `theorem42Strong_of` & `theorem44Strong_of`.
   - Read: `lead_row4_design/source/R4DStatements.lean:196-250`, `R4DAssembly.lean:275-395`, `lead_b7_topological_subtower/REPORT-20261118.md`, `lead_b7_theorem42_actual_topological_placement/REPORT-20261118.md`.
   - Done: Official exit 0 on updated `R4DAssembly` + `B7Theorem42Actual` instantiating repaired `Graft` with std-3 axioms.
3. **W2-03 — Repair `B2S7` collar clearance (DEFECT #5) & close `B2S7`**
   - Target: Add `Disjoint (Crit S) (closure D.N)` to `MorseState`/`B2S7` in `B2SStatements.lean` and discharge the 3 clearance premises of `original_pairRemoval_of_cleared_defect_and_survivor_centers`.
   - Read: `lead_h2_b2_spike/source/B2SStatements.lean`, `lead_h2_b2s7_protected_collar_obstruction/source/B2SFixedCollar.lean`, `lead_h2_b2s7_original_survivor_chart_localization/REPORT.md`.
   - Done: Official exit 0 + std-3 audit proving repaired `Poincare4D.B2S.B2S7` (harvests 26.9k L of B2S7 work).
4. **W2-04 — Finish H1-I3 ambient normal-field extension → embedded attaching annulus**
   - Target: Resume paused `20261118T202011Z/H1-I3-original-marked-ambient-extension`: extend `original_marked_normal_field` to an ambient flow inhabiting `MarkedStripGerm E K` and apply `original_annulus_of_matched_local_strip`.
   - Read: `lead_h1_i3_original_relative_annular_normal_field/HANDOFF.md`, `lead_h1_i3_original_marked_attaching_annulus/HANDOFF.md`, paused WIP in `codex`.
   - Done: Official exit 0 + std-3 audit delivering unconditional embedded smooth attaching annulus for `i3GeometryW`.
5. **W2-05 — Close `H2 B2S8` (`B2S8Eliminate`) via dual transport**
   - Target: Prove `Poincare4D.B2S.B2S8` (`B2SStatements.lean:88`) by transporting `B2S2/S3/S6/S7/Pi1Data` onto `reversedBoundaryData D` and applying `unreversedMorseState`.
   - Read: `lead_h2_b2_spike/source/B2SStatements.lean:77-89`, `lead_h2_b2s8_original_return_state/REPORT-20261118.md`, `lead_h2_b2s8_original_morse_reversal/REPORT-20261118.md`.
   - Done: Official exit 0 + std-3 audit proving `B2S8` unconditionally (3rd closed B2 leaf alongside B2S4/B2S5).
6. **W2-06 — Wire `exists_anchoredOriginalRealization` (DEFECT #3) & launch `H1 I4` first leaf**
   - Target: Wire `anchoredOriginalRealization` into `H1Assembly` / `OwnRealizationBlockCharts` (closing `stagesMeetFrontier`) and prove the minus-side collar-excision + 2-handle subtraction reduction for `i4GeometryWR21`.
   - Read: `lead_h1_frontier_anchored_realization/REPORT-20261118.md`, `lead_h1_handle_leaf/source/H1HandleReduceR21.lean`, `H1HandleTargetR2.lean:214-228`.
   - Done: Official exit 0 on anchored-frontier wiring + frozen sub-leaf decomposition and first leaf of `i4GeometryWR21`.
7. **W2-07 — Close Row 4 `A9` (`a9Target`) via one-sided Row3 rounding + GPL**
   - Target: Integrate `20261118T200716Z/GPL-native-original-one-sided-row3-rounding`, remove the radius-`7/8` cap fold, transfer to `Complement Q` native atlas, and feed `timeOneCompressionWindow_holds` to close `a9Target`.
   - Read: `lead_gpl_native_original_compact_window_supply/HANDOFF.md`, `codex-gpl-global/.../lead_gpl_native_original_one_sided_row3_rounding/HANDOFF.md`, `R4DStatements.lean:75-95`.
   - Done: Official exit 0 + std-3 audit closing `Poincare4D.Row4Design.a9Target` (1st closed leaf of `theorem41Strong`).
8. **W2-08 — Redesign B7c (`graftPi1Target`) via global amalgamated pushout**
   - Target: Prove `W.Negligible G.spines` for `B7Theorem42Actual.actualPlacement` by cancelling child-core meridians globally in the amalgamated pushout of `positiveExterior` and `childExterior` (replacing refuted `compareRight`, DEFECT #8a).
   - Read: `lead_b7_actual_whole_exterior_roof/REPORT-20261118.md`, `lead_b7_actual_initial_principal_exterior_pi1/REPORT-20261119.md`, `lead_b7_actual_restricted_roof_port_pushout/REPORT-20261118.md`.
   - Done: Official exit 0 proving global `π₁`-surjectivity + meridian cancellation in the amalgamated roof pushout.
9. **W2-09 — Close `H2 B2S6` single 1-to-3 handle trade step**
   - Target: Discharge the admitted nonlocal strip of `exists_originalMarkedNonlocalExit` using `Pi1Data` + `b2s5_holds`, and assemble a single index-1 → index-3 trade (conditional on W2-03 `B2S7`).
   - Read: `lead_h2_b2s6_original_marked_nonlocal_flow_strip/REPORT-20261119.md`, `lead_h2_b2s5_literal_assembly/REPORT-20261118.md`, `B2SStatements.lean:71-76`.
   - Done: Official exit 0 proving one-step 1-handle trade with exact index-count change (`countIndex 1 - 1`, `countIndex 3 + 1`).
10. **W2-10 — Open NO-LANE `theorem41Strong` leaf `B4b` (`geometricDualNegligibleTarget`)**
    - Target: Prove `Poincare4D.Row4Design.geometricDualNegligibleTarget` (`R4DStatements.lean:141`: geometric duals make moved cores `π₁`-negligible via tubular-neighborhood Van Kampen).
    - Read: `lead_row4_design/source/R4DStatements.lean:98-145`, `R4DAssembly.lean:230-269`, `lead_thm51_rows34/source/R34Row4.lean:51-70`.
    - Done: Official exit 0 + std-3 audit closing `geometricDualNegligibleTarget` (2nd leaf of `theorem41Strong` behind W2-07).
