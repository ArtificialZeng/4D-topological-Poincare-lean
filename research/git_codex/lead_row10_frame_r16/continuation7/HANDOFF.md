# Row 10 continuation 7 — Handoff

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation7/`
Prefix: `R10F`, built strictly on top of accepted `continuation6/environment/environment.json` (single environment, untouched upstream freeze hashes).

## Summary of Results (T1–T4)

- **T1 (Attack before proving — DONE)**: Audited all 14 own open leaves of `R10FFrameR43.row10Target_of_protected_engulfing_leaves` in [SUSPECTS_ROW10.md](SUSPECTS_ROW10.md) and compiled two fatal counter-instances + minimal repairs:
  1. **Rank 1 (`J : FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ`)**: **FALSE / EMPTY** as stated whenever `StrictUpperInterior E` holds (`R10FStrictEngulfingR44.strictEngulfing_of_protected_charts`, `R10FAttackR44.finiteBallIteration_empty_of_strictUpperInterior`, `protected_strictEngulfing_empty_iteration`, `stage5_cell_frontier_escapes`, NON-VACUOUS on `unary`). `FiniteBallControl.contact` (`↔`) collides with invariance of domain (`open_ball_image_in_interior`) at attaching frontier points of `Stage I.tree 5`, and `protectedEngulfing U` hides `E` behind `Exists.choose`.
     - **Compiled minimal repair**: `R10FRepairsR44.RepairedBallControl` replaces `contact` (`↔`) with one-sided inclusion `cell_in_ball` plus asymptotic separation `ball_separates`, and still produces the exact downstream `IterationControl I` (`RepairedBallControl.toIterationControl`).
  2. **Rank 2 (`L : MarkedLiftLeaf F S₅₁`)**: **FALSE / EMPTY** as universally stated over `F : R10F.Corrected.FramedTower N Q` (`R10FAttackR44.offTower_framedTower_no_markedLift`, NON-VACUOUS on `unary`), because `FramedTower` omits `range F.frame ⊆ range F.intoLevel`; structurally `S₅₁` is also chosen before `F` without protecting `F.frame`.
     - **Compiled minimal repair**: `R10FRepairsR44.RepairedFramedTower` restores `frame_in_tower : range base.frame ⊆ range base.intoLevel` (proved necessary for any `ClosedFrame F` by `frame_in_tower_of_closedFrame`, NON-VACUOUS via `unary_repairedFramedTower_nonvacuous`).
  3. **Dead binders (`S, B, Fork, _Frontier`)**: Confirmed unused in `R10FFrameR42`/`R10FFrameR43`; kept in `R10FFrameR44` so dead-binder removal is never miscounted as closing leaves.

- **T2 (Properness — DONE; CLOSES LEAF #12, `14 → 13`)**:
  - Compiled proof that `BareGapCompactLeaf M` is **TRUE UNCONDITIONALLY** for every `M : MeetingR4 O D Y` with `DefinesActual D` (`R10FProperProofR44.bareGapCompact_of_meeting`, `proper_of_meeting`, `gapAvoidsPositive_of_meeting`). The escaping bare gap in `R10FExplicitGapEscapeR43` occurs **only** for the standalone witness `actualBetaPresentationR4` (which already fails `MeetingR4` by `no_meeting_with_explicit_beta`).
  - Proof architecture (6 modules, all ≤ 262 lines, zero `sorry`):
    1. `R10FSubStageConnR44`: local deletion connectedness lemma, open normal annulus connectedness, `subStage` path-connectedness, child-base radial bound.
    2. `R10FLocalBoxesR44`: local `Half3` positive-height boxes and complex outer-collar boxes.
    3. `R10FOneEndedR44`: `isPreconnected_subStage_sdiff_rim` (deleting `normalRim T` from every finite `subStage` stays preconnected).
    4. `R10FEndConnR44`: `isPreconnected_regionRetained` (increasing union of `subStage \ normalRim`), `open_region_image_and_dense` (density of `D.q '' regionRetained` in `D.q '' interior (region T (N+1) v)` via `exists_strictOffLimitRim_in_region`).
    5. `R10FRetainedEndR44`: **one-endedness of `D.Retained`** (`exists_connected_end_retained`, NON-VACUOUS via `unary_retained_one_ended_nonvacuous`).
    6. `R10FProperProofR44`: `not_compact_handle`, `not_compact_openDesign`, and **`bareGapCompact_of_meeting`**: compact frontier (`designFiber_compact`) + one-endedness of `D.Retained` forces each bare gap either to stay inside a compact `K'` or to force `M.B.openDesign ⊆ K'` (contradicting `not_compact_openDesign`).
  - `R10FFrameR44.row10Target_of_protected_engulfing_leaves_R44` eliminates `Gaps : BareGapCompactLeaf M.meeting` (**open own leaves: 14 → 13**, plus 1 waiting for Row 8).

- **T3 (Engulfing — REDUCED)**:
  - `R10FEngulfingR44.finite_protected_nullity_smooth_cover`: combines `exists_disjoint_protected_nullity_neighborhoods` and `placedUpper_point_smooth_chart` into simultaneous finite smooth covers strictly inside the pairwise disjoint protected `π₁`-nullity neighborhoods `U v`.
  - `R10FEngulfingR44.euclidean_chart_of_diffeo_into_ball_abstract`, `euclidean_chart_of_diffeo_into_ball`, `componentSmoothEngulfing_of_spine`, `protectedUpperCharts_of_component_engulfing`, `protectedUpperCharts_of_spine_engulfing`: proves that `ProtectedUpperCharts P` (and hence `Engulfed P ε` with interior balls) reduces to per-component smooth engulfing of a Freedman §5 (F:1683–1697) 1-complex spine inside `U v` (NON-VACUOUS transport via `euclidean_chart_transport_nonvacuous`).
  - Exact remaining obstacle for closing `U : ProtectedUpperChartLeaf P`: constructing the smooth 1-complex spine contraction of the 6-layer `upperSix` regular neighborhood plus 4D smooth general position (`1 + 1 + 1 < 4`) turning the `KillsPi1` null-homotopy in `U v` into an embedded smooth isotopy.

- **T4 (Whitney Framing Preservation — DONE)**:
  - Self-contained gauge/winding/phase layer on `R10FH4Port` + `H3TargetR4` (`R10FFramingGaugeR44`, zero import cycle with Row 11, NON-VACUOUS via `relativePhaseRead_nonvacuous_defect_zero`).
  - `R10FFramingReturnR44`: proves `returned_seam_probe_native`, `chosen_seam_probe_eq_source`, `returned_seam_probe_same_track`, `returned_seam_on_same_track`, `towerTube_frame_probe_same_track`, `same_track_preserves_gauges`, `same_track_preserves_defect`, and `same_track_preserves_defect_zero` using `TowerTube.frame_eq`, `ReturnedHandle.exact_return_frame`, and `ReturnedHandle.transport_eq`.
  - `R10FFramingCertR44`: defines the separate certificate record `H4WhitneyFramingCert Pk Ho M` indexed by existing `Ho : R10F.H4R4.H4Output Pk.toR3` and fixed `M : H4BoundaryPhaseReads Pk Ho gB gX` with exact `FOR_ROW10.md` body `whitneyFraming : H4WhitneyFramingLeaf Pk Ho M`, and proves `h4WhitneyFramingCert_of_source_towers`.

## Lead Decisions Needed

1. **Adopt T1 Rank 1 repair (`RepairedBallControl`)**: replace `FiniteBallControl.contact` (`↔`) with `cell_in_ball` + `ball_separates` and expose `E` transparently (do not hide behind `Exists.choose`), because `FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ` is provably empty whenever `StrictUpperInterior E` holds.
2. **Adopt T1 Rank 2 repair (`RepairedFramedTower`)**: require `range F.frame ⊆ range F.intoLevel` on `R10F.Corrected.FramedTower` and thread `F`'s closed collar into `S₅₁` selection.
3. **Wire H3d → T4 → Row 11**: H3d produces `SourceTowerFramingRead` with `defect = 0` at each source tower's attaching circle; Row 10's `h4WhitneyFramingCert_of_source_towers` delivers `H4WhitneyFramingCert Pk Ho M` for Row 11 (aligning the shared `RelativePhaseRead` type in a common predecessor if direct type identity with `R11F.RelativePhaseRead` is desired).

## Audit & Ledger

- Detailed leaf ledger & VACUOUS/NON-VACUOUS classification: [LEAVES_ROW10.md](LEAVES_ROW10.md)
- Ranked T1 attack audit: [SUSPECTS_ROW10.md](SUSPECTS_ROW10.md)
- Audit module: [R10FAudit7.lean](source/R10FAudit7.lean) — **OFFICIAL PASS** ([receipt 001](build/R10FAudit7-001.json)): `R10F_AUDIT7_PASS own_mods=14 owned=316 closure=101109 telescope=[F, P, U, J, Charts, L, O, S, B, Fork, M, _Frontier, Bind, SphereSource, B8]` (zero `_unsafe_rec`/`partial`/`unsafe`/`sorry`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`, upstream freeze hashes verified, every module ≤ 287 lines).
- Progress log: [PROGRESS.md](PROGRESS.md)
