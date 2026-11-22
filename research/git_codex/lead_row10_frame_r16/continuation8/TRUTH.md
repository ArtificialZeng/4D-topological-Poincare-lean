# Row 10 R4.5 Truth & Attack Log (`TRUTH.md`)

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation8`
Rules followed: `COMMON_R17.md` §3.1 (attack before proving; compiled verdicts), §3.2 (non-vacuity on canonical unary, opposite kink sign, and branching mixed-sign trees), §3.4 (eliminate opaque choices).

## 1. Upstream R4.4 Refutations & Repairs Adopted in R4.5

All compiled refutations from continuation 7 (`R10FAttackR44.lean`) remain intact and frozen:
1. **Rank 1 (`FiniteBallIterationLeaf` under `StrictUpperInterior`) — REFUTED in R4.4, REPAIRED in R4.5**:
   - Compiled refutations: `R44.finiteBallIteration_empty_of_strictUpperInterior`, `R44.protected_strictEngulfing_empty_iteration`, `R44.stage5_cell_frontier_escapes`.
   - R4.5 repair: `R45.RepairedBallIterationLeafR45` adopts `R44.RepairedBallControl` (`cell_in_ball` + `ball_separates` → `IterationControl` via `R44.RepairedBallControl.toIterationControl`), which is compatible with `StrictUpperInterior (protectedEngulfingR45 U)`.
2. **Rank 2 (`MarkedLiftLeaf F S₅₁` on arbitrary `FramedTower N Q`) — REFUTED in R4.4, REPAIRED in R4.5**:
   - Compiled refutation: `R44.offTower_framedTower_no_markedLift` (off-tower `F` makes `ClosedFrame F` and `MarkedLiftLeaf F S` empty for every `S`).
   - R4.5 repair: frame input upgraded to `F : R44.RepairedFramedTower N Q` (`frame_in_tower : range base.frame ⊆ range base.intoLevel`), order of choice reversed so `CF : ClosedFrameLeafR45 F` is chosen BEFORE `J`, `J` carries `CollarAlignmentR45` + `covers_collar`, and `R45.liftConditions_of_closed_range_R45` proves full `R41.LiftConditions CF S₅₁.source` outright.
3. **Rank 4 (`S, B, Fork, _Frontier`) — `Fork` REFUTED on repeated unary, ALL 4 DEAD BINDERS REMOVED (`k = 4`)**:
   - Compiled refutation: `R10FNonVacuity4.repeated_unary_first_fork_empty`.
   - R4.5 disposition: dropped from the top-level reduction (`R45.row10Target_of_named_leaves_R45` builds without them; mathematically internal to the joint producer of `(O, M)`). Not counted as closed leaves.
4. **Rank 5 (`RegularReadLeaf J.selected`) — FALSE on wild continuous `IterationData` + BLOCKED by opaque `IterationData.geometry`, REPAIRED in R4.5**:
   - Opaque-choice diagnosis (Rule 3.4): `R41.IterationData.geometry := (retainedGeometryR4_explicit I.infinite).some` hides `offLimitCharts` behind `Nonempty.some`, making regular-chart smoothness at normal-rim points (`‖z.2‖ = normalRadius`) unprovable even when `finite n` is smooth.
   - R4.5 repair: `SmoothIterationDataR45` places `finite_smooth : ∀ n, SmoothEmbedding4 (base.finite n)` inside the selected iteration data, `explicitRetainedGeometryR4` exposes `offLimitCharts` transparently, and `R45.smooth_regular_of_smooth_iteration` + `smooth_retained_of_smooth_iteration` prove smoothness outright. Smoothness relocation is NOT counted as closing a leaf.

## 2. Attack Verdicts for Every R4.5 Leaf (`row10Target_of_named_leaves_R45`)

| R4.5 Binder | Statement | What was tried / checked | Verdict |
|---|---|---|---|
| `CF` | `ClosedFrameLeafR45 F` (`ClosedFrame F.base` on `RepairedFramedTower N Q`) | Tested off-tower `F` (ruled out by `RepairedFramedTower.frame_in_tower`); built explicit inhabitants on canonical `unary` (`sign = false`), `unaryPos` (`sign = true`), and branching mixed-sign `binaryMixed` (`R10FNonVacuityR45`, `R10FJointR45`); tested order-of-choice against perturbed/wide collars (fixed via `CF` before `J` + `CollarAlignmentR45` + `liftConditions_of_closed_range_R45`). Checked wild-oscillating abstract continuous `RepairedFramedTower` as `‖z.1‖ → cut⁺`: still has no `ClosedFrame` (unavoidable for frozen `R41.row10Target` itself; supplied by `ActualFrame.frameExtension` on H3 actual frames, documented in `FOR_MASTER.md`). | **SURVIVES** (on actual H3 frames; wild-oscillating abstract caveat documented) |
| `P` (external Row 8) | `R41.PlacementFamilyLeaf` | Checked input inhabitance (`sourceHost`, `sourceHostPin`) on `unary`, `unaryPos`, `binaryMixed` (`R10FNonVacuityR45`, `R10FJointR45`). | **SURVIVES** (external Row 8 contract; unchanged) |
| `U` | `R43.ProtectedUpperChartLeaf P` | Continuation-7 verdict retained (not upgraded); tested 1-component `unary`, `unaryPos`, `binaryMixed`; verified compatibility with `protectedEngulfingR45` (`EngulfingBallsInInterior` + `EngulfingBallsProtectedR45` + `StrictUpperInterior`) and `RepairedBallControl`. | **SURVIVES** (cont. 7 verdict retained) |
| `J` | `RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF` | Tested against `StrictUpperInterior` collision (one-sided `cell_in_ball` avoids Rank 1 contradiction while `ball_separates` still yields `IterationControl` + `FrontierControlLeaf`); tested against wild non-smooth `finite n` (ruled out by `SmoothIterationDataR45.finite_smooth` + `explicitRetainedGeometryR4`); tested against wide `CF` (resolved by `CollarAlignmentR45` + `covers_collar` + `liftConditions_of_closed_range_R45`); tested `CollarAlignmentR45.id` and `DefinesActual` non-vacuity on `unary`, `unaryPos`, `binaryMixed`. | **SURVIVES** |
| `O` | `OrderedAssociation S₅₁.source.tree` | Continuation-7 verdict retained (not upgraded); compiled inhabitants `unaryOrdered`, `unaryPosOrdered`, and branching mixed-sign `binaryMixedOrdered` (`R10FNonVacuityR45`). Dead binder `S` removed, eliminating top-level over-constraint. | **SURVIVES** (cont. 7 verdict retained) |
| `M` | `MeetingChoice O S₅₁.source.defining` | Continuation-7 verdict retained (not upgraded); verified `BetaPresentationR4` + `DefinesActual` input inhabitance on `unary`, `unaryPos`, `binaryMixed`, and downstream consumption by `R44.proper_of_meeting` and `R42.sep_of_meeting`. | **SURVIVES** (cont. 7 verdict retained) |
| `Bind` | `FullCollarBinding M.meeting (placementOfRepairedIterationR45 U CF J)` | Continuation-7 verdict retained (not upgraded); verified `OpenCollar` input inhabitance on `unary`, `unaryPos`, `binaryMixed` and joint threading in `R10FJointR45`. | **SURVIVES** (cont. 7 verdict retained) |
| `SphereSource` | `SphereSourceLeaf M.meeting.B S₅₁.defining_actual` | Continuation-7 verdict retained (not upgraded); verified input inhabitance and joint threading in `R10FJointR45`. | **SURVIVES** (cont. 7 verdict retained) |
| `B8` | `SphereResidualOn M.meeting.B SphereSource.chart (targetOnRepairedPlacementR45 ...)` | Continuation-7 verdict retained (not upgraded); verified input inhabitance and joint threading in `R10FJointR45`. | **SURVIVES** (cont. 7 verdict retained) |

No leaf of R4.5 is known false or known empty.

## 3. T4 Engulfing Engine Truth Checks (Non-Vacuity & Degenerate Cases)

Before claiming any T4 theorem, every new engulfing statement was checked for vacuity, reversed orientations, boundary avoidance, and curved (non-linear) embeddings:
- `R10FSmoothPushR45`: `exists_supported_stretch_E4` and `smooth_ball_engulf_tube_step` verified non-vacuous by `tube_engulfing_E4_nonvacuous` (stretching `tubeBox (1/2) (1/2) ⊆ unitOpen E₄` onto `tubeBox 5 (1/2)`).
- `R10FSpineEngulfingR45`: `smooth_engulf_finite_steps_R45` and `protectedUpperCharts_of_spine_and_slit_disks_R45` verified non-vacuous by `multi_step_tube_engulfing_E4_nonvacuous` (2-stage stretch onto `tubeBox 8 (1/2)`). Note: `protectedUpperCharts_of_spine_and_slit_disks_R45` is **CONDITIONAL** on spine contraction + `SlitDiskEngulfingDataR45` (explicitly labeled REDUCED, not closing `U`).
- `R10FArcPushR45`, `R10FArcEngulfingR45`, `R10FArcStageR45`, & `R10FTreeStageR45`:
  - Tested both slice-chart orientations (`StrictMonoOn` and `StrictAntiOn` via `negFstDiffeo` conjugation), endpoint contact (`γ 0 ∈ C` allowed because `hC_disj` only requires `γ t ∉ C` on `Ioc 0 1` and the `a < s_a < s_b < b` shift keeps every push support strictly disjoint from `C ∪ γ '' Icc 0 a`), and non-linear curved embeddings (`curved_arc_engulfing_E4_nonvacuous`: parabolic arc `t ↦ (3*t, t^2, 0, 0)` engulfed into `unitOpen E₄` fixing `{x | x 0 ≤ -1}`).
  - Tested transfer onto boundaryless protected open subsets `U : Opens (Stage Q 5)` avoiding `physicalBoundary Q 5` via `boundaryless_protected_open_stage_R45` and `interiorAtlasDiffeomorph` for both single arcs (`smooth_engulf_arc_in_protected_stage_R45`) and finite embedded trees (`smooth_engulf_finite_tree_in_protected_stage_R45`).
  - Tested compactly supported smooth 2-disk push (`exists_supported_rect_push_prod`, `smooth_engulf_chart_disk_R45`) on a concrete 2-disk `[0, 3] × [-1/4, 1/4] × {0}` in `E₄` fixing `{x | x 0 ≤ 0}` pointwise (`smooth_disk_push_E4_nonvacuous`).
