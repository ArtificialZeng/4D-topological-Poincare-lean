# Row 10 obligations after continuation 6

Counts concern independent hypotheses of the terminal theorem. The accepted
general route is R4.2. The protected engulfing route specializes the choice of
engulfing family and constructs the frontier proof from that same iteration.
The new terminal theorem is
`Poincare4D.R10F.R43.row10Target_of_protected_engulfing_leaves`.
It compiled officially. [Frame receipt 001](build/R10FFrameR43-001.json)

| Terminal route | Open own before | Open own after | Waits for Row 8 |
|---|---:|---:|---:|
| R4.2 with an independently supplied engulfing family | 15 | 15 | 1 |
| Protected engulfing construction | 15 | 14 | 1 |

Retained geometry, the corrected request, and the terminal conclusion all stay
on R4.2. Here `I := J.selected`, `S₅₁ := sourceOfLeaves J Bdry
(regularChart_of_regular_read I Charts)`, `D := S₅₁.source.defining`,
`A := MarkedLiftLeaf.mark S₅₁ L`, `K := MarkedLiftLeaf.lift S₅₁ L` and
`p := placementOf A S₅₁.source K`. The accepted telescope and the complete
inherited ledger are in [continuation 5](../continuation5/LEAVES_ROW10.md).

| Hypothesis or producer | Owner | Status and inhabitance |
|---|---|---|
| `P : PlacementFamilyLeaf` | Row 8 | WAITS. Actual unary pinned host is inhabited. The selected thirteen-layer family is UNKNOWN. |
| `U : ProtectedUpperChartLeaf P` | Row 10 | OPEN. For every `Q, G, pin` it asks `Nonempty (ProtectedUpperCharts (placed P G pin))`. The missing step is one open smooth ℝ⁴ chart on each whole placed upper component, simultaneously disjoint and avoiding the physical boundary and the first three protected spines. |
| `J : FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ` | Row 10 | OPEN. The selected finite iteration with this precise engulfing family is UNKNOWN. |
| `Charts : R42.RegularReadLeaf I` | Row 10 | OPEN. The canonical continuous germs are proved. Smoothness and full rank into the selected host are UNKNOWN. |
| `L : MarkedLiftLeaf F S₅₁` | Row 10 | OPEN. Existing actual frame model at the original cut. The lift on the selected source is UNKNOWN. |
| `O : OrderedAssociation S₅₁.source.tree` | Row 10 | OPEN. Unary ordered model inhabited. Compatible selected tree choice UNKNOWN. |
| `S : MarkedSiblingFamily O` | Row 10 | OPEN. Exact marked upper-package placements and ordered tails UNKNOWN. |
| `B : BranchChartFamily O D` | Row 10 | OPEN. Repeated unary chart model inhabited. Selected source charts UNKNOWN. |
| `Fork : ForkExtensionFamily S B` | Row 10 | OPEN. All common-stage and landing equations. The repeated unary first fork is empty. |
| `M : MeetingChoice O D` | Row 10 | OPEN. Equivalent to `Nonempty (MeetingCore O D)`. The actual selected agreement remains UNKNOWN. |
| `Frontier : letI := M.metric; BranchBinding (geometry_of_siblings_and_forks Fork) M.meeting` | Row 10 | OPEN. Constant-true branch is empty. A different actual slice is inhabited. Selected markings UNKNOWN. |
| `Bind : letI := M.metric; FullCollarBinding M.meeting p` | Row 10 | OPEN. Full pointwise matching at the original cut on this meeting UNKNOWN. |
| `Gaps : letI := M.metric; BareGapCompactLeaf M.meeting` | Row 10 | OPEN. On `DefinesActual`, equivalent to the R4.2 `GapAvoidsPositiveLeaf M.meeting` by `gapAvoidsPositive_iff_bareGap_compact`. |
| `SphereSource : letI := M.metric; SphereSourceLeaf M.meeting.B S₅₁.defining_actual` | Row 10 | OPEN. The actual standalone β interior and infinity are inhabited. Theorem 2.1 chart UNKNOWN. |
| `B8 : letI := M.metric; SphereResidualOn M.meeting.B SphereSource.chart (targetOnPlacement S₅₁.source S₅₁.defining_actual A K M.meeting Bind g)` | Row 10 | OPEN. Finite large-fiber sets at every positive scale and nowhere-density of singular values. `g` is the same proper and separated geometry from `Gaps` and the meeting as in R4.2. |

The general R4.2 route uses `E : RelativeEngulfingLeaf P` in place of `U`
and has its separate `Bdry : FrontierControlLeaf I` assumption. The protected route removes that assumption by supplying the boundary
behavior in the construction of `E`. The already proved Sep and B6.TARGET
remain available on both routes. Frontier control is the one newly supplied
terminal input on the protected route.

## Exact geometric residues

- **Properness**. `BareGapCompactLeaf M := ∀ j : M.B.Unexplored, IsCompact (M.B.bareGap j)`.
  This includes the exceptional gap. The entire β map is proper iff this holds
  on actual R4. Bare gaps have a point on the design and a compact ideal-model
  frontier transported by `g`. The accepted standalone β presentation has a
  noncompact bare gap with unbounded approach to the deleted normal rim. It
  has no exact meeting by the earlier separation obstruction.
- **Meeting**. `MeetingCore O D` in
  [R10FMeetingCoreR43.lean](source/R10FMeetingCoreR43.lean) is the precise
  interface. The compact marked inclusion
  `ClosedDesignPlacement S B` ports `g` and its exact range. The
  actual disk, gap and collar readouts, quotient topology of `B.q ∘ g`,
  and its pointwise `HandleAlphaRel` fibers remain OPEN. Neither
  `qA` nor `f`, their quotient property, nor `r` is a separate
  producer input.
- **Paired diagonal**. In addition to compact bare gaps,
  `PairedChartLeaf M` asks for a compatible metric on `D.K` and charts
  containing each entire paired disk/gap carrier, with a null chart-carrier
  family. See [R10FPairedCellsR43.lean](source/R10FPairedCellsR43.lean).
  The paired carrier contains a point outside the design and therefore lies
  partly outside the closed design chart. This is an indirect B8 producer.
- **Engulfing**. A finite simultaneous protected smooth atlas already exists
  for every placed upper component. The extra-layer branches give pairwise
  disjoint protected neighborhoods in which the original upper-component loops
  die. The missing smooth embedding
  is a single open chart enclosing the entire six-layer component, with
  room for the supported move. Freedman §5, F:1683–1697.
- **Initial balls for arbitrary `E)**. The residual rim condition is
  `∀ v (x : FourBall), ‖x.val‖ = 1 →`
  `occurrenceInHost (I.occurrence 0 v) x ∈ physicalBoundary Q 5 →`
  `occurrenceInHost (I.occurrence 0 v) x ∈ range (rootMark Q 5)`.
  The closed-ball type supplies interior avoidance for its open part.
  The protected chart construction keeps every point of the selected closed
  balls in the host interior.

## Non-vacuity checks

A proved implication is classified separately from inhabitance of the
particular source-dependent data it takes.

| Compiled slices or prior certificates | Actual input check |
|---|---|
| `explicit_bareGap_not_compact`, `explicit_beta_not_proper`, `actual_retained_locallyConnected` | NON-VACUOUS. `R4NonVacuity.unary_explicit_data_nonempty` and the canonical retained witness supply the unary β input and its geometry. The explicit gap contains normal zero as well as points approaching the deleted frontier. |
| `design_beta_proper_quotient`, `designFiber_compact`, `designFiber_nonempty`, `bareGap_inter_unexplored`, `bareGap_off_design_eq`, `bareGap_has_anchor`, `bare_frontier_in_design`, `compact_gapPlus_of_bare`, `proper_iff_bareGap_compact`, `gapAvoidsPositive_iff_bareGap_compact` | PROVED as reductions. The canonical retained geometry is NON-VACUOUS. Inhabitance of the exact selected meeting is UNKNOWN. The standalone explicit β presentation cannot witness those meeting premises. |
| `includeDesign_range_compl_rim`, `wordMap_in_open_unit`, `closedGap_in_open_unit`, `modelHole_compact` | NON-VACUOUS. The accepted unary admissible α data inhabit the actual model. |
| `closedPlacement_open_read`, `restrictedClosedPlacement_embedding`, `restrictedClosedPlacement_range`, `meeting_of_core`, `meetingChoice_iff_core`, `compact_actual_hole_frontier` | PROVED as reductions. The ideal α model and canonical closed seam are NON-VACUOUS. An actual selected `ClosedDesignPlacement` or `MeetingCore` is UNKNOWN. |
| `pairedCarrier_compact`, `pairedCarrier_meets_complement`, `upperDiagonal_of_pairedCharts` | PROVED as reductions. The carrier includes its indexed gap component; actual selected meeting and whole paired chart family are UNKNOWN. |
| `host_interior_partial_diffeomorph`, `smoothUnitBall`, `interior_of_equal_dim_injection`, `physicalBoundary_iff_chart_height`, `interior_range_of_local_boundary_reflection` | NON-VACUOUS at the level of native stage and Euclidean models. `native_root_relative_boundary_model` exhibits the marked boundary case. |
| `placedUpper_point_smooth_chart`, `finite_protected_smooth_cover`, `placedBranchTwelve_disjoint`, `placedBranchTwelve_protected`, `exists_disjoint_protected_nullity_neighborhoods` | Conditional actual-placement results. The native stage, its smooth atlas, and original upper components are inhabited. Inhabitance of the selected three-spine thirteen-layer placement remains UNKNOWN. |
| `engulfed_with_interior_balls`, `relativeEngulfing_with_interior_balls`, `protectedEngulfing_balls`, `occurrence_disjoint_boundary`, `initialBallBoundary_of_interior_balls` | Conditional on the whole protected charts or the indicated interior-ball family. Inhabitance of the actual selected family stays UNKNOWN. |
| `placedStage_interior_maps_interior`, `raw_ambient_germ_is_interior`, `closedFourBall_open_part_avoids_boundary`, `stage_interior_base_lt`, `physicalBoundary_iff_root_on_stable` | NON-VACUOUS native local content. The Euclidean equal-dimensional and half-space models are genuine. Statement-specific source selections, where present, remain conditional. |
| `initial_hostBoundary_iff_root`, `negativeRootExposure`, `occurrenceInHost_range`, `initialBallBoundary_iff_rim`, `frontierControl_iff_initial_ball_boundary`, `frontierControl_of_interior_engulfing`, `frontierControl_of_protected_engulfing`, terminal theorem | Conditional on the prescribed iteration or terminal producers. `actual_negative_away_from_positive` supplies the literal nonempty marked locus. The actual selected iteration and terminal telescope are UNKNOWN. No theorem on these data is claimed as VACUOUS absent an emptiness proof. |
| `preconnected_inter_frontier`, `compact_in_chart_has_ball` | NON-VACUOUS general lemmas. A real segment crossing a closed interval and a singleton in the Euclidean identity chart give the local configurations. |
| `radialIn_normSq`, `radialOut_normSq`, `radialIn_mem`, `radial_left`, `radial_right`, `norm_squared_smooth`, `radialIn_smooth`, `radialOut_smooth` | NON-VACUOUS Euclidean normalizations. The vector space and open unit ball both contain zero. |
| `rootMark_val`, `actual_negative_away_from_positive`, `native_root_relative_boundary_model` | NON-VACUOUS. The literal normal-zero mark survives the positive-frontier deletion. The marked root also has a concrete point on the physical boundary for the native half-space test. |
