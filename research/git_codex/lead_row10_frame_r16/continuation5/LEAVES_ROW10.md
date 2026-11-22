# Row 10 leaves on the corrected stage and R4.2

| Independent hypotheses of the terminal theorem | Before run 5 | After run 5 |
|---|---:|---:|
| Open and owned by Row 10 | 16 | 15 |
| Open and waits for Row 8 | 1 | 1 |
| Proved outright among the tracked producer inputs | 0 | 2 |

The two outright proofs counted here are Sep and B6.TARGET, with B6.TARGET
tracked separately from the old compound sphere record. B8's protected-set
clause is proved within a still-open input.

B6.TARGET is a proved consequence of the selected α/β data. Splitting the old
`SphereChoice` into B6.SOURCE and B8 adds one independent open input. Separation
is supplied by the exact meeting (one fewer input). The upper-diagonal cells are a
possible producer for B8. The recognition consumer takes B8 directly, so it does
not require the cells independently (one fewer input). The upper-diagonal
geometry itself remains OPEN. The count concerns terminal assumptions, with
no credit for closing the upper-diagonal construction.

The terminal theorem is `Poincare4D.R10F.R42.row10Target_of_named_leaves` in
`source/R10FFrameR42.lean`. Unqualified inherited declarations are in
`Poincare4D.R10F.R41`. Put `I := J.selected`, `S₅₁ := sourceOfLeaves J Bdry
(R42.regularChart_of_regular_read J.selected Charts)`, `D := S₅₁.source.defining`, `A :=
MarkedLiftLeaf.mark S₅₁ L`, `K := MarkedLiftLeaf.lift S₅₁ L` and
`p := placementOf A S₅₁.source K`. These are the selected actual compact
realization and corrected stage at the original cut.

| Binder and exact type | Owner | Status and actual inhabitance |
|---|---|---|
| `P : PlacementFamilyLeaf`, i.e. `∀ Q (G : GeometricTower Q 5), BlockPin G → PlacementThirteen G` | Row 8 | WAITS FOR ROW 8. Actual unary pin proved. Actual marked thirteen-layer family UNKNOWN. |
| `E : RelativeEngulfingLeaf P`, i.e. `∀ Q G pin (ε : ℝ), 0 < ε → Engulfed (placed P G pin) ε` | Row 10 | OPEN. For any supplied P, disjoint open neighborhoods and contraction in the specified charts are proved. Exact remaining sufficient input `ProtectedUpperChartLeaf P` below. |
| `J : FiniteBallIterationLeaf P E Q hQ`, selected `I : IterationData P E Q hQ` with `FiniteBallControl I` | Row 10 | OPEN. Actual selected successive placements and ball controls UNKNOWN. |
| `Bdry : FrontierControlLeaf I` | Row 10 | OPEN. The compact frontier read follows from `NegativeRootExposureLeaf I` and `InitialBallBoundaryLeaf I`. Positive exterior follows from the ball test. Actual I and these residual inputs are UNKNOWN. Actual I UNKNOWN. |
| `Charts : R42.RegularReadLeaf I`, i.e. `letI := I.geometry.regularCharts; FiniteChartRead I (Subtype.val : I.geometry.regular → I.defining.K)` | Row 10 | OPEN. Only the regular finite germs and full rank remain. Canonical atlases inhabited. `regular_chunk_germ` supplies the continuous stage germ at the required depth. Its smoothness and full rank into the selected host remain UNKNOWN. |
| `L : MarkedLiftLeaf F S₅₁` | Row 10 | OPEN. The closed frame model at R/2 exists. The lift with exact coverage and avoidance on this source and cut UNKNOWN. |
| `O : OrderedAssociation S₅₁.source.tree` | Row 10 | OPEN. `JointAssociation.unaryOrdered` inhabits the unary model. A compatible choice for the selected tree, including its fork geometry, is UNKNOWN. |
| `S : MarkedSiblingFamily O` | Row 10 | OPEN. Marked upper-package placements and ordered tails UNKNOWN. |
| `B : BranchChartFamily O D` | Row 10 | OPEN. `repeatedUnaryCharts` inhabits the unary model. Compatible branch charts for the selected source UNKNOWN. |
| `Fork : ForkExtensionFamily S B` | Row 10 | OPEN. All extension, common-stage and landing equations remain. The repeated unary first fork is empty. |
| `M : R10F.MeetingChoice O D` | Row 10 | OPEN. Actual same-design geometry and matching fibers below remain. The standalone actual β witness has nonempty support but is excluded by `no_meeting_with_explicit_beta`. |
| `Frontier : letI := M.metric; BranchBinding (geometry_of_siblings_and_forks Fork) M.meeting` | Row 10 | OPEN. Top slice/domain proved empty. `frontierSlice_bottom_nonempty` exhibits a different slice with an actual ideal representative. The selected slice markings and pointwise agreement remain UNKNOWN. |
| `Bind : letI := M.metric; FullCollarBinding M.meeting p` | Row 10 | OPEN. The full pointwise equations on the original cut and the same meeting UNKNOWN. |
| `Gaps : letI := M.metric; R42.GapAvoidsPositiveLeaf M.meeting` | Row 10 | OPEN. This is compactness of each gap-plus, equivalently avoidance of the deleted positive frontier by its ambient closure. It includes the exceptional gap. |
| `SphereSource : letI := M.metric; R42.SphereSourceLeaf M.meeting.B S₅₁.defining_actual` | Row 10 | OPEN. The actual unary interior and infinity fiber are inhabited. Theorem 2.1's sphere chart UNKNOWN. |
| `B8 : letI := M.metric; R42.SphereResidualOn M.meeting.B SphereSource.chart (R42.targetOnPlacement S₅₁.source S₅₁.defining_actual A K M.meeting Bind g)` | Row 10 | OPEN. Only finite large-fiber sets at every positive scale and the nowhere-density of singular values remain. The closed singular-free set containing the entire collar image and infinity is proved, and singular values are countable. Here `g` is the geometry using separation and `(proper_iff_avoids_positive M.meeting S₅₁.defining_actual).2 Gaps`. |

## Exact reduced geometry and proved clauses

- **MeetingChoice.** The residual geometric data are the `B`, `g`, `designLift`,
  `diskIndex`, `diskParam`, `gapIndex` fields of `MeetingR4` and their
  `g_embedding`, `g_range`, `collar_protected`, `collar_lift`,
  `disk_carrier`, `diskParam_range`, `disk_transport`,
  `hole_frontier_carrier` and `gap_frontier` equations. At a chosen
  admissible `θ`, use the existing α producer for `qA`. For proper `B.q`,
  `meeting_descent_of_fibers` supplies `f`, `f_rep`, `r` and
  `representative` from `Surjective (B.q ∘ g)` and
  `∀ x y : designCarrier O.readout, B.q (g (designProjection O.readout x)) =
  B.q (g (designProjection O.readout y)) ↔ qA x.val = qA y.val`.
  This is an assembly reduction. The residual actual geometric data, proper
  quotient and fiber matching are OPEN.
- **Sep.** PROVED by `sep_of_meeting` for every `MeetingR4 O D Y`.
  `protected_design_avoids_support` extends it to every protected design
  representative. The proof excludes real disks and gap frontiers by their
  ideal support and excludes bare-gap interiors by the local α injectivity.
  Actual selected M UNKNOWN. The compiled explicit actual β counterexample
  `explicit_beta_not_sep` shows why the premise must be a meeting.
- **Proper.** PROVED equivalence `proper_iff_avoids_positive` under
  `DefinesActual D` and the exact meeting. The remaining geometric test is
  `∀ x : M.B.support, Disjoint (closure ((Subtype.val : D.Retained → D.K) ''
  M.B.gapPlus x)) D.positiveFrontier`. The standalone support is inhabited.
- **Diagonal.** `compactMetric_of_actual` is PROVED for every nonterminal tree
  with its actual defining data. The remaining sufficient B8 geometry uses any
  such compatible metric and `cells : ℕ → C(FourBall,D.K)` with
  `∀ n, IsEmbedding (cells n)`, `∀ ε > 0, {n | ε ≤ Metric.diam (range (cells n))}.Finite`,
  and `∀ n, Subtype.val '' (range (M.B.disk n) ∪
  gapForR4 M.B (M.gapIndex (some (M.diskIndex n)))) ⊆ range (cells n)`.
  The paired cells and their nullity are OPEN.
- **Engulfing.** `ProtectedUpperChartLeaf P` asks
  `∀ Q (G : GeometricTower Q 5) (pin : BlockPin G),
  Nonempty (ProtectedUpperCharts (placed P G pin))`. Its opens contain the
  corresponding compact upper six layers, are pairwise disjoint and avoid
  `physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩`.
  Those three set conditions are PROVED by `exists_protected_upper_neighborhoods`.
  The exact missing geometric construction is a choice of such opens with
  `EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)),𝓡∂ 4⟯ U v`
  for each vertex, using the actual stage atlas. The compactly supported
  ambient motions, embedding of small closed balls, diameter bounds,
  simultaneous disjoint assembly and preserved markings are PROVED from it.
- **Frontier.** `InitialBallBoundaryLeaf I` is
  `∀ v, (I.occurrence 0 v).ballImage ∩ physicalBoundary Q 5 ⊆ range (rootMark Q 5)`.
  `retained_interior_away_from_negative` proves the exposure
  clause outside the closed negative mark. The remaining exposure test
  `NegativeRootExposureLeaf I` has exact type
  `∀ x ∈ range I.defining.closedAttaching, x ∉ I.defining.positiveFrontier →
  ∃ (n : ℕ) (k : Stage I.tree (chunkDepth n)),
    finiteInKR4 I.defining (chunkDepth n) k = x ∧
    I.finite n k ∈ interior (range (I.finite n))`.
  `frontierControl_of_negative_and_initial_balls` uses these two tests and
  `J.selected_control`. The initial ball test supplies every positive exterior
  witness using the dense regular normal rim and the compact graph projection
  identity.
- **Regular chart.** `regularChart_of_regular_read` and
  `regularRead_iff` are PROVED universally. The retained inclusion and its
  rank are supplied by canonical R4. `regular_chunk_germ` supplies the
  continuous finite-stage lift and exact local read on the off-limit locus.

See the [continuation 4 inventory](../continuation4/LEAVES_ROW10.md) for the
Row 8 supplier dependencies by name and the exact inherited assembly data.
The R3 assembly is outside the import graph. `A9X.not_r3_a9Target` refutes the
old R3 target and the R3.2 producer remains with its owner.
