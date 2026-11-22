# Row 10 leaves on the corrected stage and R4.1

Names are in `Poincare4D.R10F.R41` unless qualified. The terminal telescope is
`row10Target_of_named_leaves` in `source/R10FNamedFrame.lean`. Its host is the actual
`sourceHost Q hQ`. `I := J.selected`, `S₅₁ := sourceOfLeaves J Bdry Charts`,
`D := S₅₁.source.defining` throughout. Dependent choices refer to this same data
and request. Each exact type is the indicated Lean binder type.

| Binder and exact type | Owner | Status | Actual inhabitance |
|---|---|---|---|
| `P : PlacementFamilyLeaf`, i.e. `∀ Q (G : GeometricTower Q 5), BlockPin G → PlacementThirteen G` | Row 8 | NEEDS ROW 8 | The unary host pin is proved. The marked thirteen-layer output is UNKNOWN. |
| `E : RelativeEngulfingLeaf P`, i.e. `∀ Q G pin (ε : ℝ), 0 < ε → Engulfed (placed P G pin) ε` | Row 10 | OPEN | Actual engulfing UNKNOWN. The standard closed 4-ball chart is inhabited. |
| `J : FiniteBallIterationLeaf P E Q hQ`, i.e. the selected `I : IterationData P E Q hQ` and `control : FiniteBallControl I` | Row 10 | OPEN | Actual selected successive placements and their finite ball controls UNKNOWN. |
| `Bdry : FrontierControlLeaf I` | Row 10 | OPEN | Finite interior exposure, exterior witnesses for positive points and host boundary restriction UNKNOWN. |
| `Charts : RegularChartLeaf I` | Row 10 | OPEN | Finite stabilized chart reads with rank on the retained and regular loci UNKNOWN for the placed chain. Canonical domain atlases exist. |
| `L : MarkedLiftLeaf F S₅₁`, i.e. the selected `frame : Corrected.ClosedFrame F` and `covers : LiftConditions frame S₅₁.source` | Row 10 | OPEN | Closed frame model at `R/2` exists. Closed coverage and open avoidance on the selected source UNKNOWN. |
| `O : OrderedAssociation S₅₁.source.tree` | Row 10 | OPEN | `JointAssociation.unaryOrdered` supplies the constant unary model. The selected source tree may differ. |
| `S : MarkedSiblingFamily O` | Row 10 | OPEN | Marked R4.1 placements on the actual upper packages, including their ordered tails, UNKNOWN. |
| `B : BranchChartFamily O D` | Row 10 | OPEN | `repeatedUnaryCharts` is inhabited on the unary defining sequence. Compatible actual branch charts for the selected source UNKNOWN. |
| `Fork : ForkExtensionFamily S B` | Row 10 | OPEN | Ordered extensions with the frontier cut, common ranges and package/sibling landing UNKNOWN. The repeated unary charts have an empty first-fork extension. |
| `M : R10F.MeetingChoice O D` | Row 10 | OPEN | Same actual meeting UNKNOWN. The standalone ideal admissible design and canonical beta models exist. |
| `Frontier : letI := M.metric; BranchBinding (geometry_of_siblings_and_forks Fork) M.meeting` | Row 10 | OPEN | Same branch slices and pointwise agreement UNKNOWN. |
| `Diagonal : letI := M.metric; M.meeting.upperDiagonalControlTarget` | Row 10 | OPEN | Actual selected meeting's upper diagonal UNKNOWN. |
| `Bind : letI := M.metric; FullCollarBinding M.meeting (placementOf (MarkedLiftLeaf.mark S₅₁ L) S₅₁.source (MarkedLiftLeaf.lift S₅₁ L))` | Row 10 | OPEN | Full collar pointwise equations on the same source and meeting UNKNOWN. |
| `Sep : letI := M.metric; betaCollarSeparationTargetR4 M.meeting.B` | Row 10 | OPEN | Separation on the selected presentation UNKNOWN. |
| `Proper : letI := M.metric; IsProperMap M.meeting.B.q` | Row 10 | OPEN | Properness on the selected presentation UNKNOWN. |
| `Sphere : letI := M.metric; R10F.SphereChoice M.meeting.B` | Row 10 | OPEN | Selected relative sphere models and their control UNKNOWN. |

Count of remaining terminal hypotheses on the row-10 path is **16 own + 1 waits for Row 8**.
The Row 8 placement leaf counts once. `placementFamilyLeaf_nonempty_iff` proves
that existence of the chosen family has the exact same per-host output shape as
the corresponding `Nonempty (PlacementThirteen G)` producer. Engulfment, iteration
and lift take the selected data explicitly. The underlying Row 8 leaves below belong to its
producer. Row 10's marked sibling family separately has the canonical pointwise mark on
a supplied source, and the coordinate test for a prescribed normalization is part of
that family.

## Row 8 supplier dependencies by name

Seven local applications of `theorem44Strong` yield the printed relative Mitosis
pattern. The missing `PlacementThirteen` producer also owes the six-layer readouts and
their coherent composition. It is not an import of the R3 assembly.

- `theorem44Strong_of` uses `theorem43Strong`, `subTowerTarget` (B7a, PROVED),
  `graftTarget` (B7b, OPEN), and `addendumSevenTarget` (B10′, OPEN).
- `theorem43Strong_of` uses `restrictTowerTarget` (B8a, PROVED), `collarChainTarget`
  (OPEN, from `embeddedShadowStrong`, `collarCorrectionTarget`, and
  `collarChainStepTarget`), `triangularStageTarget` (B9, OPEN), and
  `addendumFiveTarget` (B10, OPEN).
- The Theorem 4.2 route to the shadow uses `graftPi1Target`, `lemma31MovesTarget`,
  `geometricDualNegligibleTarget`, `towerNeighbourhoodTarget` and the revised
  A9 geometry. The old R3 `a9Target` is REFUTED by
  `A9X.not_r3_a9Target` in `lead_row4_a9_r16_cx/cont3/source/A9XNegativeA93.lean:127`
  at the negative-kink extended-core corner. Its geometry is owned by the R3.2 lane.
  Neither that refuted contract nor the R3 assembly is imported here.

## Proved reductions

- `FiniteBallControl.toIterationControl` constructs graph nesting, shrinking and
  separation from the finite upper-piece identification, parent boxes, seam contact,
  pairwise disjointness and diameter control. The compact read is continuous and
  injective by `FiniteReads.read_closedEmbedding`.
- `sourceChoice_of_placements` supplies the compact embedding, its full negative
  mark, three-spine agreement, exact positive frontier and both smooth embedding
  clauses. At each finite stage it reads the very same chart and pieces.
- `associationChoice_of_siblings_and_forks` derives `nesting`, `common_stage`,
  `package_commutes`, `sibling_commutes` and `frontier_overlap_control` at every fork.
  Only the displayed actual marked families remain inputs.
- `row10Target_of_named_leaves` composes these reductions with the accepted
  alpha/beta recognition and full-collar composition.

Local source evidence for the source construction is
`integration/research/sources/freedman1982.txt:1485–1532` (Mitosis)
and `:1673–1717` (relative engulfing, iteration, shrinking and the frontier).
