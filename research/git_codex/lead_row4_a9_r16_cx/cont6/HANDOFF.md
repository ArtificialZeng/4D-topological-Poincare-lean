# A9 continuation 6

Neither requested closed term is available. The frozen `Row3GeometryR32` and
canonical `joinSupport` are the continuation 4 and continuation 5 definitions,
respectively. The two actual pins are still `positivePinnedR32` and
`negativePinnedR32` with their specified `SmoothStage` values.

## T1 · Oriented atlas, DONE and NON-VACUOUS

`positivePinnedAtlas`, `negativePinnedAtlas` and their corresponding
`_compatible` and `_cover` theorems compiled in `A9XPinnedAtlas6` (official exit
0). The chart sources are connected ball restrictions. Their parity relative
to the single topological reference chart is constant by the staged theorem
`chartOrientationParity_eq_of_isPreconnected`. Reflection in one axis
corrects the parity-one charts. The degree-to-determinant theorem and
coordinate conjugation give `positive_transition`. The analytic chart maps
still agree with the stage reads after composition with the linear reflection.

`ChartParity` was the sole missing object. The audit and local union overlay
are documented in [STAGING.md](STAGING.md). `A9XStagedAudit6` traverses the
actual atlas closure and all staged declarations and officially exited 0.

## T2 · Core regularity and exact obstruction

`positivePinned_not_joinedCoreStageRegular` (official exit 0,
`A9XStandardCoreObstruction6`) refutes the standard-source regularity target
at the actual positive pin. At cylinder time `1/2` and longitudinal
parameter `0`, the first imaginary coordinate has germ
`1/16 + (3/2) * max (-l) 0`. The point is outside the entire closed
`joinSupport`, by `positiveCenter_off_joinSupport`, and lies in the strict
parent block chart. A standard-source immersion would give differentiability
of this germ and hence of `abs` at zero. The proof applies to every fixed
track on the prescribed support and gives
`positivePinned_standardSource_geometry_empty`. This is an emptiness result
for the standard-source subtype of the record. For the unrestricted
`core_immersion` field, a different source atlas remains open.
`positiveGaugeChart` gives the explicit two-dimensional homeomorphism
from cylinder coordinates to the radial reads and its inverse. It is a
candidate local source chart at the central corner.

`joinedCore_regular_in_strict_disk` (official exit 0, `A9XDiskRegular6`)
gives full smooth rank in the entire strict depth-two disk, including its
internal port rims, for both actual signs. Strict right-arm regions outside
the taper are now covered by `joinedCore_regular_on_strict_right_arm`
(official exit 0). Other previously proved regions stay available.
`joinedCoreStageRegular_iff_residues` (official exit 0,
`A9XAttachingResidue6`) leaves exactly
`JoinedCoreAttachingRegular` and `JoinedCoreStrictExteriorRegular`.
Both are open on the negative pin.

The attach-circle values are fixed and have both the literal disk and
cylinder reads at time one. These are actual interior-of-stage points
(`joinedCore_attaching_circle_actual`). The theorem
`joinedCore_attaching_not_blockChart` (official exit 0,
`A9XAttachingNeedsSeamChart6`) proves that no one of the charts supplied
by `SmoothStage.block_charts` can cover any of those points. A rim read in
a chart compatible with the actual pinned stage is needed to settle the
two-sided smooth germ. The exported `SmoothStage` fields give only the
block-interior reads, and `VAX.pinnedTower` selects the stage from
`smoothStageTarget_holds_nov18` via `.some`. No lemma in that interface
identifies the selected stage's attaching-circle charts with explicit
seam coordinates. This is a blocker for the block-chart method. It does
not settle the exact negative regularity target.

## T3 · Crossings and torus

`childDisk_coincidence_classification` classifies every coincidence in the
closed child disk. `joinedCore_child_centres_meet` gives both actual
distinct parameters for each child kink. The two pinned children each have
one kink. `joinedCore_child_crossing_det` (official exit 0) proves a nonzero
determinant for the pair in every covering compatible atlas. The proof
reads the two coordinate planes in one block chart. The input points
are actual, and the determinant theorem uses standard coordinates only
at those two disk points.

`joinedCore_diskInterior_ne_exterior` rules out every coincidence between a
strict child-disk point and a point of the closed exterior.
`noExteriorDoublePoints_of_closedExteriorInjective` reduces the remaining
coincidence obligation to injectivity of the joined core on the closed
exterior. `actualExtendedCore_closedExterior_injective` proves injectivity
of the literal extended core on the closed exterior using the original
cylinder mark and height. Consequently
`joinedCore_exterior_coincidence_meets_taper` proves that any remaining
distinct-parameter coincidence with a strict exterior point meets
`joinTaperSupport` (both theorems officially compiled in
`A9XExteriorCoincidences6`). Residual injectivity involving the taper is
open. Given `JoinedCoreNoExteriorDoublePoints` and the
full immersion with standard germs at the child centres,
`joinedCoreNormalCrossingsOfNoExterior` produces the exact `NormalCrossings`
field for one child kink, including completeness and the no-triples clause.
These reductions compiled and do not assert that the full immersion inputs
are inhabited.

`positivePinnedTorusImmersion` and `negativePinnedTorusImmersion` give
unconditional full regular tori in the two pinned atlases. Both official
builds and the `_regular` checks are in `A9XPinnedTori6`. The unique global
incidence pair is the non-vacuous result from `joinedCoreContact_existsUnique`.
`joinedSingleOfStandardAtContact` uses only a standard source germ at this
meeting, so it can be applied with a recharting at the positive centre
elsewhere. A full core immersion is still needed to supply `single`.

## T4 · Closed terms

Neither requested term is closed. The complete record's non-vacuity gate
remains open. The distinct-port clauses are vacuous on the unary pins.
The existing unconditional local, track, atlas, torus and incidence results
all apply to actual objects. The reductions to open core inputs are not
claimed as inhabitants.

- `positivePinnedGeometryOfRechartedCore` awaits a full core immersion
  for the fixed map, its `core_regular` proof, `CoreSourceStandardAt` at
  the two child centres and the torus contact, and
  `JoinedCoreNoExteriorDoublePoints`.
- `negativePinnedGeometryOfResidues` consumes exactly
  `JoinedCoreAttachingRegular`, `JoinedCoreStrictExteriorRegular`,
  and `JoinedCoreNoExteriorDoublePoints` at the actual negative port.

`A9XAudit6` officially exited 0 for 21 delivered roots. It checks exact
pinned atlas, obstruction and torus types, the actual child-centre
incidences, the exact negative reduction, module ownership and closure
axioms. Both audits found exactly `propext`, `Classical.choice` and
`Quot.sound`.

The positive obstruction shows that a full proof on the fixed canonical
support must use source coordinates other than the standard ones somewhere.
The exact frozen record already allows this. The negative attaching-circle
obligation requires a two-sided coordinate read compatible with the actual
pinned stage. No change to either frozen definition was made.
