# Actual double-point loop and a two-core attachment

`formal435/Poincare4D/ActualKinkLoop.lean` selects the actual one-double-point
disk supplied by `ExplicitKinkCore.exists_disk_with_one_double_point 1`.
All consumers use the same `ActualKinkLoop.model : CoreData`; there are no
independent, potentially incompatible choices of the disk and its preimages.
The generic statements apply to any `CoreData` with those proved geometric
properties.

## The actual loop

For `d : CoreData`, `d.Image` is the actual subset `range d.map` of Euclidean
four-space, equipped with the induced topology. It is compact and Hausdorff.
The map `d.imageCore` is the actual disk map with codomain restricted to this
range. The actual straight segment `d.connector` in the source disk joins
`d.first` and `d.second`. Composing with `d.imageCore` gives the explicit
closed based path `d.doublePointLoop`, based at their common image.

`d.circleLoop` is the actual quotient-circle parametrization of that path.
The theorem `circleLoop_interval` identifies its value on every interval
parameter, including both endpoints, with the actual mapped segment. The
unique double-fiber formula and injectivity of the source segment prove that
this circle map is injective. Compactness then makes it an actual closed
embedding. A specified homeomorphism from the Euclidean unit circle to the
quotient circle defines the actual map `d.boundaryLoop` used for attachment.

## Another singular child, with explicit filling

The child is another copy of the same actual singular disk image `d.Image`.
Its attaching map `d.childBoundary` is its actual original disk boundary; the
upstream boundary-injectivity theorem makes this an actual closed embedding.
The next core space is the actual adjunction quotient

`d.Next = AdjunctionSpace d.childBoundary d.boundaryLoop`.

Thus it glues the child's actual boundary to the actual old double-point loop.
It is Hausdorff, and both the old image and the child image have actual closed
embeddings into it, proved through the reference adjunction-separation API.
This is not an abstract decorated product or an assumed loop-killing map.

`d.nextCoreFilling` is the composition of the child's actual core map with the
actual adjunction cell map. Its boundary equals
`d.oldInclusion (d.boundaryLoop s)` by the quotient's attaching relation.
The explicit radial contraction from `KinkyGeneratorFilling` gives an actual
nullhomotopy. Reparameterizing by the specified circle homeomorphism and using
the actual free-loop/based-path conversion proves

`next_kills_actual_doublePointPath`:

the induced map of the actual old inclusion sends the original based segment
path class to the identity. This is not merely an abstract homomorphism
vanishing on an unspecified generator. The companion
`next_kills_doublePointLoop_class` covers all classes coming from the marked
attaching circle.

`nextDiskCore_eq_iff` proves that the new child core retains exactly its original
unique pair of distinct preimages and has no extra collisions in the next
space. The child has therefore not been replaced by a nonsingular ordinary
disk.

## Exact scope

This module constructs actual singular core images, an actual embedded
double-point loop, and an actual two-core adjunction which kills that loop's
class. It does not yet prove here that the loop generates the entire
fundamental group; that is the independent `KinkCoreCircle` task.

That subsequent module has now proved the actual circle strong retraction,
circle homotopy equivalence, and nullhomotopy of the entire old inclusion.
`FiniteKinkCoreTower` further constructs actual finite adjunction stages and
proves their invariants by induction. These results preserve the core-space
scope described here.

These are core spaces, not four-dimensional manifold neighborhoods. The
module does not construct a framed thickened attaching port, prove a normal
neighborhood is a kinky handle, establish an infinite open-embedding Casson
tower, or identify the resulting open four-manifold with Euclidean space.
No nullhomotopy, group-killing map, contractibility, or standardness conclusion
is included as a constructor field.

## Verification

Lean 4.35.0-rc3 builds the module in 3408 jobs, with zero warnings. The 33
definition/theorem checks in `research/ActualKinkLoopAxiomAudit.lean` report
only `propext`, `Classical.choice`, and `Quot.sound`. The source has no `sorry`
and introduces no axiom. Source hashes, commands, and audit records are in
this directory.
