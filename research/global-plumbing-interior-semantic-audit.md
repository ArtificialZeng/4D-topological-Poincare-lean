# Independent audit of the intrinsic open plumbing locus

Frozen source: `formal435/Poincare4D/GlobalPlumbingInterior.lean`.
SHA256: `2e852ae98852037fbd4c190ddef52d4c430fa7caa139eff97faf90acf06013b3`.
No source is modified and no new theory is introduced by this audit.

## Conclusion and exact geometric locus

No substantive semantic defect was found. The module constructs an
actual open subset of the existing global compact quotient, proves
that the actual global homotopy preserves it, and restricts that
homotopy to an actual strong deformation onto the actual core part
inside this open subset. It does not yet claim a manifold structure.

Write `r=1/8`, `R=1/4`. In the actual local physical closed cross,
`localGood` is precisely the predicate

```text
norm(u)<r or norm(v)<r.
```

Since the physical point already belongs to the union of the two
closed tubes, this includes the open crossing and both long-end
port faces `norm(long)=R` with `norm(normal)<r`. Those faces must be
retained because they are glued to the outside region. It excludes
lateral faces `norm(normal)=r` when the other norm is at least `r`,
including the concave corner `norm(u)=norm(v)=r`; it also excludes the
normal-boundary corners of the two end ports. A coordinate with norm
exactly `r` is correctly retained when the other coordinate has norm
strictly below `r`, because that point is in the interior of the other
open tube. Thus equality in one coordinate is not mistakenly treated
as a boundary in all cases.

On the outside product, `outsideGood` requires `norm(base)<3` and
`norm(normal)<r`; membership of the base in the already defined
two-hole region still imposes both hole distances at least `R`.
Consequently both inner seam circles with interior normal coordinate
are retained, while the outer circle of radius three and all normal
boundary points are excluded. `outsideInclusion_mem_iff` makes this
exclusion hold in the actual quotient, not just in an outside
representative. In particular the entire retained outer marked
region is excluded.

## Saturation and openness

`localGood_port` and `outsideGood_port` prove the two actual predicates
agree on each complete actual port, both being exactly
`norm(port normal)<r`. The sign in the right physical coordinate
interchange is included and its norm preservation is used.

The two inclusion-membership equivalences use actual injectivity and
the exact cross-piece adjunction collision criterion. They ensure
there are no hidden representatives whose goodness disagrees.
`preimage_interiorSet` calculates the **entire** quotient-map preimage
as the disjoint-sum images of the two open good loci. The quotient
topology therefore proves `isOpen_interiorSet`, rather than openness
being assumed as a chart or manifold field.

## Actual open core and restricted homotopy

The coordinate-norm bound for the actual local homotopy is valid:
both coordinates of its endpoint have norm at most the corresponding
initial coordinate, and linear interpolation stays in those coordinate
closed balls. Thus a strict `localGood` inequality remains strict.
The outside homotopy keeps the base and scales the normal coordinate
by `1−t ∈ [0,1]`, preserving `outsideGood`. These yield
`homotopy_preserves_interior` on the actual whole quotient.

`core_mem_interior_iff` identifies the retained part of the actual
source disk exactly with `norm(x)<3`. On the outside zero section this
is the strict outer-base inequality. Both actual hole disks are wholly
inside that radius, and both actual local axes are good because one
coordinate is zero. The source boundary is therefore not smuggled into
the open locus.

`interiorCore` is the intersection of the actual full core image with
the open locus, viewed as a subset of `InteriorSpace`. This is the
image of the actual open source disk, not the compact closed source
disk. The file does **not** assert that it is compact and does not
use compactness to construct its restricted deformation. At time one
the original actual homotopy lies in the full core and, by preservation,
also in the open locus. It fixes that actual interior core at every
time because the original global homotopy fixes the complete actual
core. These facts prove the exact endpoint and relative-fixing fields
of `strongDeformationRetractInteriorCore`.

## Scope

The statements establish the specified intrinsic open geometric locus,
its openness in the quotient topology, and its actual interior-core
deformation. They do not identify this locus with Euclidean four-space,
derive a chart atlas or manifold instance in this file, identify the
closed quotient with a rounded framed kinky handle, or prove zero
framing or a Casson-handle theorem. No compactness assertion for the
open source or its pinched image is substituted for those gaps.

Independent direct-source and five-key-declaration checks are recorded
in `global_plumbing_interior_audit/`, including the exact exit codes,
source hash and axiom metadata in `verification.json`.
The direct-source command returned exit 0 with an empty diagnostic
log and zero warnings. The five selected endpoints are
`isOpen_interiorSet`, `localGood_port`, `core_mem_interior_iff`,
`homotopy_preserves_interior`, and
`strongDeformationRetractInteriorCore`. Their separate axiom check
returned exit 0 and reported only `propext`, `Classical.choice`, and
`Quot.sound`, with no `sorryAx`.
