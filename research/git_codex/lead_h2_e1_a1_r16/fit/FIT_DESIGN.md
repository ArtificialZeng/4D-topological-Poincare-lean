# Designed H2 fit

The anchored H1 output, E1 windows, A1 charts and A2X.boundaryCollar are fixed.
All Y⁺, Q⁺ and Z carriers use one common push per index and the same four
certified slabs. B and X are still supplied downstream.

| Definition | Data read downstream |
|---|---|
| `designedFit O i` | Selects `SharpFittedPatches` at the actual window. Each footprint is a coordinate ball, with a second disjoint exterior ball in the away slot at positive indices. |
| `squeezeScale`, `smoothSqueeze`, `squeezeIso` | Set b to half the certified scale. Use a symmetric primitive of the smooth transition, with exact affine ends, positive derivative and smooth inverse. This removes both squeeze-break slope jumps. |
| `shortDepth`, `slabTriad`, `slabCarving` | End the four slabs at depth 2b, i.e. level-distance b/4. The raw image starts at b/2, and `freeBand` leaves room for the raw bevels. Footprints and slab carriers are pairwise disjoint. |
| `zero_middle_base_free` | The bottom middle-cut base at index zero is outside the away footprint by the certified lower-window alternatives. The free band also clears the other slabs. |

The detached slab components have fresh endpoint disks and the vertical sphere
product as side. The height there is the normalized collar coordinate.
Their relative chart-ball interior is dense in each closed slab. This excludes
the isolated-strand mechanism. The physical wall carries one affine reading
including its endpoints. This excludes the old constant/affine wall splice.

For the raw chamber, use the incoming and outgoing face groups defined by the
raw cut and physical face incidence. Smooth the ridges internal to one group.
Replace a ridge between groups by a transverse side strip with two convex
corners. Use the simultaneous push for the shared middle cut, preserving the
common cut and keeping its whole support inside the slab-free band. Its two
planar options are the smooth-supported symmetric slit for shared same-role
joins and the paired bevel for the transverse side strip. Structure the endpoint collars and side
band on these newly assigned faces. No old upper or side read is inherited.

| Reader | Precise properties of this design |
|---|---|
| A2 | `jointPush` restricts one embedding to raw Y and Q. The three carriers are the exact unions with `jointSlabs`. Entire slab clearance implies interior clearance. The certified upper rectangle places Y toward in the original Q. The exterior away ball gives a proper enlargement at index one. |
| A3 | Same-role smoothing and cross-role bevels supply the required corner charts. The raw side strip and each slab sphere have a product coordinate. Fresh lower, upper and side collars give the two residents, full frontier coverage and a middle interior seed off the side band. |
| B1 | Use the literal pushed Y and both pushed raw face ranges. The cross-role strips are placed at the overlaps of the raw face groups so the two corner retractions can run to opposite ends of a strip. The slab components have ball endpoint inclusions. The raw-component retractions and `Pi1Data` must be checked on these markings. |
| B2 | Use reviewed R3b on the exact A3 `BoundaryData`. The endpoint collars reach 0 and 1 and the side band retains whole longitudinal lines with unit descent. The given off-side middle seed lies outside the closed protected set. |
| B3/D1 | Read the same Z, B and X, the B2 state on this Q⁺, and the actual restricted push. The later carriers must supply E1Between and their level/trace comparisons. |

`rawMotionAt` composes the actual disjoint corrections. `jointLayout`,
`jointSlabs`, and `jointPush` are closed, with frozen A2 proved by
`a2_on_joint`. The remaining marked-band producer is `JointMarkSupply`
on these exact Y⁺ and Q⁺ triads, including their assembled smooth pieces,
three face collars, and the protected global product field.
