# Corrected common layout

`H2JStatements` uses the actual `H2L.canonicalWindows` and `canonicalFit`. Write
`b = (canonicalFit O i).b`, `t = level U x`, and `d = stripDepth` on the
indicated physical end. The four slabs occupy `0 ≤ d ≤ 4b`. The pushed raw
shell occupies `b/2 ≤ t ≤ 1-b/2`. The signed raw cut function for a cut `k`
is `(a3TailDepth O k).value`.

| Stratum at index `i` | Two depths and their domains | Geometry to check |
|---|---|---|
| Positive first cut against the pushed bottom or top | `+pushedCutDepth .first` and `pushedInwardDepth` for that end | Y⁺ and Z exterior cut. Omit the first cut at zero. Check both ends for footprint contacts. |
| Middle cut against the pushed bottom or top | `-pushedCutDepth .middle` for Y⁺, `+pushedCutDepth .middle` for Q⁺, with the same `pushedInwardDepth` | Opposite quadrants on one shared cut. Use one paired correction. `sharedCutPush_images` preserves the common half-ray in the model. The cut cancels in the pushed raw part of Z. |
| Finish cut against the pushed bottom or top | `-pushedCutDepth .finish` and `pushedInwardDepth` | Q⁺ and Z exterior cut. Check both ends for footprint contacts. |
| Each physical slab rim | Signed inward base depth for its footprint and `slabEndDepth .physical = d` | Lower side for yAway. Upper side for yToward, qAway, qToward. These slabs are pointwise fixed. A smooth two-face corner can be marked as such. |
| Each inner slab rim | Same signed base depth and `slabEndDepth .attachment = 4b-d` | Free rim when detached. At raw contact use the concave-rim correction on the raw half while fixing the slab sector. Test contact separately in Y⁺, Q⁺ and their union. |
| Cut crossings of the two interior squeeze break levels | Signed pushed cut depth and `t-b` or `t-(1-b)` | The exact squeeze is piecewise affine. A smooth signed cut depth through these levels requires a check or a correction. |

On the raw image `pushedCutDepth` is globally continuous, defined by the
inverse of the actual time-one embedding. Near the pushed bottom the inverse
branch in level coordinates is `2t-b`. Near the pushed top it is `2t-1+b`.
The ambient extensions now compile as `smooth_bottom_read` on the whole
closed bottom strip and `smooth_top_read_on_closed` on compact cap-backed
top read domains. The exact interior read has one-sided slopes `k` and
`2k` wherever the raw vertical derivative is `k`. `H2JSqueezeRead`
proves the resulting failure of differentiability at both breaks for
`k ≠ 0`, with the unit-slope model as an inhabitant.

For the accepted `canonicalFit` no smooth signed base depth is supplied at
`frontier yAway`, `frontier yToward`, `frontier qAway` or `frontier qToward`.
`WindowPatches` only exports compactness, residents, side membership and
some footprint separation. `upper_contained` gives membership in closed Q,
with no strict cut clearance; yAway has only one resident and an extension
condition. Thus compactness cannot yet separate a raw ridge from a slab that
may meet it. `SharpFittedPatches` gives ball coordinates and open gap data for
a separately selectable fit. An equality between that choice and
`canonicalFit` is unavailable. The active inner join is on a fixed slab, so
its profile has to fix the meeting point and the slab sector. The inward
diagonal profile has positive displacement at the vertex.

For a compact ridge with ambient depth germs of rank two in a collar open
set disjoint from the slabs, construct local sections with `df v = dg v = 1`.
`exists_contMDiffSection_forall_mem_convex_of_local` glues these conditions in
the tangent bundle, with zero constraints on the closed fixed set. The flow
construction needs a jointly continuous local flow with a uniform time on
the compact support, the group law for matching times and the depth equations
on the whole orbit segment. The difference and minimum recover injectivity
for the diagonal time profile. Disjoint closed supports permit
`SlabPreservingMotion.compose`. Shared cuts and fixed slab rims use their
corresponding profiles, which must satisfy their own exact depth equations.

`jointLayout O B X` is to specialize `jointLayoutFrom` to one closed producer
of `JointCorrection O B X`. `jointSlabsFrom` and `jointPushFrom` specialize to
that same producer. `JointCorrection` requires one `SlabPreservingMotion` per
index and the Y⁺, Q⁺ and Z marks on its three exact image sets. Its identity
inhabitant checks the A2 interface. `JointMarkSupply` on that identity is empty.
The open T3 data are `JointMarkSupply.Y` and `.Q` on the actual correction.
Each is a `MarkedCollarSupply`: a `CorneredPiece`, the lower, upper and side
`CollaredFace`s, a side resident, `A3ProductGerm`, `A3ProtectedBands`, and an
interior middle-height point outside the side band. The adapter derives two
horizontal residents, R2, all collar-band R3 clauses and seed room. The
accepted anchored H1 producer remains `h1Target_of_i3_i4_i5`.

### Compiled progress on the actual selected fit

- **NON-VACUOUS.** `actual_raw_disjoint_clearances` separates the six raw
  cut/end strata by compact neighborhoods within the physical collar.
  Separation from the fitted slabs remains open.
- **NON-VACUOUS.** `firstRidgeCorrection_nonempty` supplies the exact
  whole-ridge Y⁺ and Z images on the designated upper side at every positive
  index. `rawRidgeField_nonempty` calibrates both depths on every actual
  positive raw cut/end ridge. `indexZeroSharedFields_nonempty` supplies
  that data on both actual middle ridges at zero.
- **Necessary conditions.** `indexZeroDiagonal_requires_clearance` tests
  the diagonal displacement at the tip. `indexZeroShared_requires_away_clearance`
  tests the paired slit profile along the fixed physical collar line just
  below the tip. The exact shared profile cannot be used where the bottom
  tip base belongs to the selected away footprint.
- **VACUOUS input.** `no_jointMarkSupply_with_inherited_Q` rules out
  preserving both the old upper mark and old side read under any slab-fixed
  correction. New marks and all fields of the two supplies are needed.
