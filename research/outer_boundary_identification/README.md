# Actual outer-face boundary identification and E3 charts

Both research sources are frozen. They only consume the original coherent
research import chain; they do not import the promoted copies of the new
147-module canonical atlas sources at the same time.

| Source | SHA-256 | Public queries |
| --- | --- | --- |
| `OuterFaceBoundary.lean` | `3fda735f0d0899c7f4335da659336cbbe5eb8679c8dbe94b91724ef3d7560eb9` | 16 |
| `OuterFaceBoundaryCharts.lean` | `a134c443064d2da81ed77d0bc15e94d27f9ceb1e5b13d76489ad5a99fe9eab6f` | 15 |

Official stable Lean 4.35.0 checked each complete source with exit 0 and an
empty diagnostic log. All **31** named public declaration axiom queries
exited 0 with only `propext`, `Classical.choice`, and `Quot.sound`.
Six tracked hashes for the identification source and seven for the chart
consumer stayed unchanged. The final consumer was rechecked against the
final research-chain `HalfSpaceBoundaryRestriction` source/object, SHA
`33fdbde8686da1509019e9040a8fd14ffec5b2d38f99311e2b98a4792bb7ef9e`.
The two evidence directories contain exact logs, queries, declarations,
hashes and verification metadata. No frozen source or main 147 module was
edited.

## Whole-source physical boundary equations

Namespace: `Poincare4D.OuterBoundaryIdentification`.

The frozen original `OuterFaceHalfSpace` two-family construction already
produces actual H4 charts on the actual plumbing quotient. These files
prove their compatibility with the **existing physical boundary subtype**
`GlobalPlumbingBoundaryDefs.BoundarySpace negative`; no boundary atlas is
assumed.

For every actual parameter `p` of the base-face chart, the normal vector
lies strictly inside the normal disk. Its physical base norm is
`3−baseDeficit`, with nonnegative base deficit. Thus actual boundary
membership is equivalent to base deficit zero. This argument includes
Cartesian normal zero and every phase/window value, not just a chosen
center or one longitudinal curve.

For every parameter of the normal-face chart, the base lies strictly
inside radius 3, in the original open annulus `(3/2,3)`. Its normal norm is
`normalRadius−normalDeficit`, with nonnegative normal deficit. Therefore
actual boundary membership is equivalent to normal deficit zero. This
includes base radius exactly 2 and all transverse coordinates.

The original H4 model places precisely the relevant actual deficit in
coordinate zero. Taking the original actual source range then proves:

```
baseFaceChartH4_normal_zero_iff negative c x hx
normalFaceChartH4_normal_zero_iff negative c x hx
```

For **every** `x` in each respective entire actual chart source, these say
that standard normal coordinate zero is equivalent to `x ∈ boundarySet
negative`. No equation outside the chart source is asserted.

The two nonempty boundary-source witnesses are also constructed, rather
than assumed: zero base deficit/zero normal Cartesian vector for the base
face, and actual Cartesian base point `2`/zero normal deficit for the
normal face. They are genuine members of the actual boundary and original
H4 chart source.

## Actual three-dimensional restrictions

`OuterFaceBoundaryCharts` consumes the separately proved generic
`HalfSpaceBoundaryRestriction.boundaryChart` with these actual equations
and witnesses. That generic construction uses an explicit homeomorphism
between the zero-normal plane and E3, actual ambient chart inverse equations,
and relatively open source/target sets. It does not require an existing
boundary `ChartedSpace` instance.

The resulting actual boundary charts are

```
baseFaceE3Chart negative c
normalFaceE3Chart negative c
```

Both are `OpenPartialHomeomorph (BoundarySpace negative) E3`. Their sources
are **exactly** the preimages under boundary inclusion of the respective
original H4 chart sources. Their targets are exactly the original H4
targets pulled back under actual zero insertion `E3 → H4`.

On every boundary point in the relevant source, the chart value is
`zeroProject` of the actual original H4 chart value. The `_at_parameter`
lemmas further read the full three coordinates on the whole zero-deficit
slice: phase-window angle followed by both Cartesian coordinates. They
hold for any allowed parameter with deficit zero, not only the selected
witness.

The coverage interfaces are:

* `exists_baseFaceE3Chart negative x p hx hbase hnormal`, for an actual
  boundary point `x` represented by `outsideInclusion negative p`, base
  norm 3 and normal norm `<normalRadius`;
* `exists_normalFaceE3Chart negative x p hx hbase hbase2 hnormal`, for base
  norm `<3` and `≥2`, and normal norm `normalRadius`.

Here `hx` is the literal equality of representatives. Both conclusions
supply an actual phase center `c` with `x` in the E3 chart source. Coverage
is derived from the original actual face construction; it is not supplied
as a geometry field.

These are the two outer single-face boundary chart families. Full boundary
coverage still requires the Q and corner families, and its assembly is a
separate consumer. No whole-boundary atlas, new attachment manifold, smooth
structure, framing, or infinite Casson-handle conclusion is claimed here.

## Reproduction

From `stable435/formal`, put official Lean 4.35.0 on `PATH`, and add the
six actual research module roots to `LEAN_PATH`:

```sh
export LEAN_PATH="$PWD/../../research/halfspace_collar:$PWD/../../research/plumbing_corner:$PWD/../../research/plumbing_outer_faces:$PWD/../../research/compact_atlas_models:$PWD/../../research/outer_boundary_identification:$PWD/../../research/compact_boundary_identification${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root=../../research/outer_boundary_identification \
  ../../research/outer_boundary_identification/OuterFaceBoundary.lean \
  -o ../../research/outer_boundary_identification/OuterFaceBoundary.olean
lake env lean --root=../../research/outer_boundary_identification \
  ../../research/outer_boundary_identification/OuterFaceBoundaryCharts.lean \
  -o ../../research/outer_boundary_identification/OuterFaceBoundaryCharts.olean
lake env lean --root=../../research/outer_boundary_identification/evidence \
  ../../research/outer_boundary_identification/evidence/AxiomAudit.lean
lake env lean --root=../../research/outer_boundary_identification/charts_evidence \
  ../../research/outer_boundary_identification/charts_evidence/AxiomAudit.lean
```

When integrating later, map all research imports coherently to canonical
modules in one import-only migration, with the proof bodies unchanged.
