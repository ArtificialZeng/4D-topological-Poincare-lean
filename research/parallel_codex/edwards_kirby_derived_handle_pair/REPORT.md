# Actual four-dimensional index-two derived-cell pair

This is an author proof-production handoff for independent review. It is not an
independent acceptance, a canonical promotion, or a resolution of the original
Poincare problem. Root's later task steering prioritized the middle index and
authorized a topological pair map rather than requiring the rational formula to
be piecewise affine.

## Exact supplied conclusion

`exists_indexTwo_derived_pair` in `IndexTwoDerivedPair.lean` takes only an actual
finite geometric simplicial complex `K`,
`hK : IsCombinatorialManifoldWithBoundary 4 K`, an actual face `hs : s ∈ K.faces`,
its genuine interior condition `s ∉ (boundaryComplex 4 K).faces`, and
`s.card = 3`. It is stated for any finite-dimensional real normed ambient space,
and in particular applies to the original `EuclideanSpace ℝ (Fin 4)`.

It constructs

```
H : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
     closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
       (derivedNeighborhoodCell K s).space
```

and proves both pointwise membership equivalence and the exact image equality
for the entire first-factor sphere times the entire second disk. The image is
the original

```
lowerTrace K s = (derivedNeighborhoodCell K s).space ∩
  ⋃ t : Finset E, ⋃ (_ : t.Nonempty ∧ t ⊂ s),
    (derivedNeighborhoodCell K t).space.
```

No pair homeomorphism, collar, unknotting, extension, desired deformation, or
ambient Schoenflies assertion is an input. The real closed cell and its full
attaching subset are preserved. `lowerTrace_eq_preceding_filtration` proves that
the same trace is the intersection with all original lower-cardinality cells,
so the displayed proper-face formulation is tied to the actual filtration.

## Construction and mathematical checks

Put `L = barycentricSubdivision K` and `v = s.centroid ℝ id`. The original cell
is the actual dual cell of `{v}` in `L`. `centroid_link_eq_actualLowerUpperJoin`
proves equality of geometric complexes: the actual link of `v` in `L` is the
internal join of `barycentricSubdivision (simplexBoundary s …)` and
`upperLink K s`. This follows by splitting each original face flag strictly
below and strictly above `s`; the inverse inserts `s`. No join decomposition is
assumed.

`lowerCone` and `upperCone` are the actual cones at the same original point `v`
on those two pieces. `ConeSplitGeometry.lean` proves that they are subcomplexes
of that same `L`, their vertex sets intersect exactly at `v`, every relevant
face is covered by their vertex sets, its two vertex filters are genuine cone
faces, and unions of a lower-cone face and an upper-cone face are actual faces
of `L`. `lowerFactor` and `upperFactor` are their actual dual-vertex cells.

The coordinate functions are the finite-complex barycentric coordinates of `L`.
`mem_dualVertex_iff_dominates` proves that membership in a dual-vertex cell is
exactly the condition that the center coordinate dominates all coordinates.
`mem_dualVertex_base_iff_tie` recognizes its entire actual conical base by a tie
with another coordinate. `mem_lowerTrace_iff_lower_tie` specializes this to a
tie with the centroid of a proper nonempty original face of `s`.

For actual factor points `y,z`, let `a` and `b` be their positive central
coordinates. The constructed map is the actual ambient-space expression

```
(a + b - a*b)⁻¹ • (b • y + a • z - (a*b) • v).
```

`DualCellRecombination.lean` proves denominator positivity, the complete
coordinate formula, and actual dual-cell membership under separated supports.
`ActualDualProduct.lean` supplies all those geometric inputs from the actual
cones. For a point `x` of the original cell, the two projections are normalized
barycentric moments in those cones. Their masses are positive, both projections
land in the actual dual factors, and their masses satisfy `m + n = 1 + c`, where
`c` is the original central coordinate.

`DualProductInverses.lean` proves both inverse identities, including literal
recombination back to the original `x`. `actualProductHomeomorph` is consequently
a constructed homeomorphism from the two actual dual factors onto the original
cell. It holds for every finite geometric `K` and face `s`; this product
construction needs no manifold recognition hypothesis. Forward continuity comes
from the finite barycentric coordinate functions and the proved nonzero
denominator. The factors are compact finite polyhedra and the cell is Hausdorff,
so a continuous bijection is a homeomorphism. Inverse continuity is not an input.

On each lower coordinate, recombination multiplies the coordinate by the same
positive scalar `b/(a+b-ab)`. Thus the lower-center tie condition is preserved
in both directions. `actual_recombine_mem_lowerTrace_iff` proves that the
original entire attaching trace is exactly the image of the entire lower-factor
base times the entire upper factor.

For an interior triangle of a combinatorial four-manifold with boundary, both
actual link pieces are PL one-spheres: the lower one is the subdivision of the
actual triangle boundary, and the upper one comes from the actual interior-face
link theorem. Their cones and actual dual factors are genuine PL two-balls by
the generic finite-complex ball/link results. The full boundary of the lower
factor is proved to be its actual upper-link base. Its standard simplex
parametrization therefore marks the whole boundary correctly. The existing
simplex-to-round-ball homeomorphism then gives the displayed round-disk result,
including its whole sphere image. No four-dimensional PL Schoenflies theorem
enters this route.

## Nonvacuity in the original four-space

`NonemptyIndexTwoExample.lean` proves the existence of an actual finite
four-simplex in `FourSpace` from a five-point affine basis, constructs its actual
first subdivision, and chooses the three-vertex flag made of the centroid of a
singleton, a containing edge, and the full simplex. This is an actual interior
triangle because it contains the original full simplex's interior barycenter.
The finite four-dimensional manifold-with-boundary condition and the interior
face condition are proved. `exists_actual_indexTwo_example` applies the actual
pair producer and gives the full attaching-image equality for that example.
The fixture uses classical choice of an affine basis; it does not purport to
name rational coordinates or to assume a desired pair map.

The older maximal-cell library theorem assumes a boundaryless ambient manifold;
using it directly for a nonempty finite full-dimensional complex in the original
R4 would miss the needed nonvacuity check. The new
`exists_maximal_interior_pair` instead permits an ambient boundary and constructs
the actual maximal-cell pair from its interior cone base.

## Reference-source issue and provenance

The reference `DerivedNeighborhoodRetraction.lean` does not compile completely
under the official toolchain: its unrelated fundamental-group theorem at line
677 fails on a quotient cast. The actual diagnostic is retained in
`dependency-DerivedNeighborhoodRetraction.log`. That failed module and its object
are not imported anywhere in this contribution.

`BarycentricCoordinates.lean` copies only the needed coordinate/mass/projection
body at reference lines 17–319, in this task namespace, with the original license
attribution. Its bodies are byte-for-byte equal to that source range after
trimming outer whitespace; only imports, namespace placement, and the explanatory
header change. `COORDINATE_PROVENANCE.json` records the source hash and exact
range. This complete local module is freshly compiled and all its compiled
declarations are included in the axiom audit.

Six actual reference prerequisites have source but no accepted native object:
`DerivedNeighborhoodCells`, `BallInterior`, `BallRegularClosed`,
`ConePairExtension`, `BallStarring`, and `ConeSphereBoundary`. They are freshly
compiled in the isolated gate as read-only reference inputs. All 5,368 remaining
native source/object pairs exactly match the root-accepted canonical750
`integration-relative-foundations` source/cache evidence. There is no prior
research-object reuse and no fallback to this task's development objects.

## Gates and limits

The terminal gate is `verify_fresh.py`, with actual compiler logs, all-owned
declaration enumeration, exact actual loader paths, source/cache-family hashes,
and before/after equality in `evidence/`. It starts with an empty object directory
and compiles all fourteen task sources plus the six uncached reference sources.
All public, private, and generated compiled constants are checked using
`Lean.collectAxioms`; own axioms, unsafe/partial declarations and `implemented_by`
are rejected. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.
The gate is an author verification. Independent mathematical acceptance is still
required.

The stronger all-index PL predicate `ActualFourDimensionalHandlePair` is a
recorded goal, not a theorem proved or an input assumed by this contribution.
The generic product and trace bridge is supplied, but standard disk recognition
and transport are closed here specifically for index two. The other indices'
full four-dimensional standard pair theorems remain outside this handoff.
The thickened ambient embedding of Edwards–Kirby property (4), the open-star
expanded chart proposal, collar extensions, global finite fragmentation,
global E–K/Lees/S2 and the original Poincare theorem remain unproved here.
No canonical file, reference source, prior evidence, or top-level project state
is modified by this handoff. No default Lake build or publication is claimed.

Final author gate result: all 20 whole sources compiled with zero diagnostics.
The all-owned census is 227 constants (174 task, 53 newly compiled reference),
167 public and 60 internal/generated, with zero private names present. All were
checked; the only collected axioms are the standard three. The actual loader
has 5,388 modules: 20 fresh and 5,368 exactly accepted native reuses. All 57,097
tracked source/cache/control hashes are identical before and after. The
verification SHA-256 is `1117c947328e1d483e65e4c23004aac88139066b849c6ae401e971df1a0eff69`.
