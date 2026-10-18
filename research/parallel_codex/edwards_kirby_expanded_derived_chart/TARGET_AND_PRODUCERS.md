# Actual expanded derived-cell chart: target and producer ledger

This is a new author task. The preceding `edwards_kirby_derived_handle_pair/`
fourteen task sources and six freshly built reference sources are frozen and
read-only. Their non-author review is running elsewhere. No canonical or shared
state write is authorized here. The original Poincare theorem remains unresolved.

## Original finite geometric input

`K : Geometry.SimplicialComplex ℝ FourSpace`, `[Finite K.faces]`,
`hK : IsCombinatorialManifoldWithBoundary 4 K`, an actual face `hs : s ∈ K.faces`,
`hsB : s ∉ (boundaryComplex 4 K).faces`, and `s.card = k + 1`, `k ≤ 4`.
The ambient `FourSpace` is the original `EuclideanSpace ℝ (Fin 4)`.
Write `L = barycentricSubdivision K`, `v = s.centroid ℝ id`,
`A = (derivedNeighborhoodCell K s).space`, and `B = lowerTrace K s`.
Both cone factors and both dual factors are the actual ones already constructed
from the lower and upper flag pieces in the same original `L`.

## Closed-pair target

For every `k = 0,1,2,3,4`, construct

```
H : (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×
     closedBall (0 : EuclideanSpace ℝ (Fin (4-k))) 1) ≃ₜ A
```

with pointwise equivalence and whole-image equality between the entire
`sphere 0 1 × closedBall 0 1` and the actual original `B`. Dimension-zero
spheres are empty; neither endpoint is treated as a positive-dimensional cone.
No desired pair map, collar, ball-extension, or ambient-unknotting input is allowed.
The generic `actualProductHomeomorph` is reused, rather than rewritten.

## Actual open-product target

On any finite actual complex define the positive-center region
`O(L,v) = {x | x ∈ L.space ∧ 0 < barycentricCoordinate L v x}`.
First identify it with the genuine `openStar L v`. Define `O_lower` and `O_upper`
by the same positive-center condition in the actual lower and upper cones.
Construct

```
openProduct : (O_lower × O_upper) ≃ₜ openStar L v
```

whose forward map is the same rational recombination of the original ambient
vectors and whose inverse consists of the two actual normalized barycentric
projections. Prove the exact coordinate identities and inverse identities for
all positive-center points, without the former maximum-coordinate restriction.
Prove that the restriction to the original dual factors is exactly the already
frozen `actualProductHomeomorph`, and preserve the whole original attaching trace.

For each actual cone, produce an unbounded Euclidean parametrization using the
radial quantity `max(other barycentric coordinates) / center coordinate`.
Its unit sublevel is the original dual factor and its unit level is the actual
base. This radial extension is a construction to prove, not a certificate input.
Compose the two factors and the original recombination. Only for the genuine
four-dimensional ambient target use invariance of domain to obtain an ambient
open embedding / `OpenPartialHomeomorph`. No ambient openness in arbitrary `E`
is inferred from combinatorial dimension.

## Protected finite-gluing application target

The immediate accepted consumer is
`EdwardsKirbyFiniteGluing.exists_actual_indexTwo_handle_step` in
`edwards_kirby_finite_gluing/HandleRawEntry.lean`. For index two its inputs include
an actual `c : OpenPartialHomeomorph (Fin 4 → ℝ) X`, closed supcube radius 5
contained in `c.source`, image of that cube in the ORIGINAL open `U`, the entire
attaching side at free supnorm ≤5 mapped into the ORIGINAL fixed-open `V`, and
`domainChartHandle ⁻¹' D ⊆ sourceBoundary2`. The correction core uses free norm
≤1. Thus the original actual `A` must be contained in that core, with the free
coordinate margin needed after reparametrizing. These are geometric conclusions
to produce; they are not to be reintroduced as hypotheses under a new name.

Primary source: Edwards–Kirby (1971), printed pp.71–72, local provided PDF.
The roles of its conditions are kept distinct:

1. `D_i ∩ C_{i+1} ⊆ L ⊆ int(V_i ∩ R^4)` supplies the initial protected part and
   the ORIGINAL fixed neighborhood of the lower attaching locus.
2. `C_{i+1} ⊆ K` supplies coverage of the requested compact set.
3. `closure (K \\ L) ∩ D_i = ∅` supplies closed-set separation. In particular a
   compact handle contained in `closure (K \\ L)` is disjoint from `D_i`.
4. The desired handle embedding separates its entire carrier from
   `D_i ∪ L ∪ (K^k \\ A)` except for the whole attaching trace. The exact
   preceding-filtration trace and equal-index disjointness are existing actual
   producers. Thickened-carrier separation still needs to be proved.

Merely assuming `A ∩ D ⊆ B` does not by itself supply an ambient neighborhood
whose handle interior misses `D`: a closed `D` can approach the attaching locus
from outside `A`. The stronger actual source condition (3), or its derived
compact separation statement for the chosen handle, must be used. Also, an
arbitrary open `V` containing `B` supplies a compact tube, not an automatic
uniform collar in every parametrization.

## Verification contract

Official Lean4.35.0 only, initially empty fresh target object directory for all
new whole sources. Audit all compiled owned constants, including generated and
private names; reject own axioms, unsafe, partial, implemented_by and every
collected axiom except `propext`, `Classical.choice`, `Quot.sound`. Record exact
actual loader paths, all reused source/object hashes and accepted provenance.
The preceding batch is reused read-only and must not be described as freshly
rebuilt unless the recorded gate actually rebuilds it. Freeze new proofs and
evidence before independent review. No property4/global theorem completion is
claimed until the corresponding actual producer is compiled and audited.

## Produced scope before the author fresh gate

Twenty-three new whole sources compile in development without diagnostics.
`exists_all_index_derived_pair` supplies all five round closed pairs.
`openProductHomeomorph` supplies the actual open-star product, with the old
closed product restriction and trace. `extendedFactor` is proved continuous
and bijective, agrees with the actual closed disk parametrization on its unit
ball, and is constructed by the positive-center radial formula. All five actual
factor parameters, including the zero-dimensional endpoints, are supplied.
`exists_all_index_open_chart` applies equal-dimensional invariance of domain.

`exists_protected_expanded_chart` produces actual compact tubes in the ORIGINAL
U and V, and a real radial compression into them. Its same original cell has
free coordinate size at most 1/2. `exists_physical_protected_chart` uses the
uniform consumer's actual frozen `Index`, `E4`, `Source`, `Target`, `attaching`,
`freeSize`, and `sourceBoundary` definitions through a literal first-k split.
It outputs the full radius-five chart conditions, the whole fixed attaching
collar, precise attaching/free-half protected preimage, actual closed-annulus
separation, and same-cell strict-core coverage. No deformation is reimplemented.

The protected old faces may have ANY dimension: they form an actual face set F
with no coface of the new s. An old subcomplex L not containing s, together with
all other cells of index at most k, supplies this condition by down-closure.
The actual open-star flag comparison handles the possibly higher-dimensional
faces of L. If all proper nonempty faces of s belong to F, the whole unbounded
free carrier intersects the actual F carrier exactly in the whole original
lowerTrace. These are compiled producers, rather than separation certificates.

The remaining caller data are the real finite-patch conditions `A ⊆ U`,
`Disjoint A D0`, `lowerTrace ⊆ V`, the actual old F no-coface condition, and
`Dp ⊆ D0 ∪ faceCarrier K F`. Only the ORIGINAL closed D0 is used for the compact
separation tube. The input embeddings' old invariant `Dp ⊆ V` remains an
ordinary original finite-gluing condition; the geometry generator does not
claim to prove it for arbitrary chosen V. Finite selection of the original
patch, these global incidence/neighborhood facts, and finite composition belong
to root's separate tasks. No arbitrary topological four-manifold triangulation,
global deformation theorem, or original Poincare completion is claimed.

The final author gate below will rebuild every actual whole mathematical
source in this closure from empty target objects, including the twenty frozen
preceding sources and the one actual frozen rectangular model source. No old
research objects will be reused. Old native sources/objects will instead be
checked against root-accepted canonical cache evidence and remain read-only.
