# Actual cubical grid incoming overlap and cell coordinates

AUTHOR_VERIFIED_PENDING_PEER. Official4.35.0 fresh2/all67 PASS, zero diagnostics,
standard three axioms and strict safety. No Git/model/Claude operation. Both
new source bodies are frozen. This is actual finite parameter geometry, not
full CX101 or regular-family gluing.

## Exact source order and main APIs

1. CubicalGridIncoming.lean (233 lines), SHA
   28e90b401e94829cc6f69ef7f8217a452956ef5f3fe14eedf498a17747b26b47.
2. GridCellParameterization.lean (149 lines), SHA
   4d8ba1ad127cf7f72892ec528ba00e0a1f488944e5d43db39b889dbf0f003703.

Namespace `LashofCubicalGrid`; the sole Contract identity is the accepted
flat `LashofHandleContract`. No new Cube/front definition and no canonical
qualified duplicate are loaded.

### Actual finite ordering and cells

`GridIndex k N := Fin(k+1)→Fin N`, with the actual finite-type instances.
`timeFirst k : (Cube k×I)≃ₜCube(k+1)` is literally Fin.cons time spatial;
its inverse is (Fin.tail,coordinate0). Therefore time is compared first,
then the original spatial Fin k coordinates in order.

`Earlier b a` is an existential first differing coordinate j: all earlier
coordinates equal, and b_j<a_j. It is proved irreflexive/transitive, and
`earlier_or_eq_or_reverse` gives the actual comparison for every two indices,
using the minimum finite disagreement set. There is no imported unknown
shelling or assumed previous-cell relation.

`cell a` is the entire CLOSED rectangular cell, in the original unit cube:

    ∀i, a_i ≤ N*x_i ≤ a_i+1.

Every cell is closed and compact. `cellIndex hN x` is an actual index for
EVERY point x, using min(floor(N*x_i),N−1). Its membership proof includes the
coordinate value1, for which the final index is N−1. `iUnion_cell_eq_univ`
proves the whole finite family covers the entire cube; coverage is not input.

### Exact whole incoming intersection

For N>0 (equivalently N≥1), `cell_inter_previous_eq_incoming hN a` proves:

    cell a ∩ (originalFront k ∪ earlierUnion a) = incomingFacets a,

where originalFront={x|x_0=0}, earlierUnion is the actual union of ALL cells
with Earlier b a, and incomingFacets is

    {x∈cell a | N*x_0=a_0
       or ∃i:Fin k, 0<a_(i.succ) and N*x_(i.succ)=a_(i.succ)}.

Forward: for an actual earlier cell b take its first differing j. The two
closed-cell inequalities give a_j≤N*x_j≤b_j+1≤a_j, hence the exact lower-face
equation and a_j>0. If j=0 this is the bottom time facet, otherwise the actual
corresponding spatial lower facet. Original-front membership separately
forces a_0=0. All higher-codimension/diagonal intersections are included.

Reverse: every positive-index lower facet has an ACTUAL adjacent predecessor
`previousIndex` obtained by updating just that coordinate to a_j−1. It is
proved earlier and its entire cell contains the given face point. The
zero-index bottom facet lies on the original front, since N>0. No compatible
cover, face equality or desired intersection is an input.

`parameterCell_inter_previous` transports the complete equation to the
original recorded Cube k×I parameter coordinates and the exact original
`Set.range(front k)`.

### Actual whole-cell parameterization

`cellChart hN a : Cube(k+1)≃ₜcell a` is the actual affine homeomorphism with
coordinates (a_i+u_i)/N. Its inverse is N*x_i−a_i, with all original interval
membership, both inverse equations and both continuities proved.

`cellChart_coordinate` gives N*chart(u)_i=a_i+u_i. Thus
`cellChart_incoming_iff` proves the original processed set has exact preimage

    u_0=0 or ∃i:Fin k, 0<a_(i.succ) and u_(i.succ)=0.

`parameterization hN a : C(Cube k×I,Cube k×I)` uses the actual timeFirst,
cellChart and inverse timeFirst. `injective_parameterization` and
`range_parameterization` prove it is injective with range EXACTLY
parameterCell a. `parameterization_incoming_iff` gives the full literal
preimage equation:

    parameterization(z) ∈ original front ∪ all earlier parameter cells
      ↔ z.time=0 or ∃i, a_(i.succ)>0 and z.spatial_i=0.

This directly interfaces with the already constructed front-to-lower-face
pair map: take J=univ.filter(fun i=>0<a_(i.succ)). Composing that map BEFORE
this parameterization parametrizes the actual whole cell with its entire
incoming overlap as the front. No global-manifold triangulation or assumed
abstract cell/pair chart is used. This source does not import the separate
incoming-face package, so no unaccepted new dependency is hidden here.

## Boundary cases

All theorems are for every k and N>0. For k=0 the spatial existential is empty
and the proof genuinely uses only the time facet. For N=1 the finite index
has only zero coordinates, no earlier index exists, and the actual unique
cell is the whole cube. The floor/clamped cover and all affine formulas use
these cases without a width/dimension-positivity workaround. The only
excluded mesh is N=0, outside the specified N≥1 scope.

## Mechanical evidence and reused dependencies

`verify.py` creates an empty evidence/objects and compiles both whole final
sources in order. Both exits0, logs empty. Native collectAxioms scans ALL67
owned constants, not only28public:42 in CubicalGridIncoming and25 in
GridCellParameterization, with private/generated fields included. All are
safe/nonpartial, no own axiom or implemented_by, only propext,
Classical.choice and Quot.sound transitively.

Actual loader5899 = two fresh targets plus5897 unchanged prior modules.
All target paths are the exact new objects, never development/author fallback.
23201 scoped source/tool/config/old object and present companion hashes are
identical before/after. The old closure is reused read-only, not rebuilt or
re-reviewed. Exact original flat Contract source and selected accepted peer
object hashes are recorded in evidence/verification.json. Native/reference
cache is otherwise reused as prior scope; this does not upgrade that old
acceptance chain.

No provisional normalized sample, CX001 extension, local factorization or
new compression is imported. Flat Contract's unproved Input definitions
are not invoked as theorems. Full global CX101, compatible regular-family
finite pasting, subordinate-grid choice to the actual factorization cover,
and final original-coordinate extension remain downstream consumers.

Formal environment is evidence/environment.json. All actual module paths,
complete owned census, zero source logs and before/after hashes are under
evidence/. Independent nonauthor/root acceptance is still required.
