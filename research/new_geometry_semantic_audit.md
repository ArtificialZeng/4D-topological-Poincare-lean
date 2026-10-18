# Semantic audit of the new local geometry and avoidance chain

Audit date: 2026-10-16. This is a source-contract and mathematical-logic audit,
not a new compilation certificate and not an audit of a completed Freedman theorem.
The audited source snapshots are recorded at the end. The audit includes root's
cell-cover, rectangle, and cell-selection work; the finite movement construction;
the compact-to-sigma-compact avoidance chain; and the subsequently added
`MutualSeparation.lean` source. Some local movement/flat-boundary code was written
by this auditor earlier, so this should not be described as a wholly independent
referee review of every component.

## Verdict

No blocking semantic defect was found in the stated theorems or their inspected
proof logic. The hypotheses and actual conclusions are internally consistent.
The new top-level flat-neighborhood avoidance theorem has the correct support
quantifier on the moved set, handles nonclosed sigma-compact obstacles by compact
pieces, and does not require their whole trace to be compact.

The precise positive result is a four-dimensional general-position theorem
under the explicit `HasFlatCellNeighborhoods` condition. Identifying that condition
with the particular convention for a “flat n-cell” used in Freedman's printed
Lemma 9.1 remains a mathematical interface to establish. No inspected theorem
proves the sphere-shrinking **Theorem** 9.1, all of local-replacement Lemma 9.2,
or the four-dimensional Poincare benchmark.

The distinction between **Lemma 9.1 (General position)** and **Theorem 9.1
(Approximating sphere maps)** matters: both appear in the source. The former is
the immediate avoidance target. The local source is
`research/sources/freedman1982.pdf`, printed pp. 431–434; its OCR at lines
3114–3144 and 3166–3215 is an index, not a substitute for boundary notation in
that scan. This audit introduces no new literature-priority or novelty claim.

## 1. CellNeighborhoodBasis: exact strength and cover geometry

`HasClopenCellBasis A` asks for arbitrarily small *ambient open* Euclidean
four-cells around each point of A whose **whole A-trace is compact**.
Compactness in a metric ambient space makes that trace ambient closed; its
preimage in A is also open, so the proof of `TotallySeparatedSpace A` is valid.
The ball of radius `dist x y` excludes y with the required strict inequality.

This whole-A condition is genuinely stronger than one should silently assume
for a general nonclosed sigma-compact tame-zero-dimensional set. A countable
dense subset in a sphere chart illustrates the issue: every nonempty open trace
is dense in that open chart and is not ambient closed, hence is not compact.
Such a whole-A compact-trace assumption cannot be inferred solely by decomposing
A into compact sets. The new `FlatAvoidance` route correctly avoids that inference.

`exists_finite_small_disjoint_open_cover` supplies **ambient open regions**, not
flat closed cells. The compact clopen partition pieces C_i are thickened using
strict nearest-piece inequalities and intersected with prescribed small balls.
The regions O_i are pairwise disjoint, contain C_i, have `A ∩ O_i = C_i`, and
have closures inside the requested open U. The strict comparisons between
distance functions prove disjointness correctly. No assertion that O_i is a
cell, that its closure is a cell, or that the closures are pairwise disjoint is
made or justified.

Diameter usage is valid. The cover proof directly bounds every point-pair by
`ε/2`, with a nonnegative bound, so its finite diameter conclusion does not
silently rely on an unbounded set's real-valued diameter convention. Later
`TameAvoidance` converts `diam O_i < ε` back to point-pair bounds using the
explicit global `CompactSpace X` boundedness instance. No step infers a point-pair
bound from a real-valued diameter without boundedness. Empty obstacle/zero-region
cases are handled by empty finite index types and the identity map.

## 2. CellMoves and overlapping chart iteration

The open-cell chart is an open embedding of the entire proper real normed
space, so a compact coordinate support can be chosen around an arbitrary target
center while still lying inside the chart image. This supplies a genuine outer
collar. The construction does not merely assume an ambient homeomorphism exists:
it uses the reference library's proved supported radial compression and its
compact-support extension by identity.

For a compact K inside a chart, the constructed map compresses K into a genuine
open hole of the closure of the nowhere-dense set B. Taking its inverse gives
`Disjoint (H '' B) K`. Compactness of the coordinate preimage follows from the
open embedding and K's containment in its range; it is not inferred from
continuity alone.

The finite chart images may overlap. Each new move clears **all** A-points inside
its own chart. Outside that chart it is identity. Therefore previously achieved
avoidance outside the chart persists, while avoidance inside the chart is
re-established. `avoidance_union_of_local` proves this exact invariant; the finite
chart induction uses it and preserves nowhere density under actual homeomorphisms.
There is no unsupported claim that each individual chart move preserves all
previous points pointwise.

For disjoint ambient regions O_i, the assembly theorem proves more than support
inside their union: the final H agrees with H_i on O_i, and H.symm agrees with
H_i.symm there. The local maps preserve their own regions by injectivity plus
identity on the complement. These equalities justify the uniform ε displacement
bound independently of the number of regions. Pairwise disjointness of the open
regions suffices; pairwise disjoint closures are not needed.

## 3. Compact and sigma-compact avoidance; the U quantifiers

The compact intermediate theorem in `TameAvoidance` assumes **A ⊆ U**.
That theorem can move an arbitrary nowhere-dense B off A because all target
obstacle points lie in the support region. Its density statement is proved using
postcomposition, not asserted as a field. The inverse part of the sup metric is
controlled by uniform continuity of the prescribed inverse on compact X.

The final `FlatAvoidance` theorem instead assumes **B ⊆ U**, where B is the set
being moved. This matches the intended general-position support quantifier.
It does not assume A⊆U, closure(B)⊆U, compactness of B, or local compactness of A.
The proof first avoids A∩U by moving closure(B), then uses preservation of U to
restrict to B and conclude avoidance of all A. A supported homeomorphism fixes
the complement of U and hence preserves U by injectivity; this inference is
explicit and correct even when closure(B) meets the boundary of U.

The compact decomposition is also correct. In a metric space an open U is F_sigma:
the proof complements a countable open intersection for its closed complement.
Intersecting those closed pieces with compact pieces of A gives compact pieces
of A∩U. Each lies in U, and each inherits the cell basis from the flat-neighborhood
input via its own closedness. No whole-A compact-trace property is used.

In the Baire step closure(B) is compact because the entire ambient X is compact,
and it is nowhere dense because B is nowhere dense. Avoidance of each compact
obstacle is open in the complete supported inverse-pair space. Their countable
intersection is dense by Baire. The code takes actual points of this space and
recovers genuine homeomorphisms, with forward and inverse estimates. It does not
replace homeomorphisms by arbitrary uniform limits of forward maps.

## 4. Flat input and flat-cell selection

`HasFlatCellNeighborhoods A` records a complete Euclidean chart φ, a unit closed
ball contained in the requested open neighborhood, an obstacle point in its open
ball, and avoidance of A by its unit sphere. The bridge to compact-trace cells
is exact: for closed C⊆A, the traces on φ(openBall) and φ(closedBall) agree because
the intermediate sphere misses A. The latter trace is compact by intersecting
compact φ(closedBall) with closed C. The `univBall` reparameterization supplies
the full-domain open embedding required by `HasClopenCellBasis`.

No equivalence with every literature convention for a tame/flat cell is proved.
In particular, a statement merely saying “an embedded closed cell” does not
supply the outer collar required by these proofs. A collared flat-cell
parameterization can plausibly bridge this interface, but its construction or
its exact imported theorem still has to be recorded formally.

`FiberRectangles` is a valid compactness/upper-semicontinuity argument. The bad
product points form a compact set; their image in the Hausdorff base product is
closed, yielding a product neighborhood of a regular fiber rectangle. At a
regular s-value, full left projection plus equal-base compatibility forces the
whole rectangle into R. No unjustified local product/trivialization or local
injectivity of r is assumed.

`exists_flat_cell_fiber_rectangle` makes **one** actual closed cell small enough
for the rectangle condition and a prescribed protected-set exclusion. Regularity
of its center a alone does not imply that s is regular over the whole cell.
To use the regular-preimage theorem, the selected cell must separately avoid
`SingularValues s`, for example by choosing the protected closed F to contain
its closure and proving a lies outside F. The admissible-diagram mutual
separation data should supply that exclusion in the intended application;
it has not been encoded as an automatic consequence of `hareg`.

`exists_homeomorph_preimage_of_regular_closed_set` and the lifted two-set variant
are valid continuous-bijection-from-compact arguments over *closed regular base
sets*. They construct inverse continuity and base compatibility. They do not
identify inverse images of base cells containing singular values as cells.

## 5. Closure separation: new work audited and limits

The initial avoidance output is only disjointness, whereas Freedman's admissible
singular parts are *mutually separated*: each misses the closure of the other.
The initial `LocalReplacementSingular` hsep assumption is likewise disjointness;
its set identities are valid but do not alone prove new admissibility.

The subsequently added `MutualSeparation.lean` source addresses a real part of
this gap. Supported inversion is coordinate exchange and an isometry in the
forward/inverse sup metric. Intersecting

`F = {H | Disjoint (H '' closure A) A}`

with its inverse-image under inversion is exactly the condition that A and H(A)
miss one another's closures. Both sets are dense G_delta under the explicit flat,
sigma-compact, nowhere-dense hypotheses, so their Baire intersection is dense.
Its support condition is A⊆V; closure(A) need not lie in V. This is correct and
can accommodate A=Sing(r)\U with V the complement of a closed protected U.

This is not yet all separation required by Lemma 9.2. It does not by itself
maintain the other old/new singular pieces' mutual separation, does not settle
all boundary behavior at U, and does not preserve an exact stretching equation
for a preassigned B' under arbitrary perturbation. One may choose a new image
cell B'=H(B) and use compact margins to preserve required containments, but those
margin and boundary arguments still need proofs.

## 6. Exact next missing geometry before claiming Lemma 9.2

1. **Finite disjoint actual flat closed-cell cover.** The large-fiber compact set
   must be covered by interiors of finitely many disjoint *flat closed cells*
   with the required small rectangle/protected-set conditions. Existing disjoint
   O_i are arbitrary open regions. Existing φ-cells provide a finite cover but
   may overlap. Neither result supplies the specified disjoint flat-cell cover.
2. **Inner and outer cells and stretching.** Construct the inner collared U with
   the required singular-boundary avoidance, a large actual flat B' containing
   B and the relevant singular closures in its interior, and an actual i fixing
   U with `i '' B = B'`. Existing compression into an open hole does not assert
   this exact prescribed cell-image equation or the stable-class compatibility.
3. **Standardness of r^{-1}(B').** Regularity near the boundary gives a candidate
   lifted collared sphere, not a standard interior for free. The ambient sphere,
   regular exterior identification, collar, and generalized Schoenflies must be
   used to construct a full closed-ball parameterization of r^{-1}(B'). The
   regular-preimage theorem applies only to regular base sets and cannot be
   applied to a B' deliberately containing all singular values.
4. **Base-compatible boundary map and its identification.** The target regular
   cell and regular boundaries must be parameterized; i must map the actual
   source/target boundary sets correctly; then the map
   `s^{-1} ∘ i^{-1} ∘ r` must be constructed on those boundary subspaces with its
   base identities. `CellBoundaryExtension` then gives the actual interior J and
   its inverse boundary formula. Its existing wrapper still requires the two
   actual cell parameterizations, the boundary map, and the target-edge
   identification; it does not generate those geometric inputs.
5. **Admissible-diagram preservation and global iteration.** Prove all three new
   singular pieces have the required sigma-compactness, explicit flat input,
   nowhere density, and full mutual separation; preserve the protected relation;
   combine the local cells with actual diameter estimates; and iterate to the
   closed-relation limit. The existing algebraic replacement and singular-set
   identities are proper building blocks, not this entire step.

The new source comments and supporting notes inspected in this audit generally
preserve these boundaries. Some aggregate README/status counts are older than
the added modules; this is documentation staleness, not a proof of the missing
results. Updating them should follow the actual aggregate build and final scope
review. Do not replace the remaining-geometry list by “Lemma 9.2 proved” merely
because every currently conditional module builds.

## Audited source fingerprints

| Source under `formal435/Poincare4D/` | SHA-256 at audit snapshot |
|---|---|
| `CellNeighborhoodBasis.lean` | `78b49e241e4646fe243b3d484b5ee5777bb036066316d6ff01444e0f1b23e735` |
| `FiberRectangles.lean` | `ff4d034ecbf0fafdb88f275c9f4e555f1308e038dcec5c26c29e1d01924c07bc` |
| `FlatCellSelection.lean` | `62af388f110c6aad0c4fc37424eb88c0e89a550887cea2bf22e77c9ca8c797fe` |
| `FlatCellBasis.lean` | `f9cd2c3162e53c5ca0e78b0f4768c43211a3af6b886c5c05474c15d7adde3490` |
| `CellMoves.lean` | `601be402408cb3397f6ca346957bcde3e56cf80dd347e90f529aefaf1e0e59ab` |
| `TameAvoidance.lean` | `a77235d43cd93b71aeffa9eed05c2574709be960d6c2a445c7a7d8af5215741a` |
| `AvoidanceBaire.lean` | `c1e3267fc5605e4ee922ce792b8613ce9684521ac41b493b416fbe6b9098ce5a` |
| `FlatAvoidance.lean` | `668989d8f7ff69f45050983aa92bb04fd9f5596c290e044bd87e31e32d332fc6` |
| `MutualSeparation.lean` | `18bc0a60ddd70c6fc296f76a2d1c21d3aa5a6e647343ee4d8eb8a85f66006897` |
| `CellBoundaryExtension.lean` | `7af6f09f05fcd3ec5d4814230a8543a87a2a0181d9bdd19af487ea29861c9c17` |
