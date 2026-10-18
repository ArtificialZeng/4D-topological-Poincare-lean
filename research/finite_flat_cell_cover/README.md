# Concrete finite disjoint flat-cell covers: actual existence proved

Four new modules have been built on Lean 4.35.0-rc3:

1. `FiniteFlatCellCover.lean`: compact traces in a finite disjoint open cover,
   genuine inward shrinking of full Euclidean charts, and a second supported
   avoidance clearing newly created boundaries while fixing the compact set.
2. `EuclideanCubeCharts.lean`: a continuous linear equivalence is normalized on
   unit spheres and radially extended to an actual norm-preserving homeomorphism.
   For Euclidean four-space and sup-norm coordinate space this constructs whole-
   space cube charts whose unit open ball, closed ball, and sphere map exactly to
   the corresponding coordinate cube and boundary. No cube-recognition input is
   postulated.
3. `CubicalGrid.lean`: the actual integer-coordinate hyperplane skeleton is closed
   and nowhere dense; its complement is exactly the union of the pairwise
   disjoint actual open coordinate cubes. Floor arithmetic proves the cover and
   disjointness; tuples of irrational coordinates prove density of the complement.
4. `CubicalFlatCellCover.lean`: a first actual supported avoidance moves the
   concrete skeleton off A. Compactness selects finitely many of the constructed
   open cells, and inward refinement plus a second actual supported avoidance
   produces truly disjoint closed cells with boundaries avoiding A.

## Actual top theorem

`exists_finite_disjoint_flat_cell_cover_sphere4 hA hflat hC hCA q` requires:

- A is sigma-compact in the standard S4;
- A has the explicit `HasFlatCellNeighborhoods` condition;
- C is compact and C⊆A;
- q is any actual point of S4 (used to parameterize its punctured complement).

It constructs a finite family of actual full charts η_i:R4→S4 with:

- every η_i is an open embedding;
- their open unit-ball images cover C;
- their **closed** unit-ball images are pairwise disjoint;
- their unit-sphere images are disjoint from all of A.

No disjoint-cell-cover existence statement or final Baire conclusion is a field
or hypothesis. The countable cube partition and both avoidance moves are built
from previously proved constructions.

The more local theorem
`exists_finite_disjoint_flat_cell_cover_inside_chart` requires an actual cube-
coordinate chart containing C; its complement need not be nowhere dense. It
constructs all final closed cells inside the given chart image. The first
avoidance is supported in that image, which preserves its containment of C.
A separate variant uses a chart with nowhere-dense complement, and the S4
corollary constructs that punctured-sphere chart explicitly.

## Why two avoidance moves are needed

Moving the original grid skeleton off A puts C strictly inside open cubes.
Inward shrinking then makes the closed cubes disjoint, but the new boundaries
need not still avoid a nonclosed A. Each second avoidance is supported inside
its original open cube minus C. Thus it fixes C pointwise, clears the new
boundary off A, and keeps the new closed cell inside that original open cube.

## Exact remaining quantitative gap

This theorem does **not** yet give arbitrarily small cell diameter or containment
in an arbitrary prescribed open U containing C. The existing grid is the unit
coordinate grid, and the first avoidance is used without a chosen smallness
budget in this existence theorem. To reach Freedman's tiny-cell use one must
still implement mesh scaling, compact/uniform control of the chart on the
relevant bounded region, a small first perturbation, and then retain only cells
meeting C. The output cells' containment inside their original open cells makes
these controls compatible with the already proved inward/second-avoidance step.

Do not replace this missing quantitative step with the older arbitrary disjoint
open-region cover: those regions are not claimed to be actual flat cells.
This result does not prove full Lemma 9.2, sphere-shrinking Theorem 9.1, or the
original Poincare benchmark.

## Verification

The four-module build exits 0 with no warnings. All 33 public definitions and
theorems have transitive `#print axioms` lists contained in `propext`,
`Classical.choice`, `Quot.sound`; no source uses `sorry` or a new axiom. See
`build.log`, `AxiomAudit.lean`, `axioms.log`, and `verification.json`.
Previously completed modules and aggregate files were not edited.
