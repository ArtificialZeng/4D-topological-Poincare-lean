# Actual relative finite sphere shrinking

`formal435/Poincare4D/RelativeFiniteShrinking.lean` adds three fully proved declarations without changing any earlier module or aggregate.

The main API is `Poincare4D.AdmissibleDiagram.exists_relative_finite_right_shrinking`. Its inputs are an actual admissible diagram on the standard four-sphere, a closed base set `C` disjoint from both singular-value sets, an open relation neighborhood containing the old relation, and a positive diameter tolerance. It returns an actual new admissible diagram with, in order:

1. the source base map exactly unchanged;
2. the new relation inside the prescribed neighborhood;
3. every right relation fiber of diameter strictly less than the tolerance;
4. `C` disjoint from both new singular-value sets;
5. target base-map agreement over the complete old preimage of `C`;
6. equality of the complete new and old preimages of `C`;
7. exact pointwise equivalence of new and old relation membership whenever the old source base value is in `C`.

## Constructed cell cover

`exists_shrinking_cell_cover_avoiding_closed` repeats the actual cell selection using the previously derived fiber-rectangle neighborhoods intersected with `Cᶜ`. This is an open cover of the compact positive-scale large left-only singular set: the set lies in the singular union, which misses `C`. The proved finite flat-cell refinement therefore produces closed cells disjoint from `C`, with all the old boundary, regularity, disjointness, and fiber-rectangle properties. No finite cover is assumed. `C` need not avoid the closure of the singular union.

## Actual finite induction

`exists_clear_finite_disjoint_cells_relative` performs actual `automaticSingleCell` replacements in that family. The generic induction accepts the displayed geometric family as a parameter; the public relative shrinking theorem constructs that family itself. Protected complete preimages preserve remaining cells' regularity and rectangles exactly as in the ordinary finite theorem. It additionally composes protection on `C`:

- complete preimage equality transports membership to the intermediate protected preimage before composing map agreement;
- relation equivalence composes using each step's unchanged source base map and the fact that the cell misses `C`.

The half-scale large-fiber test then gives the strict global diameter bound. Finally, complete protected-fiber preservation gives equality of the singular-value traces on `C`; with unchanged source base map, this proves that `C` remains regular. This conclusion is derived rather than added as an induction oracle.

## Verification and scope

Lean 4.35.0-rc3 built the new module on the first attempt with 3435 jobs, exit code 0, and no warnings. `build.json`/`build.log` record a repeated cached build of the same frozen source. `AxiomAudit.lean`, `axioms.json`, and `axioms.log` check all three new declarations: only `propext`, `Classical.choice`, and `Quot.sound` occur. Source and direct dependency hashes were checked unchanged throughout verification.

This is a relative finite shrinking theorem for actual diagrams whose source, target, and base are already the standard four-sphere. The inherited flat-cell-neighborhood condition remains the project's explicit chart predicate; this module establishes no equivalence with a broader literature definition of tameness and does not by itself prove the original topological four-dimensional Poincare benchmark.
