# Actual whole-source clean-arc move

The two new proof sources are `ActualArcCassonTransport.lean` (19 public declarations) and `ActualArcWholeMove.lean` (6 public declarations). They consume the unchanged frozen 11-source whole-arc construction and the frozen root-authored straight-arc model and gluing/fiber theorems.

## Actual terminal

`Poincare4D.CoreReembedding.ActualArcWholeMove.exists_actual_clean_whole_arc_move` constructs the actual whole-arc chart by invoking `exists_whole_matched_arc`. The real-linear correction `L` is composed with the original source chart as `reparamSource a₀ L`, whose map is `L.symm ∘ a₀`. This is necessary to identify the actual starting sheet `f₀ ∘ L` exactly.

The geometric inputs are a smooth auxiliary surface in Euclidean four-space, a regular embedded central arc, a transverse actual starting sheet, the actual exit boundary germ and transverse exit derivative, two actual disjoint source charts for the original immersion, singleton full fibers at the arc endpoints, absence of the original immersion on the open central arc, and properness and regularity of the original immersion. There is no supplied whole matching chart, supplied trace containment, supplied ambient clean neighborhood, or supplied final-fiber assertion.

Its output `WholeArcMoveResult` is only a named proposition packaging constructed witnesses. It is never an input assumption. It includes:

- the same actual auxiliary surface and the actual endpoint coordinate formulas;
- large actual endpoint charts `a,b` and a restricted ambient chart `E`;
- derived full preimage control `f ⁻¹' E.target ⊆ a.source ∪ b.source`;
- one pair of positive radii `r,R`, with `4*r<R` and `closedBall 0 R ⊆ a.target ∩ b.target`;
- the entire rectangle `0≤s≤1+r²`, `‖w‖≤4*r` contained in `E.source`;
- an actual compact source support inside the smaller `sourcePatch a R`;
- a jointly smooth whole-source family `G`, initial map exactly `f`, every slice an immersion and proper, and the original map fixed off that compact support;
- the actual formula `G t x = E (move r hr t (a x))` on the entire large starting chart, including points outside the smaller gluing chart;
- the exact final whole-source fiber equivalence: original fibers, or either ordering of one of the two explicitly parameterized new crossing pairs.

The radius order avoids the possible circularity. First choose large endpoint matching neighborhoods. Closedness of the original proper map excludes the images of their closed complement from an open neighborhood of the compact arc. Restrict the ambient chart to this actual neighborhood, and restrict the large endpoint source charts by actual axis membership in that chart. Only afterwards choose the small moving radius. Outside the smaller gluing chart the model is stationary, so its exact formula extends back over the entire large starting chart.

## Bounded verification

`evidence-actual-transport/verification.json`: fresh complete source, empty diagnostics, four selected terminal axiom queries using only `propext`, `Classical.choice`, and `Quot.sound`.

`evidence-actual-whole-move/verification.json`: fresh complete source, empty diagnostics, three selected terminal axiom queries using only those same three axioms.

`source-freeze-actual-transport.json` and `source-freeze-actual-whole-move.json` contain the exact hashes. The previous 11-source freeze and the explicitly tracked direct dependencies remained byte-for-byte unchanged. These are deliberately bounded research checks, not all-public or recursive-header audits.

## Remaining scope

The ambient space in this batch is Euclidean four-space. The separate arbitrary-manifold arc construction is not silently used. The actual source-boundary curve germ remains explicit geometric input; the previous source normalization theorem supplies its relevant coordinate construction.

The terminal controls every original-source fiber and proves the two new pair alternatives non-vacuous by retaining a full coordinate disk in both endpoint targets. It does not yet prove that an arbitrary entire auxiliary disk has no remote sheet entering the moving chart. Transport of that entire disk and its actual boundary-side inequality is the next distinct geometric obligation. No claim of general Freedman Lemma 3.1, framing, or the original Poincaré theorem is made.
