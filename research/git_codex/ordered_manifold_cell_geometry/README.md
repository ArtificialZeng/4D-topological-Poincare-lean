# Actual ordered cells in the original manifold

`OrderedManifoldCells` defines the exact original stages
A_m = D ∪ c''(⋃t∈previousFaces S L order m, cell R t).
It proves compactness of the finite previous-cell image, closedness after
adjoining the original closed D, exact successor/initial/final formulas,
monotonicity and final coverage. Canonical finite-cell compactness is reused;
no combinatorial-manifold premise is needed for these point-set results.

`OrderedManifoldCellOverlap` imports DeepSeek DS053 (95a01ee5), applying its
literal original-cell intersection theorem with empty Euclidean old domain.
The original manifold D is retained separately. Chart image intersection is
proved with c.injOn applied only at points of its actual source, both source
memberships proved from the selected-cell source containment. New image-cell
and D disjointness removes exactly that additional intersection. The output
is A_i ∩ c''cell_i = c''lowerTrace_i, plus inclusion of the whole trace in A_i.
No globally injective chart or closed-image-of-closed-set claim is assumed.

Mathematical source: the existing canonical OrderedCellProtection,
FiniteCellSelection and DerivedHandlePair statements, and their DS053 exact
ordered intersection connection. Consumer: actual finite Lashof relative
handle comparison on the original manifold (Aarhus 1970, pp.312–313).

The complete API requires only the original finite R, face inclusions,
ordered finite enumeration, actual chart, whole selected cells in its source,
closed original D and disjointness of each newly added image-cell from D.
TopologicalSpace M suffices for intersection, with T2Space M for closedness.
No desired comparison/intersection certificate is taken as an input.

Official Lean4.35.0, two accepted modules and 13 axiom queries, zero warnings,
only propext/Classical.choice/Quot.sound. author-verification.json identifies
exact accepted current-source receipts. The first overlap attempt failed
only because section hypotheses needed explicit `include`; it is retained
as development history and explicitly excluded from proof acceptance.
This scope implements geometry, not the finite comparison induction,
exhaustion, S2/smoothing, DET or final Poincare proof.
