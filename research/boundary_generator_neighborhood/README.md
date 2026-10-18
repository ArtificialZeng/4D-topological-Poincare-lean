# Actual three-dimensional neighborhood of the boundary generator

Frozen source: `formal435/Poincare4D/BoundaryGeneratorNeighborhood.lean`,
SHA-256 `01ba6ed312902ba0590d404e52218f301d328cd173b5bd02b0636302c8fbe10e`.

The neighborhood is the actual union of the ranges of four actual open
embeddings in the existing boundary subspace: the appropriate positive or
negative local flowbox, the outside flowbox, and the two port flowboxes.
Every source is explicitly an open subset of real three-space. Associating
real products and a proved finite-dimensional continuous linear equivalence
identify the models with `EuclideanSpace R (Fin 3)`.

The source charts are lifted along the actual open embeddings. Their actual
ranges cover the neighborhood, giving `chartedSpaceNeighborhood`, a
`ChartedSpace E3` dictionary on its **original subtype topology**. This is a
definition to install with `letI`; it is not a global typeclass instance or
a transported replacement topology.

Both original path interiors are proved to lie in the actual ranges of the
constructed flowboxes. The original path endpoints are handled by the actual
port-center formulas. Factoring the exact original concatenation through
the exact original circle map proves that the entire actual boundary
generator lies in this neighborhood. `circleInNeighborhood` has forward
value exactly that original circle. Its closed-embedding proof comes from
the already proved actual circle injection and compactness/Hausdorffness.

Lean 4.35.0-rc3 actual build: exit zero, 3431 jobs, no warnings. The full
43-query audit includes the public definitions/theorems and the actual chart
index type/constructors; only the three standard Lean axioms occur.
Independent review: `../boundary-generator-neighborhood-semantic-audit.md`.

No assertion identifies this entire neighborhood with a solid torus or
gives it circle homotopy type. Finite product charts with matching central
sections do not by themselves produce one periodic transverse product map.
Smooth chart compatibility, an oriented normal bundle, the return map, and
the required zero-framing comparison are not claimed.
