# Actual cellular fibers of near-homeomorphisms

`NearHomeomorphismFibers.lean` proves, for a compact metric source and a metric
Euclidean n-manifold target, that every fiber of a continuous surjective
near-homeomorphism is `isCellular n` in the existing reference-library sense:
a nested intersection of actual embedded closed n-cells.

The neighborhood proof is constructive in the classical Lean sense. For an
arbitrary open neighborhood U of the full fiber, the complement of
`f '' Uᶜ` is an actual open target neighborhood V of its value. A genuine
closed target cell is chosen inside V. Two positive metric margins keep the
image of the full original fiber in the interior of that cell and its entire
homeomorphic pullback inside U. An actual sufficiently close homeomorphism
pulls back the cell. The existing proved cell-neighborhood criterion then
constructs the nested cell sequence.

The final corollary actually calls `nearHomeomorphism_of_flat_singularValues`:
for a continuous surjection between standard S4s with the project's explicit
flat singular-value neighborhoods and nowhere-dense singular values, every
fiber is cellular. It assumes no individual fiber cellularity.

Cellularity is not identified with `ContractibleSpace`; intersections of cells
require separate care for claims about ordinary homotopy. No claim about an
unknown four-manifold being a sphere is made here.

Lean 4.35.0-rc3 build and all three public axiom queries succeeded with no
warnings. Only `propext`, `Classical.choice`, and `Quot.sound` occur. The exact
source hash is recorded in `build.json` and `axioms.json`; the actual command
outputs are in `build.log` and `axioms.log`. An independent source-level review by the infinite-shrinking author checked
the arbitrary-open-neighborhood quantifier, whole-fiber containment, pulled
closed-carrier inclusion, dimensions, and source/target scope. It found no
blocking issue on source SHA-256
`12bd351a89492d7728d2670a6f17a59a0797eba885099d34f1f9546bd47fe224`.
