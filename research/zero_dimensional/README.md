# Small disjoint regions

`Poincare4D.CellNeighborhoodBasis` gives a precise compact-trace Euclidean
cell-basis input and proves that it separates points by clopen subsets.

For any compact totally disconnected subset of a metric space, the module
constructs a finite pairwise disjoint open cover with arbitrarily small
diameters, closures inside a prescribed open neighborhood, and compact obstacle
traces. The regions are built from a finite clopen partition and strict
distance-to-compact-set comparisons. They are **not** asserted to be cells.

The proof explicitly bounds each region inside a small ball. In the downstream
compact ambient space, the diameter bound is used together with boundedness,
not as a stand-alone bound on an arbitrary unbounded set.

The whole-obstacle compact-trace cell basis is stronger than general
sigma-compact tameness. `FlatCellBasis` and `FlatAvoidance` instead derive this
basis separately on compact pieces. Build output is in `build.log`, and the
unified axiom audit includes the two declarations in `AxiomAudit.lean`.
