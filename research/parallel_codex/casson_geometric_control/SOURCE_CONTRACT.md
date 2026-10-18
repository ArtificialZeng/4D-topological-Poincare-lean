# Geometric-control end identification and ambient extension

Primary source: Freedman, *The topology of four-dimensional manifolds* (1982), printed pp.394–397, especially the last paragraph of the proof of Theorem 5.1 on p.397. The local primary text is `research/sources/freedman1982.txt`, lines 1535–1735. The theorem constructs shrinking disjoint ball neighborhoods by mitosis and engulfing, identifies their limit with End(Q), and extends a complement comparison to the S–B compactification.

The three complete sources here establish the limit and ambient-extension part under explicit geometric inputs. They do not construct those inputs.

1. `ShrinkingEnds` uses the genuine subspace topology of the product of finite levels. Closedness of the compatibility equations makes the branch space compact. Nested nonempty compact regions have nonempty branch intersection; diameter control gives uniqueness. Disjointness gives injectivity and makes the uniquely selected labels of every limit point compatible. The resulting bijection is continuous and hence a homeomorphism. There is no recognition map hidden in the region structure.
2. `ControlledEndExtension` starts with an actual homeomorphism between the complements of two limit sets and exact level/label membership compatibility. It constructs a bijective extension, not an assumed extension. Source regions strictly nested in parent interiors give ambient neighborhoods. Target diameter control proves continuity at each end from ALL surrounding points, including points in the complement. Closedness of the limit set gives continuity away from it. Compactness of the source then gives inverse continuity. Exact formulas preserve the original complement map and the same infinite-branch correspondence.
3. `ActualTreeEnds` applies these statements to the existing canonical `FiniteBranchingPlumbingTower.LevelTree` and its actual incidence equivalences, without restricting to linear trees. When every vertex has a positive number of children, recursive choice of its actual first child constructs an infinite end. The cylinder formula and the extension theorem use this exact tree type. No claim identifies the older chosen raw attachment tubes with the corrected framed model.

The extra source strict-nesting hypothesis is sufficient to supply ambient continuity, which does not follow merely from continuity restricted to the limit set. It must be produced by the eventual geometric construction.

## Crucial remaining target distinction

The Whitehead-type intersections in the original standard handle H need not be singletons or have diameters tending to zero. Therefore the two-metric-scheme extension is NOT directly a proof of the paper's extension to K_Q. The target is the quotient that collapses each intersection component. Its quotient topology and end-neighborhood control must be derived from the actual decomposition, or an appropriate metric/shrinking presentation of that quotient must be proved. The next implementation in `casson_decomposition_ends` attacks this precise missing step. We do not assume shrinking of the original Whitehead continua.

Still required for the original problem: the actual defining sequence and geometric-control producer from the finite tower, the compatible finite-stage complement comparison, the S–B/design construction and its shrinking theorems, arbitrary Casson-handle standardness, DET, the proper h-cobordism product theorem, and smoothing. These three sources discharge none of those entire deep nodes.

The implementation is general topology and potentially reusable upstream; upstream suitability/acceptance has not been asserted.
