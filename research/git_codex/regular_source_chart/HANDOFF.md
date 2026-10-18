# Actual point comparison on a general source manifold

Terminal: `LashofActualSourcePointEquivalence.actual_point_differential_homotopy_equivalence`.
For a finite-dimensional real inner-product model E, a metrizable E-charted
source M, any E-charted target Q, and **any actual point p : M**, the original
regular-to-formal germ differential has an actual two-sided simplicial
homotopy inverse. M, Q and E use the same universe in this consumer.

No global chart, regular realization, inverse map, Kan property or homotopy
equivalence is an input. The chart is centered at p by translating its ordinary
coordinate chart. Its regular and formal pullbacks are actual SSet isomorphisms;
the differential square is proved using true source agreement. The prior
Euclidean-source/general-target point equivalence and DeepSeek DS030's actual
homotopy conjugation then supply both inverse homotopies.

Authorship: root RegularSourceChart/PointSourceChart/final assembly;
supported_avoidance FormalSourceChart and the differential square;
DeepSeek DS030 categorical transport (proof commit `ed8ed4ef`, exact source
retained under inputs and identified in DS030-PROVENANCE.json).

Official Lean 4.35 success receipts: RegularSourceChart-002,
PointSourceChart-004, SSetIsoHomotopyTransport-001,
ActualSourcePointEquivalence-001 under build/. Terminal transitive axioms are
only propext, Classical.choice, Quot.sound. All preceding failed development
receipts remain on disk; they are not acceptance evidence.

This closes general point comparison only. Whole spatial cells, relative
boundary traces, global S2/smoothing, arbitrary Casson standardness, DET and the
full four-dimensional topological Poincare theorem remain open formalization
obligations. The original theorem is established mathematics, not an open conjecture.
