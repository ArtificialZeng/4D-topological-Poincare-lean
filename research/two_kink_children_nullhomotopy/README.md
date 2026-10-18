# Whole parent-inclusion nullhomotopy after two actual child attachments

This batch is new research code built against canonical267 on official Lean 4.35.0.
It does not edit canonical, reference, synced `sources/`, or previously frozen research proofs.

## Exact statements

* `Poincare4D.PinchedIntervalNullity.nullhomotopic_of_two_circle_nullhomotopic`:
  a continuous map from the actual two-pair interval quotient is nullhomotopic
  when its composites with the two actual pinched-circle maps are nullhomotopic.
  The target is an arbitrary topological space.
* `Poincare4D.TwoKinkActualChildren.attached_canonicalCircle_nullhomotopic`:
  the actual two-child parent inclusion nullhomotopes either positively oriented
  canonical core circle. The inputs are only the two actual sign functions and
  the circle index. It uses the already constructed actual child disk filling
  and actual positive free homotopy from tube center to canonical core circle.
* `Poincare4D.TwoKinkActualChildren.parentInclusion_nullhomotopic`:
  the entire actual parent inclusion into the actual simultaneous two-child
  attachment is nullhomotopic, for every parent and child sign choice.

## Constructed proof

The source axis interval is split into its left circle segment, closed middle
bridge, and right circle segment. Each circle nullhomotopy supplies a path
homotopy relative to both endpoints, using the reference theorem
`DifferentialGeometry.Topology.pathToCircle_nullhomotopic_iff` from
`Topology/Homotopy/FreeLoopNullhomotopy.lean`.
The circle paths contract while the middle bridge stays fixed. The two joins
agree for every time; `Continuous.if_le` proves continuity before descending.
At every time the actual two identified source pairs have equal images, so the
homotopy descends through the literal interval setoid. Joint continuity uses
the actual product quotient map, not separate continuity. Its final map factors
through the closed bridge `[-1/2,1/2]`, whose convex contraction proves nullity.

For the actual parent map, the canonical parent-to-pinched-interval homotopy
equivalence is used with its exact inverse-circle factorization. The two child
disks supply the two nullities, and the homotopy equivalence's actual left-inverse
homotopy returns the nullhomotopy to the entire parent block.

This does not infer map nullity from a vanishing fundamental-group map. It does
not assume the new attachment is simply connected, a CW space, or contractible.
It does not assert any of those properties, a new target fundamental-group rank,
zero framing, infinite Casson-handle standardness, or completion of Poincare 4D.

## Reproduction

`python3 research/two_kink_children_nullhomotopy/verify.py`

The verifier recompiles both whole sources into fresh `evidence/objects`, queries
all three public declarations, checks forbidden proof tokens after stripping
comments, and checks before/after source, transitive dependency and configuration
hashes. Its exact commands, toolchain, logs and results are in `evidence/`.
`source-freeze.json` is the author freeze manifest.
