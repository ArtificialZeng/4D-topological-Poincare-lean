# Half-space collar models (official Lean 4.35.0)

`HalfSpaceProduct.lean` constructs the actual homeomorphism H1×E3≃H4 by `Fin.cons`, with inverse coordinate zero plus `Fin.tail`. It exposes exact normal/tangential coordinate identities. H1 and H4 are Mathlib EuclideanHalfSpace, with their actual subtype topology.

The actual half-open time Ico(0,1) is homeomorphic to the open strip {q:H1 | q[0]<1}; its map to H1 is an open embedding. This supplies a single H1 chart for all collar times, including time zero.

`productChart` explicitly combines any actual E3 side chart with the time chart and the global model homeomorphism. Its source is exactly sideChart.source×Time, and its normal coordinate is exactly collar time. `productChartedSpace` uses the existing Mathlib product, homeomorphism-transfer, and ChartedSpace.comp APIs. `collarChart` lifts an actual side-product chart through an actual open collar embedding into an ambient space, with exact image-of-source and point-containment lemmas.

There is no hypothesis that an entire plumbing space already has an atlas, and no conclusion that its still-pending global chart cover is complete. A consumer must provide actual local side charts, the actual open collar map (already available separately), and then establish the full ambient cover alongside other boundary/corner/interior regions. No smoothness or framing claim is made.

Fresh official stable direct-source checking produced an empty log, and all 31 public axiom queries passed with only the standard axioms. Metadata: verification.json. The main 135-source collection, original reference, and rc3 snapshot were not edited.
