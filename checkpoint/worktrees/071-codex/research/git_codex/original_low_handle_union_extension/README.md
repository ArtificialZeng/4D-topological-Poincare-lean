# Actual low-index chart-handle union comparison

This scope closes the missing index0 and index1 local consumers of the
four-dimensional p<n handle argument. The reference is Lashof's Aarhus 1970
handle reduction, pp.312–313, as carried by the existing ZeroHandleExtension
and original handle model definitions. These are formalization consumers,
not a new proof of the global smoothing theorem.

- OriginalOneHandleUnionExtension directly reuses the already proved actual
  one-handle relative comparison, actual source-chart transport and closed
  union pasting. The old model proof is not duplicated.
- EmptySpatialGermExt proves equality of quotient germs at an empty spatial
  carrier using the empty common spatial neighborhood. Representatives need
  not be equal. The parameter type is unrestricted.
- OriginalZeroHandleComparison retains the original D⁰×D⁴ model and ordinary
  product norm. Existing compact-convex actual differential equivalence on
  its compact convex core supplies the regular realization. The literal
  attaching carrier is empty, so both full restriction equalities follow
  from quotient germ equality, not from an assumed relative comparison.
- OriginalZeroHandleUnionExtension transports through an actual linear model
  homeomorphism, actual source chart, proven formal model independence and
  target transport. It then adds the original image(core) to the old closed D.

Both final expanded terminals retain original M/topology and literal chart
images, standard Euclidean4 target/formal model, an arbitrary original SSet
parameter, and the complete specified old homotopy as strict equality.
Explicit geometric hypotheses remain: M metrizable/charted (and Hausdorff for
compact-image closedness), D closed, the entire actual core in the chart
source, and D∩image(core)=image(attaching). No comparison, fibration or RLP
certificate is a terminal input.

All four modules have official Lean 4.35.0 compilation receipts, zero warnings
and 16 public-declaration axiom queries using only propext/Classical.choice/
Quot.sound. author-verification.json lists exact accepted source hashes.
The compile driver uses pre-existing local producer banks and does not rebuild
the project. This local result does not supply a finite handle presentation,
countable exhaustion, global Lashof B, S2, DET or the original final theorem.
