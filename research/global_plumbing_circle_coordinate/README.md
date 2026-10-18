# Explicit coordinate on the actual compact plumbing space

Frozen source: `formal435/Poincare4D/GlobalPlumbingCircleCoordinate.lean`,
SHA-256 `3f36f9c3ddff83989512539c946359a7b56a3d144fa3daacf5d1c5b48c2d720c`.

The source parameter is the actual clamped real-part expression
`clamp((1-R-Re z)/(2*(1-R)))`, with `R=1/4`. It is constant at the appropriate
endpoint on each entire source hole. Passing to the actual circle identifies
those endpoints. Exact core fibers and the actual compact quotient map prove
that it descends continuously to the actual core image. Composing with the
already constructed actual global deformation endpoint gives `coordinate`.

The public formulas prove zero on the entire local block and the exact
source-base expression on the outside block. Evaluation on the actual old
marked connector circle is a clamped endpoint-preserving reparametrization,
not a pointwise identity. A proved endpoint-fixed path homotopy gives the
needed circle homotopy. The resulting homotopy equivalence has forward map
exactly `coordinate`, and inverse the actual previously marked circle.

`build.log` records Lean 4.35.0-rc3 build exit zero, 3419 jobs and zero
warnings. `AxiomAudit.lean`, `axioms.log` and `axioms.json` record all 21 public
declaration queries, only `propext`, `Classical.choice`, `Quot.sound`.
Independent reports are `../global-plumbing-circle-coordinate-semantic-audit.md`
and `../global-plumbing-circle-coordinate-boundary-compatibility-audit.md`.

This is a circle-valued homotopy coordinate. It is not a product
homeomorphism, boundary atlas, tubular neighborhood, or framing theorem.
