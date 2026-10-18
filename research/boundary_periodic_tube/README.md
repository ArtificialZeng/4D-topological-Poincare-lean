# Actual periodic boundary solid torus

`BoundaryPeriodicTube.lean` discharges every local inverse condition for the same actual periodic boundary family: the two arc interiors use actual physical open charts, and both joins use the proved source reparametrizations and full transverse target comparisons. All central circle points are covered, including the equivalent circle representatives zero and one. Actual core injectivity and compactness then produce a positive uniform disk radius.

The final map has domain `loopCircle × closedBall (0 : Complex) radius` and target the actual plumbing boundary. It is a closed embedding; its restriction to circle times the open disk is an open embedding whose image contains the entire core. The central values are exactly the actual previously proved embedded generator, and its inclusion into the whole plumbing is exactly the forward map of the proved generator homotopy equivalence. No tube, local inverse, injectivity or generation field is supplied to the final result.

Frozen SHA-256: `287e8e6ebc98eddce14ee456d3087be41b58cb246e67fa36d42cfbf2b18febc4`. Actual Lean 4.35.0-rc3 build: 3458 jobs, zero warnings; 16/16 public declaration axiom queries use only `Classical.choice`, `Quot.sound`, and `propext`. Fresh independent semantic/kernel review: `research/boundary-periodic-tube-semantic-audit.md`.

This does not identify its product framing with Freedman's required zero framing, construct a four-dimensional tower or handle cancellation, or prove the original Poincare target. The final integration has its own unified build and source-hash record in `research/build435/`.
