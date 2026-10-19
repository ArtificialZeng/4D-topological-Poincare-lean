# Original higher-handle half restriction fibrations

Four original equator-to-half restrictions now have unconditional actual Kan fibration proofs, for any Hausdorff target `Q : Type` (the source/target universe used by the original four-dimensional consumer):

- `LashofOriginalHalfRestrictionFibration.two_negative_restriction_fibration`
- `LashofOriginalHalfRestrictionFibration.two_positive_restriction_fibration`
- `LashofOriginalHalfRestrictionFibration.three_negative_restriction_fibration`
- `LashofOriginalHalfRestrictionFibration.three_positive_restriction_fibration`

These use the literal `Targets` carriers, original ambient source, and original spatial-germ quotient/restriction. No replacement family, comparison, RLP or residual geometric condition is an input of these endpoints.

Proof: normalize the actual stereographic hemisphere chart, keeping its ambient radial coordinate; at each original horn problem choose a common positive normal thickness inside the actual original germ and equality neighborhoods by compactness; use the independently proved lower-index full-handle lift on that genuine thick model; transport and restrict back to the same original thin carrier. `CofinalModelLift` states the intermediate geometry separately and `OriginalHalfRestrictionFibration` discharges it completely. The result never equates a thin disk to a four-dimensional disk.

The generic compact normal deformation and exact chart/image lemmas are new Codex work. The normed-ball ambient transport is consumed from packet agent commit `ee0a9503fb929e45c4e38d49cc833ef4fa5ef492` without rewriting it. That dependency consumes Mathlib GaugeRescale. Existing index-one/index-two local handle lifting and original stereographic geometry are imported unchanged.

Six current mathematical modules compile with official Lean 4.35.0, no warnings, and 35 terminal/private-helper axiom queries restricted to propext/Classical.choice/Quot.sound. Exact final run numbers and source digests appear in author-verification.json. Development failures and API probes are retained as historical records and are not acceptance evidence.

Next consumer: strict closed-cover pullback descent for original whole index-two attaching comparison, using the independently supplied original twoEquator differential comparison. The original threeEquator differential remains a separate recursive geometry task. This is not a proof of S2 or of the final Freedman theorem.
