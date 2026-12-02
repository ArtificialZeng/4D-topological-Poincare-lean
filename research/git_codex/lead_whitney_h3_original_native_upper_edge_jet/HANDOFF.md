# Handoff

Use `Poincare4D.H3.OriginalNativeUpper.upper_edge_jet_from_original_tube` with the accepted `CornerPair` and actual `OriginalTubes` to obtain the upper strip, its physical inward derivative, the pure windows, and the two open matching equations. Feed that result and the accepted `LowerEdgeJet` on the same tube pair to `four_patches_from_original_edge_jets`.

For a caller-fixed interiorized filling, `four_patch_agrees_with_chosen_filling` preserves that exact witness and identifies its frontier with the collar. For the composite producer from the original filling input and the two disk admissions, use `four_patch_collar_with_original_interior_filling`.

See [REPORT.md](REPORT.md) for the formulas and remaining inputs.

The source-bound author gate passed. [Verification manifest](VERIFICATION.json)
