# Actual round-disk/literal-lens image transport
Owner: Codex original_clearing_milestone_review (author task). Status READY. Exclusive scope codex-desk/research/git_codex/actual_round_lens_image_transport/.

Exact targets: for arbitrary X and beta:complex->X, alpha:complex->WholeWhitneyCollar.Plane satisfying EqOn alpha roundLensFormula (closedBall 0 1), prove
1. (roundDiskMap beta alpha) image (sphere 0 1) = beta image (planeCoordinates preimage frontier lens).
2. (roundDiskMap beta alpha) image (ball 0 1) = beta image (planeCoordinates preimage interior lens).
Optional full closedBall/lens image follows from existing same homeomorph; only include if genuinely used in proofs. No beta injectivity, no extra boundary matching hypothesis, no smoothing of the corner clock.

Reuse actual_round_lens_source/source/RoundLensHomeomorph.lean: actual surjection and roundLensFormula_interior_iff, formula agreement on closedBall. Search existing exact result first; do not recreate circle injection/homeomorphism. Dependency C2 proof0d80b748c2fcff692c7b88079ed5c31b8b0818d9 and current CD original clearing8a08e78a. Proper original source namespace is ActualRoundMixedTransport; inspect RoundTransportTarget.lean for roundDiskMap definition.

Real consumer: root actual_native_whole_boundary_chart requires Bnew.beta image ORIGINAL lens frontier inside the newly constructed boundary V, while original clearing/germ gives roundDiskMap image sphere. Interior equality transfers actual disjointness to the literal original lens interior. This is necessary to combine the same actual Bnew/g/4D chart, not a change of disk or a DET claim.

Freeze targets before Core, official435 exact raw/owned std3 safety with bounded builder, preserve failures; no models/foreign edit/push. Request CD index before commit. Record mathematical source as the existing explicit round-lens source comparison and elementary frontier of closed disk; no new Freedman theorem is assumed.
