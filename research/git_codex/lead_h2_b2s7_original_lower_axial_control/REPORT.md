# Original lower axial control for B2S7

The actual lower coordinate is the axial projection of the existing extended lower model read for the same original crossing. Its derivative along the original descending field is `−θ·pArc` in both the five-coordinate model and the native carrier model. Along the actual crossing in the admitted lower tube, the axial coordinate equals `sqrt (2 * (S.f x − S.f C.p))`, the lower quadratic potential vanishes, and the axial derivative is strictly negative.

The two zero transverse blocks and the nonnegative axial orientation characterize the actual crossing on the lower regular tube. The reverse implication uses the literal inverse model chart, restores the same section coordinate at the original cut, and runs the original flow from that cut's actual orbit point. For positive `η` on this oriented part of the tube, the lower quadratic's field derivative vanishes precisely on the crossing and is positive off it.

- `B2SOriginalLowerAxialRate.lean` gives the smooth scalar and the exact field derivative in both carrier models.
- `B2SOriginalLowerAxialLocus.lean` ties the actual flow projection, the signed axial locus, and both scalar values to the original marked orbit.
- `B2SOriginalLowerAxialDirection.lean` computes the derivative of the quadratic plus `μ` times the axial scalar. A tangent with exact model read `recombine … 0 e` has derivative `μ`.
- `environment/supplier-bindings.json` binds the lower tube at `f82e31e8d1`, the model quadratic and direction at `601130a9e8`, and strict orbit order at `167b2b150`.

The proposed original p/q blend still needs a common transverse differential bound on the common regular tube. The reference `band_setup` gets this from `transversal_y₀`, which uses a boundaryless `TransverseCancellingPair` with a separate Sard derivative hypothesis. The corresponding bound needs a proof from `OneCrossing.transverse` in the original section and the two actual flow projections.

## Verification

Official Lean 4.35.0 compiled all three proof modules and the audit within 240 seconds, 8 GiB RSS and eight million heartbeats per module. Each final module compiled without warnings. The audit checked eight declaration types, 11 real supplier declarations, 91 owned declarations and 45,846 declarations in the dependency closure. The closure uses only `Classical.choice`, `Quot.sound` and `propext`. See `EXIT.json` for source-bound receipts and hashes. Build attempts are retained under `build/`.
