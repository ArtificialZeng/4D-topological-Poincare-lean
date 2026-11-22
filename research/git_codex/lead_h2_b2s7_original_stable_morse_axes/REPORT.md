# Actual local stable and unstable Morse axes for B2S7

For the same original native pair and relative flow, a point in the original lower Morse ball whose orbit converges forward to the lower critical point has zero negative block. The upper counterpart yields zero positive block for any point in the original upper ball whose orbit converges backward to the upper critical point. These lemmas apply to the full old model balls used by the strip.

The original height is antitone along this flow. A forward limit at the lower point bounds every finite-time height below by the lower critical value. The accepted forward confinement and old chart ODE then make the squared negative block nondecreasing onward from time zero. Since it tends to zero, it starts at zero. At the upper end the corresponding height bound lies below the upper critical value. The old chart and scalar Morse form make its squared model radius nonincreasing in backward time. A compact closed radius sub-ball and a one-sided step argument give backward confinement, and the same limit comparison applies to the positive block.

- `B2SOriginalLowerStableAxis.lean` proves `lowerNative_negPart_zero_of_tendsto`.
- `B2SOriginalUpperStableAxis.lean` proves new backward confinement and `upperNative_posPart_zero_of_tendsto`.
- `B2SOriginalStablePlaqueReads.lean` transports the two limits along the literal original projection times, proves the corresponding blocks vanish in the two original lifted reads, and proves the zero derivatives of those reads along the original `X.v` and `X.u`.
- `B2SOriginalStablePlaqueAdmissions.lean` derives projection membership from the two literal cuts and strict orbit order. The derivative theorems ending in `_of_mem` require just the central point's respective original tube membership.
- `environment/supplier-bindings.json` verifies the original Lean objects, source bytes, and receipts. Both inherited tube scopes use the same original carrier and compatible pinned objects.

The actual common tube may lie at a time other than the chosen parameter zero of `OneCrossing`. The remaining derivative-comparison step needs the original level-preserving recentering at the common height and the use of `OneCrossing.transverse` to obtain the combined injective differential. The present proofs supply the two original annihilating coordinate reads.

## Verification

Official Lean 4.35.0 compiled four proof modules and the audit within 240 seconds, 8 GiB RSS and eight million heartbeats per module. All five final modules compiled without warnings. The audit checked seven declaration types, 11 actual supplier declarations, 30 owned declarations and 44,768 declarations in the dependency closure. The only axioms are `Classical.choice`, `Quot.sound` and `propext`. The compiler initially found missing upper-package objects and a stale NegDual alias. The final environment resolves these through the existing accepted upper pinned overlay and matches hashes for shared suppliers. See `EXIT.json` for final receipts and hashes.
