# Actual smooth source extension preserving the original half-disk

Task: CX-ACTUAL-HALFDISK-SMOOTH-DOMAIN-EXTENSION (integration 5437737f75f43048550c70a4074b25489e2470c5).
Role: new proof author; this packet is not an independent review of its own proof.

## Exact construction

`cutoff v = Real.smoothTransition (4*v+3)` and
`sourceModification z = ⟨z.re, cutoff z.im*z.im⟩`.
The cutoff is genuinely C-infinity, is zero below -3/4 and one above -1/2.
The modified imaginary part is at least -3/4 globally, hence strictly greater than -1. The real coordinate is unchanged. The map equals the identity on the fixed open set `preservedStrip = {z | -1/2 < z.im}`, which contains the entire original closed upper half-disk.

Existing rational `toLens` is composed with this actual map. `smooth_toLens.comp_contDiff` applies because every modified point belongs to the old source half-plane. The existing polynomial `sigma` is composed afterward. Both resulting coordinate functions are globally C-infinity and coincide with the original maps on the same open strip.

## Literal results and consumer

Namespace: `Poincare4D.ActualHalfDiskSmoothDomainExtension`.

- `halfDiskSmoothDomainExtensionTarget_holds` proves the frozen target without new inputs.
- `exists_actual_global_smooth_halfDisk_source` repeats the target's full existential telescope; the gate checks definitional equality of the main type, raw type and frozen target.
- `globalHalfDiskMap β` uses the **same original beta**, via `β ∘ planeCoordinates.symm ∘ globalOriginalCoordinates`.
- `globalHalfDiskMap_smooth` proves global manifold smoothness from the original beta's global smoothness.
- `globalHalfDiskMap_eqOn` and `globalHalfDiskMap_eventuallyEq` identify it with the original disk on the entire open strip, without any smoothness assumption on beta.
- `globalHalfDiskMap_image` preserves the literal full upper-half-disk image, equal to `β '' (planeCoordinates ⁻¹' lens)`.
- `globalHalfDiskMap_mfderiv` preserves the manifold derivative at every point of the open strip. The Euclidean coordinate derivative is also preserved by `globalOriginalCoordinates_fderiv`.

This supplies the global smoothness needed for original-half-disk boundary-band consumers. Existing root half-disk regularity can transfer rank through the germ equality. No rational coordinate theorem or sigma theorem has been reproved.

## Scope boundaries

No global injectivity or homeomorphism of the source modification is asserted. In fact its imaginary coordinate is constant on the lower region. The original beta's smoothness is an explicit and already relevant consumer premise; this construction does not smooth an arbitrary map. This packet does not produce a full BoundaryData structure, a new Whitney embedded disk, DET, actual handle cancellation, or the final Poincare theorem.

## Verification process

Official Lean 4.35.0; inherited compiled supplier bank only, no dependency rebuild. Each source is compiled with the bounded official builder (240 seconds and 5 GiB per process); source snapshots and all attempts are retained. The target is frozen before the producer. Final full-owned gate includes target, core, consumer, raw and gate, with transitive standard-three axiom checks and rejection of owned axioms, unsafe, partial or implementedBy declarations.

Initial Core001 and Consumer001 failures were ordinary interface/normalization errors; their source snapshots and logs are preserved. Their corrected official builds are Core002 and Consumer002. No failed attempt is credited as a proof.

Final verification: Target001, Core002, Consumer002, Raw001 and Audit001 all exit 0 with zero warnings/errors. Full-owned audit: **37 declarations, private 0, generated 3**, exact frozen/main/raw definitional equality, std3 and safety PASS. This is author validation, not independent semantic review.
