# Actual smooth half-disk source handoff

Task: CX-ACTUAL-HALFDISK-SMOOTH-DOMAIN-EXTENSION.
Author proof: `5f110b163940f8d0665deab0901fa2842fb6bd59`.
Scope: `research/git_codex/actual_halfdisk_smooth_domain_extension`.
Status: AUTHOR_COMPILED_EXACT_RAW_STD3_SAFETY_PASS; not independent review.

The original target is proved with the actual smooth source map R(z) = (re z, smoothTransition(4 im z+3) * im z). Every image lies in the original source half-plane, since im R >= -3/4; R is the identity on the fixed open strip im z > -1/2 containing the whole original closed upper half-disk.

Both toLens after R and sigma after toLens after R are globally smooth, and equal the original coordinate functions on this strip. `globalHalfDiskMap beta` uses the same beta and is globally smooth from beta's existing smoothness. It preserves the full half-disk image and agrees with the old map on an open neighborhood, with exact `mfderiv` equality there. No global injectivity is asserted.

## Direct consumer

Import `HalfDiskSmoothExtensionConsumer` from this scope's objects. Namespace `Poincare4D.ActualHalfDiskSmoothDomainExtension`:

- `globalHalfDiskMap_smooth B.smooth` provides the global smooth map.
- `globalHalfDiskMap_image B.beta` gives the exact original full image.
- `globalHalfDiskMap_eqOn B.beta` gives pointwise identity with the old parametrization on `preservedStrip`.
- `globalHalfDiskMap_eventuallyEq B.beta hz` / `globalHalfDiskMap_mfderiv B.beta hz` preserve its germ/derivative.
- `upperHalfDisk_subset_strip` supplies hz for every original half-disk point.

These may be combined with the root's actual original-half-disk rank and boundary-clock results. The resulting BoundaryData assembly is outside this packet and remains to be carried out.

## Actual verification

Official Lean 4.35.0: Target001, Core002, Consumer002, Raw001, Audit001 all exit 0 with zero warnings/errors. `build/AuditHalfDiskSmoothExtension-001.json` records ALL 37 / PRIVATE 0 / GENERATED 3, exact frozen/main/raw type agreement, std3 and safety PASS. `VERIFICATION.json` binds the accepted source bytes, receipts, objects, logs and environment. Failed interface attempts are retained, not counted as success. No supplier rebuild, foreign source edit or push.

No complete embedded Whitney disk, DET, actual handle cancellation or final Poincare theorem is claimed. Shared CD index released after this handoff commit.
