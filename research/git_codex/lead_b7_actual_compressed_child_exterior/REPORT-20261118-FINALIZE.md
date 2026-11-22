# B7 original compressed child exterior finalization

## Actual exterior and its two radial retractions

The actual open cover is `exterior_open_cover`. Its overlap is the positive-depth shell `cutExterior_inter_shell`. The inner interface is safe at positive depth by `compressed_interface_avoids_child`. Its inverse under compression is an original rim point, and the old host boundary read, canonical boundary pullback, and original exact `boundary_meet` exclude the child there. At depth zero `compressed_zero_mem_child` places the whole compressed disk in the selected child. [Cover and interface](source/B7ExteriorCover.lean)

`cutRetraction` is the joint strong deformation of the actual cut exterior onto `imageExterior`, the image of the old exterior under the exact canonical compression. The ambient radial clamp pastes to the identity at the closed cutoff. `coreRetraction` uses the same clamp on the original branch minus the root core. It extends to depth zero using the strip's normal-axis condition, and `adjustedChild_coreAxis` proves that condition at the exact height chosen by the accepted adjusted child. [Ambient clamp](source/B7ExteriorRadial.lean) · [Exterior retraction](source/B7ExteriorClamp.lean) · [Core retraction](source/B7ExteriorCore.lean) · [Selected height](source/B7ExteriorSelectedHeight.lean)

The original shell, compact zero-depth ring, and literal positive-shell homotopy equivalence remain recorded in the original author report and audit. [Original report](REPORT-20261118.md) · [Original audit](build/B7ExteriorAudit-001.log)

## Based inclusion of the compressed old exterior

`imageExterior_pi1` uses the actual relative open cover at a point of its
positive-depth overlap. The positive-shell inclusion is a homotopy
equivalence by the normalized-radius slide. The radial retraction gives
the left equivalence onto the compressed old exterior. Based Van Kampen
then proves path connectedness of the enlarged exterior and bijectivity
of the literal inclusion on fundamental groups at every point of the
compressed old exterior. The composition proof uses each map's literal
image basepoint. [Van Kampen proof](source/B7ExteriorVanKampen.lean)

## Exact selected child in the accepted placement

`theorem42_child_localNegligible h41 G pin a` concerns the literal
`B7Theorem42Actual.childMap h41 G pin (certifiedCollars Q) a` at every
original port. Its exterior in `branchSet Q 2 a` is path connected, lies
in that branch minus the original root core, and its inclusion induces a
fundamental group bijection at every basepoint. The map is the accepted
affine adjustment with its chosen height and the same `J` selected by
`theorem42ChildReembeddings`. `adjustedChild_localNegligible` also exposes
the statement before specializing to the certified collar and half scale.

The proof compares the original `J.into.outsideInclusion` with the actual
new inclusion in a commutative square of continuous maps. The upper
horizontal map uses the canonical compression homeomorphism onto its image
followed by the based Van Kampen inclusion. The lower horizontal map uses
the unchanged original core and the core retraction. At the image of an
original exterior basepoint, the square transfers the original
`J.into.Negligible` bijection. Paths in the enlarged exterior transport
this result to every basepoint. [Selected-child comparison](source/B7ExteriorComparison.lean)

Whole-stage roof and exterior assembly, affine/smooth matching, and the
original whole `Negligible` and `theorem42Strong` remain downstream.

## Build and audit evidence

The four finalized modules exited 0 with source-bound receipts on pinned
Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` under 240 s,
8 GiB, and 8 million heartbeats. Eleven existing passing modules were
reused with matching sources and objects, including the selected-height
module present at handoff. The original report and recorded timeout at
16:15:44 UTC remain preserved. The missing legacy group-map module was
avoided by proving the composition equation from the existing loop
quotient map law. No supplier was rebuilt.

| Module | Passing probe | Official receipt | Wall time | Peak RSS |
| --- | --- | --- | ---: | ---: |
| `B7ExteriorClamp` | `033` | [001](build/B7ExteriorClamp-001.json) | 39.7 s | 4,463,008 KiB |
| `B7ExteriorVanKampen` | `038` | [001](build/B7ExteriorVanKampen-001.json) | 41.3 s | 4,478,288 KiB |
| `B7ExteriorComparison` | `041` | [001](build/B7ExteriorComparison-001.json) | 42.9 s | 4,495,184 KiB |
| `B7ExteriorRetractionAudit` | `042` | [002](build/B7ExteriorRetractionAudit-002.json) | 53.1 s | 4,965,664 KiB |

The extended official audit passed six exact types, including the
literal selected-child terminal. It checked all 142 declarations in
its seven owned modules, including private and generated declarations.
The dependency closure contained 87,096 constants and exactly
`propext`, `Classical.choice`, and `Quot.sound`. The preserved shell
and slide audit checked another 88 owned declarations and a closure of
81,800 constants. The source, probe snapshots, compiler receipts, logs,
and resolved object hashes were checked. The added group suppliers use
the legacy source and receipt hashes and the current resolved object
hashes recorded in the finalize manifest.
[Extended official audit](build/B7ExteriorRetractionAudit-002.log) · [Finalize supplier bindings](environment/finalize-bindings.json)
