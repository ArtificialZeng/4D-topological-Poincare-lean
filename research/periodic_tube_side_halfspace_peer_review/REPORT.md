# Independent review: actual periodic-tube lateral half-space charts — PASS

Reviewer: `supported_avoidance`. Author: `cell_stretching`.
Source: `research/periodic_tube_side_halfspace/PeriodicTubeSideHalfSpace.lean`.
Final frozen SHA256:
`f22404e2dccbc3659f096cdd70efb7dddb617461757a5da235278db6ea05fc25`.
Canonical dependency baseline: 487 / 8219 queries. No raw proof dependency is
used by this source. The new independent scope is the single consumer and its
11 public declarations; prior canonical dependencies are not claimed as new
peer-authored results. In particular, the reviewer authored the strengthened
ExplicitPeriodicTube dependency, which was independently checked by root.

## Full-source semantic findings

I read the complete final consumer, the complete canonical
`PeriodicCylinderHalfSpace`, `ExplicitPeriodicTube`, and
`OpenCoordinateComparison` proofs, and the actual radial-map construction in
`CutSeamCornerFlat`. The final source differs from the pre-read candidate only
by removal of two redundant tactics after a rewrite had already closed its
goal. The maps and statements are unchanged.

`AmbientParameters` uses the actual retained open normal neighborhood of the
same public radius. The product inclusion into `AddCircle 1 × ℂ` is proved
openly embedded using the actual normal-neighborhood openness. `zeroParameters`
only witnesses nonemptiness for the open-coordinate comparison; it does not
add a local-flatness or extension assumption.

The decisive theorem `ambientTube_mem_range_tube_iff` proves the entire range
criterion, not only a local or zero-section criterion. If an extension point
equals an arbitrary tube point, `ambientTube_restrict` represents the latter
in the same ambient map; its actual injectivity identifies the complete circle
and complex parameters. This proves the normal bound and rules out remote
tube parameters. Conversely, every normal point of norm at most the public
radius is a valid closed-disk parameter, and the same literal restriction
gives membership. The full closed disk, including its edge, is retained.

`ambientComparison` is an actual open partial homeomorphism built from two
open embeddings with the same parameter space. The source is precisely the
ambientTube range, and its value on the actual ambientTube is exactly
`(circle parameter, complex normal)`. There is no arbitrary chosen coordinate
germ asserted as an input.

The terminal theorem composes this comparison with the proved generic
cylinder chart. That chart uses an actual short AddCircle window and the
positive radial parameter `δ-κ`, so `norm normal ≤ δ` is exactly `κ ≥ 0`.
Every circle value and every phase on `sphere 0 δ` is covered. At the selected
actual tube point the composed chart has source membership and value zero.
For every point of the **entire composed source**, the proof extracts its
actual ambient parameter and transports the whole-range criterion, obtaining
membership in the literal tube iff the displayed normal coordinate is
nonnegative. It retains both signs and the complete complex normal parameter.

No mathematical defect or additional desired-conclusion hypothesis was found.
The conclusion is in the original physical `BoundarySpace negative`. It is not
a chart on the cut S3, does not identify a whole dumbbell neighborhood, and
does not establish a global bicollar, ambient standardness, or preferred/Kirby
framing. The radius is the coherent current public choice; no equality to a
historical weaker choice is asserted.

## Independent kernel and axiom gate

The fresh gate ran only after I personally checked the author's final PASS
JSON and matching frozen manifest. `verify.py` creates the consumer's new object in this peer
directory and queries every named public declaration from that object. It
uses ordinary official canonical dependency objects, not the author's consumer
object. Actual recursive import headers, normal visible package paths,
configuration files, the frozen manifest, checker, and final-read source hashes
are recorded before and after. The final machine-readable result is
`evidence/verification.json`: **PASS**. Official Lean 4.35.0 compiled the whole
consumer into a newly cleared peer-object directory with exit 0, zero warnings,
and an empty diagnostic log. All **11/11** public axiom queries resolve and use
only `propext`, `Classical.choice`, and `Quot.sound`. The actual import closure
has **4992 source files**; **5030 total tracked hashes** are unchanged before
and after. There are zero forbidden tokens or unresolved imports, and the
final frozen source hash matches. No correction to the source is requested.

No author or canonical proof source, reference, configuration, or main audit
was edited by this review.
