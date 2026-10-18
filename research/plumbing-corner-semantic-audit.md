# Independent audit: the actual retained outer-corner charts

Result: **PASS within the stated topological chart scope**. No source was edited.
This audit was performed independently of the author on official stable Lean
4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). All three complete source
checks exited 0 with empty diagnostic logs. Independent queries of **all 69
named public declarations** exited 0 and used only `propext`, `Classical.choice`,
and `Quot.sound`. Six selected source/dependency hashes were unchanged.

| Frozen source | SHA-256 |
| --- | --- |
| `research/plumbing_corner/QuadrantHalfPlane.lean` | `f4c27ebfc9d2f36017908beb7478499932fa7615e5db75ad2b23af8d294c3a7f` |
| `research/plumbing_corner/RadialDeficitWindow.lean` | `cd3bfb9f61a0394b859c5aa6b683baab1f235146113e7d3c11108d037970db63` |
| `research/plumbing_corner/OuterCornerChart.lean` | `5b6c000c9b8d6037da02c25fdf14a783f45d14670f9e6557b645b0812bb24c59` |

Full independent evidence is in `research/plumbing_corner_semantic/`:
three `*-source.log` files, `AxiomAudit.lean`, `axioms.log`, `declarations.json`,
before/after source hashes, and `verification.json`.

## Mathematical checks

**Quadrant flattening.** `squareMap` is the genuine complex-square formula
`(x,y) ↦ (x²−y²,2xy)` on the closed first quadrant. The explicit inverse uses
the two nonnegative square roots of `(sqrt(u²+v²)±u)/2`. Its radicands are
proved nonnegative, and the inverse's second-coordinate identity uses the
target height's nonnegativity to select the correct root. Both inverse
identities and both continuity proofs include the origin. There is no radius
division, deleted corner, extra branch, or assumed homeomorphism. The two
faces map to the two real rays; their union is exactly the zero-height locus.
Strictly positive deficits are exactly positive target height.

**Actual disk coordinates.** `radialWindow` has formula
`(d,θ) ↦ (r−d)•phaseWindow c θ` on `Ico 0 η × Ioo (-π) π`, with `η≤r`.
The actual source guarantees `r−d>0`, so it never silently normalizes a zero
vector. The embedding proof factors through the genuine unit-sphere/radius
homeomorphism. The range theorem is a two-direction reconstruction from the
closed disk's radius bound and an actual positive radial phase sector.
The sector is ambient open, making its intersection with the closed disk
relatively open; thus the conclusion is an open embedding into the closed
disk, including its outer face. No positivity or nonemptiness is incorrectly
assumed for parameter choices with empty deficit domain.

**The global quotient image is open.** The outside base has radius
`3−baseDeficit>2`; the normal radius lies in `(r/2,r]`. The base therefore
avoids both removed inner holes. The whole product of the two radial sectors
is relatively open in the actual outside piece. Every inner attaching port
has base norm at most `1+R=5/4`, so no such port lies in this image. The proof
then applies the existing full quotient-preimage theorem to the entire
outside image. Consequently openness is in the **whole actual plumbing
quotient**, not only in a closed branch or in the image's own topology.
The closed embedding of the outside piece and the actual polar embeddings
also give the required embedding of the coordinate map.

**Half-space domain and all corner points.** `sourceQuadrantHomeomorph`
rearranges the two actual deficits and two real angular coordinates with
literal inverse equations. Its quadrant domain has strict upper bounds and
open angular windows, hence is relatively open. The genuine squaring
homeomorphism transports it to the proved open `halfCornerDomain` in
`HalfPlane × (ℝ×ℝ)`, a concrete closed four-coordinate half-space model.
The actual `halfSpaceOuterChart` is an open embedding of that domain into
`GlobalSelfPlumbing.Space negative`, for both signs. Its inverse deficit
readout is precisely the proved `squareRoot`, and its angular readout is
unchanged.

The center is exactly `((0,0),(0,0))`. Its image is the actual retained outer
marking with base norm 3 and normal norm `r`. Arbitrary choices of both
positive-radius circle points are realized by selecting actual exponential
phase centers. Thus `exists_halfSpaceOuterChart_at_corner` covers **every**
old outer corner, rather than only one preferred angular point or the
generator's neighborhood.

## Exact limit of the result

These are actual topological charts at the retained outer corners, including
both incident faces. The square-root inverse is not claimed smooth at the
corner. The sources register no whole-space `ChartedSpace` or `IsManifold`
instance, do not claim that this chart family covers the entire compact
plumbing space, and do not establish a new attachment-edge chart, the
finite-stage manifold structure, relative framing, or an infinite Casson
handle. The half-space is explicitly the stated product/subtype model;
changing it to a chosen standard Euclidean half-space is a separate ordinary
model-change step. No mathematical or kernel blocker was found within the
actual exported scope.
