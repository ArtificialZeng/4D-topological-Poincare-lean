# Independent audit: actual boundary-circle generator

Result: pass. Reviewed frozen `GlobalPlumbingBoundaryGenerator.lean`, SHA256 `e272001dc11a433b8e45fa4942a43be72943f834f65021e4c015cb6bfc6650d9`. No source edits were made.

`boundaryCircle` is exactly the previously proved embedded boundary circle followed by its actual inclusion into the whole compact plumbing space. The coordinate is the explicit actual global circle coordinate, already proved to be a homotopy equivalence.

The local half of the loop maps constantly to zero because the whole actual local patch has zero coordinate. The outside half has precisely the same real base coordinate as the actual connector from `+1` to `-1`; its fixed imaginary displacement has zero real part. Thus its coordinate is exactly the standard circle loop with the proved endpoint-fixed interval reparametrization. The full boundary circle uses the reverse outside segment, so its composite coordinate is exactly a constant loop followed by that reversed reparametrized loop. Removing the constant segment and the endpoint-fixed reparametrization gives the standard reversed circle, which is pointwise circle negation. This proves degree minus one by actual formulas, not a generation input.

The constructed circle-to-whole-space homotopy equivalence first composes the proved composite equivalence with the inverse of the actual coordinate equivalence. Its forward map is then replaced, by a proved homotopy from the actual coordinate inverse law, with exactly `boundaryCircle`. The public pointwise formula confirms this exact forward map. Consequently, for any continuous map from the whole compact plumbing space to any target, nullity of its composite with this actual boundary circle implies nullity of the entire map: the proof composes with the actual inverse homotopy equivalence. No generator, nullhomotopy, or whole-map-nullity field is assumed.

Scope: this circle lying in the actual boundary represents the homotopy type of the whole compact plumbing space. It does not identify the entire boundary with a circle, supply an attaching framing, produce a smooth handle comparison, or classify an infinite tower.

Independent direct-source Lean check: exit 0, zero warnings. Six key declarations (outside coordinate, exact loop composite, negation homotopy, actual circle homotopy equivalence, exact forward map, and whole-map nullity consequence) use only `propext`, `Classical.choice`, `Quot.sound`. Four checked source/dependency hashes stayed unchanged. Evidence is in `research/global_plumbing_boundary_generator_semantic/`.
