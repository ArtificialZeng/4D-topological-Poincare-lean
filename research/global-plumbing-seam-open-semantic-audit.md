# Independent audit of openness across the actual plumbing seams

Frozen source: `formal435/Poincare4D/GlobalPlumbingSeamOpen.lean`.
SHA256: `e7e01442b2bc1fb8b94fbd426ecb6faec85c1f230c90794ce8583f7248dbdc2c`.
The file is read without modification; no new theory is introduced.

No substantive semantic defect was found. The proof establishes the
actual seam map is an **open map for every open source subset**, then
combines that result with the previously proved continuity and
injectivity to obtain `IsOpenEmbedding`. It does not assume image
openness, infer it from injectivity, or use a manifold hypothesis.

The local inverse coordinates are the actual physical coordinates,
with the signed interchange undone on the right. The signed interchange
is an involution, so `localCoords_tubeMap` exactly recovers both base
and normal coordinates. The outside inverse coordinates subtract the
actual corresponding hole center from the base and retain the normal
coordinate. Both inverse-coordinate functions are continuous on their
entire respective compact pieces.

Every local physical point has either coordinate bounded by `R=1/4`,
so the first chosen local coordinate is at most `R`. Every outside
base lies outside both open holes, so its distance from either center
is at least `R`. These actual inequalities justify the low-side and
high-side reconstructions whenever those coordinates belong to the
strict seam source.

The nontrivial cross-piece recovery checks the port index on both
sides. On the wrong local port, the recovered base norm is bounded by
`r=1/8`; the seam source has base norm greater than `R−1/32=7/32>r`.
On the wrong outside port, the center separation `2` contradicts the
sum of the original port radius and the seam-source bound
`R+(R+1/32)=17/32`. Thus a collision cannot switch to the other global
seam. At the matching port, both inverse-coordinate formulas agree
pointwise, including the actual signed swap on the right. The proof
uses the genuine adjunction collision criterion for any cross-piece
representative, so it does not neglect seam identifications.

For an arbitrary `V ⊆ Source`, the two complete component preimages
are proved to be

```text
localInclusion⁻¹(seamMap '' V)
  = localCoords⁻¹(Subtype.val '' V),
outsideInclusion⁻¹(seamMap '' V)
  = outsideCoords⁻¹(Subtype.val '' V).
```

Each equality has both coordinate-recovery and actual reconstruction
directions. If `V` is open, `Subtype.val '' V` is open in the physical
ambient space because the actual seam source is open. Its two inverse
images are therefore open. Openness in the disjoint-sum source and
the quotient's coinduced-topology criterion then prove openness of
`seamMap '' V` in the original global quotient. This verifies the full
open-map property, including points crossing the seam.

The result supplies a genuine topological coordinate map across each
actual gluing seam from its explicit open subset of `ℂ×ℂ`. It does
not on its own assert global chart coverage, smooth transition
compatibility, a rounded compact boundary, zero framing, or an
identification with a source framed kinky-handle pair.

Independent direct-source and both-public-endpoint axiom checks are
recorded in `global_plumbing_seam_open_audit/`; its `verification.json`
contains the exact source hash, exit codes and dependency metadata.
The direct-source check returned exit 0 with an empty diagnostic log,
hence zero warnings. The two public endpoint axiom checks also returned
exit 0 and reported only `propext`, `Classical.choice`, and `Quot.sound`,
with no `sorryAx`.
