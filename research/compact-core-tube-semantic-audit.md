# Independent audit: CompactCoreTube

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/CompactCoreTube.lean`.
SHA-256: `82663239fe28a16fe3c49d87002957b1265516165b5bf3fe180ef587ceb42f26`.

## Explicit hypotheses and uniform injectivity

The source is an actual compact space K times an arbitrary transverse
topological space B, with a continuous map to a Hausdorff space Y. The
core is the actual compact set `univ × {b}`. Core injectivity is an
explicit hypothesis on the actual map, as is injectivity on a genuine
neighborhood of every core point. Neither assumption is replaced by a
uniform conclusion or hidden in a structure field.

`exists_uniform_injective_neighborhood` first applies the actual Mathlib
`Set.InjOn.exists_isOpen_superset`. Its implementation and contract were
read during this audit: it requires compactness of the core, continuity
at all core points, a Hausdorff target, core injectivity, and neighborhood
injectivity at every core point. These are precisely the supplied
hypotheses. It produces an open neighborhood on which the actual map is
injective.

The generalized tube lemma then extracts a single open transverse
neighborhood V of b whose entire product with K lies in that open
injectivity neighborhood. Restricting actual injectivity proves the
advertised uniform product result. No finite cover is treated as though
its individual injectivity alone implied global injectivity; the
Hausdorff compact-core lemma supplies that genuine global step.

## Inverse locus and actual openness

`inverseLocus f` records points having an actual neighborhood restriction
that is an open embedding. Witness neighborhoods need not themselves be
open, but each contains an open interior neighborhood. Reusing the same
restriction on this interior proves that the locus is open.

The actual upstream local-homeomorphism equivalence was also read. It
restricts the witness to its interior and constructs an open partial
homeomorphism; thus `localHomeomorphOn_inverseLocus` is a derived result.

`isOpenEmbedding_of_injOn` combines actual injectivity on an open subset
of that locus with the actual local neighborhood-map equality. The open
domain inclusion maps neighborhoods to ambient neighborhoods; local
homeomorphism maps those to target neighborhoods. Therefore the
restriction is an open map, and its continuity and injectivity give an
actual open embedding. No openness is inferred merely from injectivity.

`exists_uniform_openEmbedding` intersects two independently produced
transverse neighborhoods: one for actual global product injectivity,
the other for inclusion of the whole product in the open inverse locus.
This produces the stated uniform open embedding with exactly the
explicit actual-map hypotheses.

## Quantitative closed restrictions

The metric result chooses a positive open-ball radius inside V and then
halves it, so the actual closed ball lies in V. The final closed-embedding
result additionally assumes a proper transverse metric. That hypothesis
makes the transverse closed ball compact; with compact K, the actual
continuous injective restriction into Hausdorff Y is closedly embedded.
The proof does not infer open-neighborhood properties from this closed
embedding alone; the open-embedding result is proved separately.

The hypotheses matter when applying these generic statements. The
current actual periodic-family transverse space is an open real strip
`Ioo(-width,width) × R` with its inherited metric; it is not a proper
metric space. The generic open-embedding theorem needs no properness and
can apply once all actual core inverse witnesses are proved. A later
compact closed tube must instead use a proved compact ambient closed
ball or rectangle lying inside the strip, or another explicitly justified
compact parameter restriction. The current module makes no improper
direct closed-embedding application to that strip.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight meaningful endpoint axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Target and three relevant actual Mathlib theorem sources have
  unchanged before/after hashes.
- No Lean source or aggregate was edited; no new theory was added.

Evidence: `research/compact_core_tube_semantic/`.

Queried endpoints: `injOn_core`,
`exists_uniform_injective_neighborhood`, `isOpen_inverseLocus`,
`localHomeomorphOn_inverseLocus`, `isOpenEmbedding_of_injOn`,
`exists_uniform_openEmbedding`, `exists_uniform_closedBall_injOn`, and
`exists_uniform_closedEmbedding`.

## Scope

These are genuine general compactness consumers with explicit geometric
input obligations. They do not assert that the concrete periodic family
already has local inverses at every circle point, particularly both
ports. Consequently this module alone is not an actual periodic-family
solid-torus construction, return-map computation, or framing theorem.
