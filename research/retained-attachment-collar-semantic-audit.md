# Independent audit: RetainedAttachmentCollar

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/RetainedAttachmentCollar.lean`.
SHA-256: `5a2fa6268a4f6456e0e423246119cc51b7b915aa5a75b254ff88a0d08f3fac89`.

## The actual whole collar survives as a product

The new collar is the actual old product collar followed by the actual
parent inclusion into the child-attachment quotient. Both maps are
proved closed embeddings, so the entire product `OuterTorus × I` remains
closedly embedded, with its original parameters unchanged. Its time-zero
map is exactly the retained actual outer marking. The range homeomorphism
is derived from this actual embedding; no product collar is supplied as
an extra field.

`disjoint_collar_child` treats the entire retained collar image and the
entire included child, rather than only their central or marked points.
An equality between an actual child point and an included parent collar
point yields an actual attaching-region point through the genuine
adjunction collision characterization. Its actual attaching-map value
would lie in the old collar. The protected attaching mark has already
proved that impossible for every point of its full solid torus.

## Actual ambient open neighborhood in the new quotient

Embedding the old collar is not itself enough to show that it remains a
collar neighborhood. The source proves this additional point using the
complete quotient preimage.

The proposed new outer neighborhood is the actual parent inclusion's
image of the already constructed actual old open outer neighborhood.
That old neighborhood lies in the entire actual old collar image.

`preimage_outerNeighborhood` computes its preimage under the actual
sum-to-adjunction quotient map exactly as the parent summand image of
the old neighborhood. On the child summand, any hypothetical point in
this preimage would collide with a parent point in that old neighborhood.
The actual mixed collision classification produces an attaching-map point
there, contradicting whole-collar avoidance. Hence the child summand
preimage is empty. On the parent summand, the actual parent inclusion's
injectivity recovers precisely the original neighborhood, without extra
quotient identifications.

The complete sum preimage is therefore open: it is the image of the old
open neighborhood under the open parent-summand inclusion. The actual
quotient topology then proves that the proposed neighborhood is open
in the new space itself. This is not an unsupported transport of ambient
openness through a merely closed embedding.

## Actual neighborhood containment

Every retained outer-mark point lies in the new open neighborhood, using
the actual old neighborhood membership theorem. Every point of that
open neighborhood lies in the retained whole collar image, using the
actual old collar range inclusion and the actual parent inclusion.
Consequently the retained outer marking lies in the interior of the
retained collar range relative to the actual new quotient space.

This proves the genuine neighborhood condition in addition to the
whole-product embedding and exact time-zero mark. The reasoning keeps
the actual full normal closed-disk coordinates and all collar times.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight meaningful public endpoint axiom queries: exit 0; only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Frozen target and three actual attachment/mark/collar dependencies have
  unchanged before/after hashes.
- No Lean source or aggregate was modified and no theory was added.

Evidence: `research/retained_attachment_collar_semantic/`.

Queried endpoints: `isClosedEmbedding_collar`, `collar_zero`,
`disjoint_collar_child`, `preimage_outerNeighborhood`,
`isOpen_outerNeighborhood`, `outerNeighborhood_subset_range_collar`,
`retainedOuterMark_subset_interior_range_collar`, and `collarHomeomorph`.

## Scope

The actual old outer product collar really survives this actual full-child
attachment, with an ambient open neighborhood of the retained marking
inside its range. This does not provide collars at every other point of
the new boundary, prove manifoldhood of the entire new quotient, identify
a prescribed zero framing, or classify a handle pair. No such additional
geometric hypotheses are inserted into this result.
