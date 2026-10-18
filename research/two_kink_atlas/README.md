# Actual two-kink half-space atlas

This study equips `TwoKinkPlumbing.Space sign` with a complete atlas on the
existing quotient topology, for every `sign : Bool → Bool`. Its pieces are the
literal single outside disk bundle with four holes, centred at −3/2, −1/2,
1/2, 3/2, and the two actual signed `KinkyPlumbing.ClosedPlumbing` local pieces.
It is not a parallel attachment of two old one-kink blocks.

The final interfaces in `Poincare4D.TwoKinkAtlas` are:

* `exists_chart sign x`: an actual open partial homeomorphism to Mathlib H4,
  with `x` in its source;
* `chartedSpace sign`: the resulting H4 atlas on the literal quotient;
* `secondCountableSpace sign`;
* `isManifold_zero sign`: the topological, regularity-zero manifold structure.

There are no chart, source-coverage, or local-neighborhood conclusion fields.

## Construction

`SigmaAdjunction` constructs both quotient lifts and proves a genuine
homeomorphism between the ordinary adjunction of a disjoint family and the
disjoint family of its adjunctions. `AdjunctionReindex` proves that replacing
an attaching parameter by an actual equivalence preserves every quotient
representative. Both results are used in the geometric consumer.

`PortAnnuli` takes R = 1/4, r = 1/8 and width = 1/32. For each of the four
labels its half-open annulus R ≤ ‖z‖ < R + width, times the entire closed
normal disk, maps by literal translation into the outside piece. The map is
an open embedding in the relative outside topology. Distinct labels have
disjoint images, by the actual separation bound 1 on the four centres.
There are corresponding two annuli in each original one-kink outside piece.
All four actual attaching faces belong to these common annuli.

`TwoKinkLocalAtlas` glues the entire disjoint union of the two local pieces
to these four common annuli. The resulting common adjunction has actual open
embeddings into both (a) the disjoint union of the two old one-kink spaces and
(b) the new two-kink space. Existing `OpenAdjunctionCoordinates` proves their
complete quotient preimages and openness. The old complete
`CompactPlumbingManifold` atlas therefore transports to every new local-piece
point, including all four seams and their normal-disk edges.

`TwoKinkOutsideAtlas` handles every remaining outside representative. If its
base norm is less than three and it is off the attaching trace, its distances
to all four centres are strictly greater than R. A genuine open window
contained in that free base, intersected with a ball of radius 1/2 about the
point, translates to the old outside base about zero. Both quotient branches
are proved open embeddings by their complete off-trace preimages. Near the
outer circle, the common band 2 < ‖base‖ ≤ 3 gives the corresponding actual
open comparison, including its outer/normal corner.

`TwoKinkAtlas` performs quotient induction. Child representatives use the
local-piece result. Parent representatives on a trace become child points by
actual adjunction coherence. Every other parent point lies in one of the
proved outside windows. Thus the coverage is exhaustive on the actual space.

## Verification and limits

The six proof sources are frozen. `verify.py` performs complete official
Lean 4.35.0 source checks in dependency order, all 97 public axiom queries,
and before/after hashes of the recursively resolved actual source closure.
See `evidence/verification.json` and its individual logs.

This result constructs a topological H4 atlas and countability. It does not
identify the zero-normal slice with a chosen literal physical-boundary set,
assert positive differentiability or a global framing, identify the space
with a standard handle, or prove a Casson-handle or infinite branching theorem.
No frozen canonical, reference, port, finite-tower or infinite-tower source
was edited.
