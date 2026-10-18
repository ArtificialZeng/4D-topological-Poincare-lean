# Independent review: open-adjunction atlas transfer

Reviewed frozen source:
`research/open_adjunction_atlas_transfer/OpenAdjunctionAtlasTransfer.lean`,
SHA256 `c2d9389eada2382e80776087bb3e22bf6454acf47e0e9bd64c79f808bc607168`.
The reviewer did not author or edit this helper's body. The entire final
source was read, then freshly elaborated into a separate review `.olean`;
all nine public declarations were queried against that fresh artifact.
Commands, diagnostics, axiom output, and before/after dependency/config hashes
are in this directory's `verification.json` and accompanying files.

**PASS: no logical defect or unstated geometric premise was found.**

The two comparison maps have domain the actual ordinary adjunction
`AdjunctionSpace i j`. Their child component is the identity on the entire
child `B`; their parent components are the actual open embeddings `p` and
`q`. The equations `p(j a)=f a` and `q(j a)=g a` establish exact descent
through both original seam relations for every attaching parameter. Their
open embeddings follow from the frozen `OpenAdjunctionCoordinates` theorem,
whose complete quotient-preimage calculation proves saturation and openness.
No unexplained quotient/product interchange or local inverse is inserted.

For a child point `b`, its actual class in the common adjunction maps to
the same child class in each full adjunction. A model chart at that point
is pulled back through the first open embedding and transported through the
second. Thus a chart is actually constructed on the target, rather than
assumed from a chart on the bare child. The needed source nonemptiness is
derived from that very child class; it is not a global inhabitedness premise.
The exact `leftMap_cell` and `rightMap_cell` equations justify the claimed
point in the resulting chart source.

The complete coverage theorem uses induction on an actual target quotient
representative. A child representative uses the preceding comparison. For
a parent representative in `range g`, the actual adjunction coherence
equation rewrites it as the corresponding child point. For a parent
representative outside `range g`, closedness of the image gives the actual
open complement inclusion. The previously proved full-quotient-preimage
off-trace theorem gives its open embedding into the target adjunction, and
an existing parent chart is transported through that branch. These cases
exhaust the quotient without assuming its coverage.

The hypotheses are explicit and appropriate: topologies on the four piece
spaces, injectivity of the original attaching maps `i,f,g`, actual open
parent embeddings `p,q`, both exact seam equations, closedness of `range g`,
complete charts on the **original parent** `Y`, and complete charts on the
**separate model** `AdjunctionSpace i f`. No chart, manifold instance,
coverage statement, collar, or framing of the desired target
`AdjunctionSpace i g` is an input. The finite-tower consumer discharges the
parent coverage by its previous-stage induction hypothesis and the model
coverage by the proved concrete two-block attachment, so its use is not
circular.

No compactness, Hausdorffness, smoothness, boundary identification, or
zero-framing assertion is silently inferred by this helper. It proves
actual H4 chart existence, not a positive-regularity atlas or an infinite
tower conclusion. The independent kernel/axiom gate uses official Lean
4.35.0; its accepted axioms are only `propext`, `Classical.choice`, `Quot.sound`.
