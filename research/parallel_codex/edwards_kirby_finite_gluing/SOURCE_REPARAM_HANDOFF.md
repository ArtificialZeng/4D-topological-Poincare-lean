# Actual single-handle source reparametrization checkpoint

This author checkpoint consists of the four sources listed in
`SOURCE_REPARAM_FREEZE.json`, in that order. They are frozen; subsequent raw
entry construction belongs in a new file. The full-census gate is
`source-reparam-evidence/verify.py`; its `verification.json` is authoritative
for completion, counts, exact loader and immutable prerequisite hashes.

## What is proved

1. `HandleImageConstancy.range_eq_zero_of_boundary_fixed`: a continuous family
   of injective maps from the actual unit closed ball of a finite-dimensional
   real normed space into the same space, fixed on its entire original
   boundary, has constant complete image. The proof derives openness by the
   accepted arbitrary-parameter Milnor parametric invariance-of-domain
   theorem, combines compact-image closedness with connected time, and does
   not assume equality of images.
2. `diskSourceReparametrization`: actual source homeomorphisms on the same
   disk, obtained from the two joint inverses on the actual compact family
   images. They satisfy `F(p,0,r(p,t,x)) = F(p,t,x)`, are jointly continuous in
   both directions, fix the entire disk boundary, start at identity, and
   normalize every stationary parameter.
3. `source2DiskHomeomorph`: the actual coordinate map
   `((b0,b1),z) ↦ ![b0,b1,z0/4,z1/4]` identifies the original Source2 with the
   unit sup-norm four-ball. Its boundary theorem identifies exactly all side
   faces together with the original radius-four free face. This is consumed
   by `indexTwoSourceReparametrization`, constructed from the already accepted
   original index-two deformation. The public formula is literally
   `e (r(e,t,x)) = originalIndexTwoDeformation(e,t)(x)`.
4. `exists_indexTwo_handle_addition`: given the *raw original* local Emb2
   restriction on an actual closed embedded handle, the theorem constructs
   its source reparametrization and invokes the independently accepted
   `ClosedExtensionFamily` to extend it. The global map is the same original
   `h` precomposed with this actual global source homeomorphism. Its global
   injectivity, exact old values off the carrier interior, protection of D,
   exact local Ψ₂ formula, central correction, zero time and inclusion
   normalization are proved. In particular, injectivity is not inferred
   merely from seam agreement, and no target-overlap certificate is input.

## Exact remaining entry condition

This checkpoint's last theorem still takes a continuous map into the
*already constructed* open standard neighborhood of raw Emb2, and a literal
local restriction equation. It does not yet derive that map from a near-
inclusion global embedding in an ambient open chart. That is the next new
producer: compact-open range control in the chart, avoidance of the free
radius-five face, and the fixed-attaching-side/injectivity barrier must
produce the proper-boundary raw map and its small-neighborhood membership.
The current theorem must not be reported as having discharged this entry.

The finite geometric pair required by E–K pp.71–73 is separate. General
DerivedNeighborhood cell APIs do not themselves supply a four-dimensional
attaching pair. No triangulability of an arbitrary topological four-manifold
is assumed or claimed here. No full finite fragmentation or E–K deformation
on arbitrary M is claimed.

## Dependency identity and roles

The target sources are all authored here. Previous index-two sources were
also authored here but have an independent accepted review. Root authored
ClosedExtensionFamily, independently reviewed in
`closed-extension-independent/`. The raw EK `CompactEmbeddingFamily` is
selected from the accepted `original-local-independent` cache; the canonical
parametric IoD theorem is loaded under its canonical module identity. The
unused canonical CompactEmbeddingFamily import was deliberately omitted to
avoid loading the raw and promoted modules with the same declaration names.
No frozen prerequisite was edited. The final gate rebuilds exactly these four
new sources, excluding all their old objects, and reuses the recorded old
canonical/package/reference/accepted research closure read-only.
