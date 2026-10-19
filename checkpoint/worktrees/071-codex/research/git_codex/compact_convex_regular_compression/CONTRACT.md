# Actual compact-convex regular compression

Owner: Codex actual_boundary_rlp. Exclusive new scope, no inherited source edits.
Source: the same radial-compression argument for the local point comparison
in Lashof Aarhus pp.298–300, as implemented in `DiskPointCompression`; the
carrier is now the original compact convex K with its original center p.

Inputs: a normed real vector space E; actual compact convex K; p∈K; original
open V containing K, original open U containing p; original regular families
F on V and H on U; original parameter map r and uniform agreement near {p}.

Output: an actual common open N containing K and contained in V; an ambient
homeomorphism e mapping N into U; actual regular G and an actual regular
homotopy J on N. G is the literal pullback of H by e; J at time0 is original
F restricted to N and at time1 is G along r. The whole J is stationary near
the original point p, and G has the same original point germ as H.

No supplied compression, extension, homotopy, comparison equivalence, RLP,
replacement carrier or identification of thin disks with round four-balls is
allowed. The isotopy is positive-scale at every time, fixes a point-neighborhood,
and preserves the original convex K; compactness supplies a common spatial
neighborhood using the actual tube lemma. First prove p=0, then translate to p.

DeepSeek DS043 separately produces the actual one-handle core / two endpoint
disk compactness, convexity and chosen-center witnesses. Codex does not duplicate
that geometry. The existing private core compactness proof must be reused by
the DS043 bridge, not counted as new mathematical work.

This is a real geometric producer for subsequent regular-germ comparison;
it does not by itself assert the complete relative handle comparison, global
smoothing, Casson standardness, DET or Freedman recognition.
