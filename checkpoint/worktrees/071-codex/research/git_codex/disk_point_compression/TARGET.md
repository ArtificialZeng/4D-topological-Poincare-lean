# CX113 actual disk-to-point comparison

Owner: Codex; only this directory. Source: Lashof Aarhus1970 printed
pp298–300, actual disk restriction compared with the germ at its centre.
No mapping-space homotopy equivalence or all-πk conclusion is asserted by
this geometric producer alone.

E is a proper real normed vector space (in particular every finite-dimensional
real inner product space); parameter spaces A,B and target Q are arbitrary
topological spaces. The separate point-extension theorem needs no ProperSpace. Let D=closedBall(0:E)1.
The actual ORIGINAL data are U,V:Opens E, D⊆V, 0∈U,
F:RegularFamily A V Q, H:RegularFamily B U Q, r:C(A,B), and
AgreeNear {0} F.eval (H.along r). No source compression, disk extension or
regular homotopy is an input.

Exact intended theorem `exists_disk_point_comparison` returns N:Opens E,
hDN:D⊆N, hNV:N≤V, an actual e:E≃ₜE, heN:MapsTo e N U,
G:RegularFamily B N Q and K:RegularFamily (A×I) N Q satisfying:

```lean
(∀ b (x:N), G.eval (b,x) = H.eval (b,⟨e x.val,heN x.property⟩)) ∧
(∀ a (x:N), K.eval ((a,0),x) = F.eval (a,⟨x.val,hNV x.property⟩)) ∧
(∀ a (x:N), K.eval ((a,1),x) = G.eval (r a,x)) ∧
AgreeNear ({0}:Set E) K.eval
  (F.along (ContinuousMap.fst : C(A×I,A))) ∧
AgreeNear ({0}:Set E) G.eval H.eval
```

The same original r is retained; both endpoint equalities are literal on
ALL N. A real fixed small ball about0 gives the final agreement for EVERY
parameter and ALL time. The SAME G also retains the original H point germ
for ALL B, independently of whether r is surjective. G and K must be genuinely total regular, not merely
joint continuous or slice regular.

Construction: extract a real open pointagreement O from the supplied
AgreeNear. Choose 0<δ<ε<1 with ballε⊆O, then 0<c<1 with
radialStretch δ c(D)⊆ballε. Use the actual reference
radialStretchHomeomorph δ ((1−t)+tc) for t∈I. It begins atid, fixes
ballδ alltime and preserves D. Actual joint forward AND inverse continuity
produce a genuine parameter-preserving source homeomorphism. Compact I×D
and the original F-domain V plus endpoint preimage of O produce ONE common
open N, without demanding that V or U is star-shaped or an output certificate.
Then K=F∘e_t and G=H∘e_1 with their total regularity proved from the real
source map; endpoint1 equality uses original whole-parameter agreement on O.

A separate point-germ extension consumer may use the same actual compression
to extend H to near D while leaving its original point germ unchanged. The
comparison K is what additionally feeds πk injectivity: a point-germ filling
extends after compression and its boundary restriction is homotopic on the
WHOLE disk to the original F. Mapping-space/semisimplicial constructions and
formal bundle comparison are separate consumers, not conclusions assumed here.

Reuse: reference ClosedBall.RadialCompression actual formulas/homeomorphisms;
accepted actual RF parameter base-change and source open transport. The old
CoreNeighborhoodCompression fixes the entire unit core and is NOT the
required disk-into-point compression. No frozen source, cache or Git change.
