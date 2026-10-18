# Actual four-port and two-local-plumbing primitive

This batch is a genuine new geometric entry toward a two-kink block. It
uses four **distinct holes in the same outside disk**, and two signed actual
local plumbing patches. It does not replace independent kink generators by
parallel copies of an already constructed tube.

`TwoKinkPorts.lean`, namespace `Poincare4D.TwoKinkPorts`, fixes

```lean
Label = Bool × Bool
center (k,b) = (if k then 1 else -1) + (if b then 1/2 else -1/2) : ℂ
outsideBase = closedBall 0 3 \ ⋃ a : Label, ball (center a) portRadius
Outside = outsideBase × closedBall 0 normalRadius
Trace = Σ a : Label, GlobalSelfPlumbing.Torus
```

The four actual centers are `-3/2`, `-1/2`, `1/2`, `3/2`, with the existing
`portRadius = 1/4` and `normalRadius = 1/8`. Center distance is at least one
for distinct labels. The source of every actual port is the same honest
`S¹ × D²` used by the existing local plumbing pieces. Its map is

```lean
outsidePort (a,(z,w)) = (center a + z, w)
```

All points are proved to belong to the four-hole outside base: a boundary
circle misses its own open hole, and the other holes are excluded by the
actual center-distance estimate. The **entire** four-port map is a closed
embedding; individual ports are closed embeddings with pairwise disjoint
ranges. Every base point on a port has norm at most `7/4`.
Consequently all four ports miss the retained band `2 ≤ ‖base‖` and the actual
outer marking `sphere 0 3 × closedBall 0 normalRadius`. That outer marking
is itself an actual closed embedding into the four-hole outside piece.

`TwoKinkQuotient.lean`, namespace `Poincare4D.TwoKinkPlumbing`, constructs the
literal topological quotient for arbitrary actual kink signs `sign : Bool → Bool`:

```lean
LocalPatches sign = Σ k : Bool, GlobalSelfPlumbing.LocalPatch (sign k)
localPorts sign ((k,b),q) = (k, GlobalSelfPlumbing.localPorts (sign k) (b,q))
Space sign = AdjunctionSpace (localPorts sign) TwoKinkPorts.outsidePort
```

The existing actual signed left/right local port maps are used verbatim.
They are not replaced by a desired geometry field. The new actual local
port map is proved continuous and injective; the finite source is compact.
For this actual quotient the module derives:

- `CompactSpace` and `T2Space`;
- closed embeddings of the whole outside piece, the sum of both local
  patches, and each individual actual local patch;
- exact actual port coherence for both sides of both local patches;
- a closed embedded retained outer marking disjoint from both local-patch
  images;
- an actual **open embedding** `outerOpenMap` of the entire old outside
  region `2 < ‖base‖`, which contains the complete retained outer marking.
  Openness uses the existing full-representative away-from-trace quotient
  proof; it is not merely relative openness in the outside branch.

The original compact block, linear tower, and canonical sources are untouched.
No atlas, manifold structure, standardness, or separation conclusion is
accepted as a structure field. No disk core with exactly two double fibers,
free rank-two fundamental group or independent generators, required zero
framing, branching Casson tower, infinite Casson handle, or Poincaré theorem
is claimed by this primitive. The next genuine step is to glue one actual
source disk into this quotient, one hole pair at each local patch, and prove
its exact two-double-fiber relation. Topological manifold charts and the
framing comparison remain additional proof obligations.

## Verification and frozen sources

`python3 research/two_kink_ports/verify.py` fresh-compiles both entire sources
with official Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with empty diagnostics. All **51**
explicit public declarations (27 ports + 24 quotient) were queried and use
only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. All **8,636**
recursively resolved source hashes are unchanged before/after. The author
gate is PASS; exact commands, all queries, raw logs and manifests are in
`evidence/verification.json` and neighboring files. The preliminary ports-only
gate is separately retained in `ports-only-evidence/`.

Frozen SHA256:

- `TwoKinkPorts.lean`:
  `85532e29de3a6cbb18e8b4afefa66f3154ccfde9c3ced8e2224b059270a4bcd5`
- `TwoKinkQuotient.lean`:
  `57da6f3dafe048f737f36d0cd6bac411c065851694f2cb289171ee1d32655c9a`
