# Independent review: actual enlarged disk

**FINAL PASS.** Root independently read all 533 lines of the three frozen
sources, including every one of their 19 private helpers. An independent
fresh build in session 68973 completed exit 0: three entire sources with
empty diagnostics, all 29 public declarations queried, only `propext`,
`Classical.choice`, and `Quot.sound`. The compiled module census matches the
29 source declarations exactly; there are no extra generated public entries.

The independent run excludes both author object directories. It reuses the
four relevant independent A7 objects and matches every remaining old source,
selected object and loader sidecar against A7's frozen cache provenance.
There are 6,292 real recursive source headers including implicit Init;
54,770 tracked source, cache and control hashes remained unchanged.
No source repair or change was necessary.

## Mathematical review

`NegativeOuterAnnulus.lean` constructs an actual continuous annulus in the
same S3 through the entire original `finiteOuter sign`. Its normal parameter
is `-t * (normalRadius/8) * surfacePhase`, with t in the full closed unit
interval. Whole-torus injectivity recovers the longitude; the positive
depth and normal norm recover t. The whole old-disk intersection theorem
forces t=0 by comparing this nonpositive coefficient against the old
nonnegative radial-annulus coefficient. It uses the ENTIRE old disk and
keeps its zero seam, not a selected interior piece.

The boundary parameter equation is proved from the same original disk's
recognition homeomorphism and cancellation coordinates. The cross-fiber
theorem recovers both t=0 and the exact original disk boundary parameter.
The final positive-annulus formula likewise computes the old recognition
map on its actual outer quotient piece, retaining the full closed t interval
and the precise intrinsic base coefficient `(1-t/4)/3`.

`ExpandedDisk.lean` uses the literal closed complex disk of radius 33/32.
Its two closed pieces, norm <=1 and norm >=1, cover that source. The inner
piece is the original disk, and the outer piece is the negative annulus
with longitude `3*z/norm z` and time `32*(norm z-1)`. The denominator is
positive on its entire source. On the complete common circle norm=1,
the exact old boundary equation gives pointwise agreement. The existing
closed-cover gluing theorem therefore gives a continuous map on the entire
enlarged disk with its actual subspace topology.

Injectivity is proved in all four inner/outer cases. The mixed cases use
the already proved whole cross-fiber theorem, and the outer/outer case
uses both inverse coordinate identities. Compactness and Hausdorffness
give a closed embedding into the SAME S3. The old disk is preserved
pointwise, and every old base point lies strictly inside the new base.
The image is exactly the union of the entire old disk and the entire added
annulus. No disk recognition, clean intersection, or embedding conclusion
is assumed as new input.

`ExpandedDiskBoundaryCharts.lean` reads the enlarged image on the ENTIRE
original closed solid torus: its signed radial coefficient ranges exactly
over [-1/8,1]. Both directions retain the normal rim and split the negative
and nonnegative coefficient cases correctly. The actual original ambient
chart then gives the whole-image equation `v=0` and `u>=-depth` on its
entire source. All new annulus parameters remain strictly inside the old
chart box because depth is normalRadius/8, below normalRadius/4.

At the original seam, an open restriction with u>-depth removes the
irrelevant lower bound, giving a genuine plane chart. At the new outer
edge, translation by depth gives a genuine half-plane chart with boundary
coordinate exactly zero. These are open partial homeomorphisms of the same
ambient S3, not charts on a replacement or detached abstract disk.

## Limits

The bundle does not construct a coherent global transverse product,
independently classify every intrinsic boundary point, or assert native
`IsBicollared`. It gives actual local charts at the old seam and new edge,
not a new all-points chart cover for the expanded disk. Full normal
coherence and the later retained-torus pair/framing comparison remain
separate obligations. No Casson standardness, DET, proper five-dimensional
product, original four-dimensional theorem, or website submission is claimed.

Primary evidence: `evidence/verification.json`, `compiled-declarations.json`,
`AxiomAudit.log`, real header/cache inventories, and before/after hashes.
The author sources and their source-freeze hashes were unchanged throughout.
