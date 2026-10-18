# Actual finite-pair consumer and the reusable disk

The original theorem and arbitrary geometric Casson-handle standardness remain
unproved. This record prevents the finite Casson branch from repeatedly
reconstructing a weaker page or spanning circle.

## Same original finite filling

For each `sign : Fin 1 → Bool`, the full finite target uses the existing
`FiniteSingleCancellation.Filled sign`. The desired homeomorphism to a standard
compact 2-handle must carry the entire corrected retained attaching-solid-torus
range to the standard attaching-solid-torus range, including all normal-disk
edge points. A statement only on the normal-zero center circle is insufficient.
Setwise pair existence comes first; a stronger prescribed pointwise marking or
preferred framing must be proved separately if a later consumer requires it.

## Already constructed in the older branch

`research/core_framed_tube_bridge/GeneratorFiniteSpanningDisk.lean` contains:

- `finiteCompressionHomeomorph`: the actual complete compression quotient is
  homeomorphic to `HandleDisk`.
- `finiteSpanningDisk`: a continuous closed embedding of that closed disk into
  the actual sphere in the selected ball coordinates.
- `finiteSpanningDisk_originalOuterCircle`: the value on EVERY original
  retained center parameter equals its image under the actual finite filling.

The sphere coordinate homeomorphism is
`GeneratorCompressionSphere.finiteBallCoordinates`, whose domain is the SAME
original `Filled sign`. It uses `GeneratorFilledRadiusChange.finiteToSmallFilled`
followed by cancellation in the smaller-radius model. The relative radius
change preserves the WHOLE original outerMark and correctedMark. Its strip and
radius conditions are all proved in the finite consumer. It need not be
definitionally equal to the older `FiniteSingleCancellation.cancellationBall`
to solve the setwise pair existence problem.

`GeneratorSeifertSurface` already supplies the outer annulus and exact tube
intersection. `GeneratorWholeCompressionDisk` uses a complete compact
three-piece cover and all cross fibers, not Euler characteristic or an assumed
disk-recognition certificate. Read the precise comparison in
`older_compression_reuse_audit/REPORT.md`.

Author verification is present for 4 surface sources/57 queries, 6 compression
sources/115 queries, 1 disk source/12 queries, and 28 whole-disk sources/440
queries. Independent verification of the full 39-source chain has now passed
in `older_compression_peer_review`: all 39 source bodies and 88 private helpers
were read, all 39 sources freshly compiled without diagnostics, and 625
declarations (including the extra `Quad.mk` constructor) passed the axiom
check. The 12 other normalization/cancellation prerequisites are recorded
reused caches, not additional new whole-source independent checks.

## Current missing geometry

The coherent open normal neighborhood of the ENTIRE original disk, including
all seams and its boundary, is now independently accepted as recorded below.

1. A same-sphere ambient homeomorphism controlling the whole retained solid
   torus, with an actual inverse. A spanning disk alone is not used as an
   unproved ambient unknotting theorem.
2. Any relative normal marking required by the ultimate finite cancellation
   consumer, then arbitrary finite-family and infinite geometric Casson
   realization. No preferred framing is inferred from H1 rank.

Round six has now independently passed four fresh sources and all 58 public
queries in `casson_cap_round6_peer_review`. It constructs real ambient S3
charts covering BOTH complete old caps, every cap-parent seam and the adjacent
parent ribbons. In each chart, membership in the ENTIRE old disk is equivalent
to the last coordinate vanishing. The normal points have norm exactly r;
the complete closed cap boundary is inside the chart's open radius-two disk.
These are actual charts obtained from the product embedding and invariance
of domain, not an assumed local-flatness certificate.

A7 has independently passed seven complete sources and all 71 public queries
in `casson_page_round7_peer_review`. It covers all original outer-boundary
points, the entire outer annulus including the rim, and the strict local and
outside regions. Root's `casson_port_charts` adds actual charts across both
complete closed port circles, with the original outside graph as an explicit
consumer; its four sources/all31 have author and independent fresh PASS in
`casson_port_charts_peer_review`. These charts test the entire old disk in the same sphere.

`casson_whole_cover` now has author and independent fresh2/all8 PASS for the exhaustive
actual quotient/closed-tube region classification and `every_disk_point_flat`.
The latter constructs a plane or half-plane chart at EVERY old-disk point,
including cap seams, both ports and the original boundary. Its independent
gate is complete in `casson_whole_cover_peer_review`, with frozen source hashes
rechecked by root. It has not supplied a global product.

The next producer is a coherent whole-disk normal neighborhood, then the same
original full-torus pair. A boundary constraint matters: a product D2 × R
cannot be an open embedding into S3 at the disk's edge. A genuine ambient
neighborhood of the entire original disk needs a base surface extended past
that edge (or a precisely specified relative ambient setting). The existing
outer half-plane charts supply local extension data. The global enlarged base
has now been constructed and independently checked in `casson_disk_extension_peer_review`
(three sources, 29 public declarations): the old disk is fixed pointwise and
lies strictly inside the enlarged disk, whose complete retained-torus
intersection is also proved. Normal coherence was still missing at that stage; the later accepted open-neighborhood producer below closes it.
No `IsBicollared` hypothesis is
silently inferred from the present plane/half-plane disjunction. Any varying
radius family must have proved joint continuity, not separately chosen old
existence witnesses.

The whole original closed torus can now be compressed into any open
neighborhood of its center circle by an actual homeomorphism of the same S3.
`casson_outer_shrink_peer_review` independently checked four sources and all
20 public declarations, including pointwise scaling of every closed normal
parameter and identity outside the thick torus interior. This supplies the
size-control step once the actual disk neighborhood is available; it does not
identify the compressed torus with a standard one or prove its framing.

## Duplication correction on 2026-10-17

Round four's six-source actual page construction passed independent review
(31 public declarations). It proves a genuine embedded quotient and the whole
original real-annulus containment, but is weaker than the older disk chain.
Its results are mathematically valid; their module count is not new critical
path completion. Root's two newly compiled outer-annulus modules are parked
for the same reason.

Round five was intentionally interrupted after the reuse audit identified the
overlap. Its unfinished source/logs are preserved; its exit code is not a
mathematical failure. The previous working statement that no actual finite
compressed disk had been constructed was inaccurate: independent acceptance
was missing, not the author-checked construction. The current register is
corrected accordingly.

The actual whole-original-disk normal product now has author and independent
fresh10/all100 PASS in `casson_normal_product_peer_review`. It constructs the
positive real normal interval and a joint closed embedding into the same S3;
the zero slice is pointwise the old finiteSpanningDisk sign on its entire
original HandleDisk. No normal product/framing certificate is an input. The
independent report explicitly distinguishes this from a neighborhood at the
old disk edge. The separate three-source expanded-disk/open-neighborhood
producer now has author and independent fresh3/all25 PASS in
`casson_normal_neighborhood_peer_review`. Its actual endpoint takes only the
original sign data and constructs an open embedding from a genuine E3 open
set containing the entire old disk, including its edge, with pointwise exact
zero slice. All cross-time fibers and enlarged-disk seams are proved.

Root has also proved the actual whole-disk ambient straightening consumer in
`casson_normal_cell` (author and independent fresh1/all10 PASS in
`casson_normal_cell_peer_review`).
It reuses the existing canonical WholeChartStraightening theorem and gives
an exact formula for EVERY old disk point under a homeomorphism of the same
S3. It does not yet identify the whole retained marked solid torus. The next
producer must retain all normal-disk parameters and justify their inclusion
in the same chosen whole-cell chart; a radius bound only for the disk cannot
be silently extended to the torus.


## Whole corrected torus now inside the same actual cell

`casson_torus_coordinates_peer_review` has independent fresh3/all5 PASS.
The actual neighborhood N is selected before all small transverse V, the full
normal-coordinate inverse C is constructed on the original closed disk,
and the exact finite corrected phase cancels the actual page phase. A real
same-S3 shrink sends every original corrected-torus parameter into this SAME N.

`casson_torus_cell_peer_review` has independent fresh1/all6 PASS. The compact
tube lemma constructs ONE V around transverse zero after N/tau/R/H are fixed.
All normal-edge parameters then lie strictly in the actual chosen chart cell.
The composite ambient homeomorphism gives a full pointwise lower-hemisphere
formula for the original corrected retained solid torus. The explicit normal
map depends only on the original normal parameter, not longitude.

The current missing finite-pair step is genuine ambient comparison with the
independent canonical StandardKirbyReference tube. The active consumers are
an exact sphere-product normal profile and a compactly supported planar
correction lifted through that sphere product chart. Existing planar-germ
source theorems are being reused subject to actual compiler compatibility;
a read source contract alone is not recorded as a compiled producer.

## Accepted whole torus profile and explicit standard pair

The actual original corrected torus now has a sign-only, independently checked same-S3 product read (`casson_torus_profile`): a continuous injective normal profile Q on the entire original closed normal disk with norm strictly below one and the exact original longitude. Continuity is obtained from the genuine embedded torus slice, not an unjustified global inverse-chart assumption. Nonzero longitudinal radius follows from full embedding; its positive sign follows from connectedness and the explicit value at zero. Q(0) need not be zero.

`casson_standard_handle/StandardMarkedBall.lean` is independently accepted: the actual canonical equal-radius closed-cross radial homeomorphism maps D²×D² to B4 and the whole standard attaching region exactly onto the standard sphere tube of radius sqrt(1/2), including the normal rim. Its inverse coordinates are phase(theta) and w/height(w); no unchanged-normal-parameter claim is made. This is the actual standard-model consumer, not an existential unmarked ball recognition.

The remaining finite-pair connection is now precise: construct actual same-S3 normalization of the whole original torus at any target radius 0<r<1, take r=sqrt(1/2), extend to B4, and compose with the original `finiteBallCoordinates sign` and this marked standard ball. `casson_finite_standard_pair` is implementing this connection; no original-pair completion is claimed until the actual sphere producer is consumed and independently checked. Arbitrary Casson standardness and DET remain open obligations.

## Subsequent acceptance and current infinite-stage work — 2026-10-18

The preceding finite-pair obligation is now discharged for the actual one-kink, zero-child-filled corrected model, for either sign. `casson_finite_standard_pair_peer_review/evidence-independent-fresh4-r3/verification.json` independently accepts all four complete sources and all 19 public declarations. The resulting homeomorphism to the original-radius bidisk preserves every original attaching parameter, including the entire closed normal rim.

`casson_marked_family_peer_review/evidence-independent-fresh5-r2/verification.json` now independently accepts all five complete family sources, 66 public declarations and all 34 nonpublic generated/helper declarations. The actual finite child replacement works for any finite parent count, where every child is the proved one-kink filled block. The target uses the original explicit parent attachment maps, with the parent fixed pointwise. This yields an original marked pair for a one-kink parent with one-kink filled children. It does not establish arbitrary-parent cancellation or identify the older chosen raw tubes.

The active infinite-stage work is now `casson_geometric_control` and `casson_decomposition_ends`, tied to Freedman's Theorem 5.1, printed pp.394–397. The former has three full sources compiling: exact branch-limit realization, a whole-space extension including continuity from the complement, and the existing arbitrary LevelTree consumer. Its geometric nested regions and compatible complement homeomorphism are explicit inputs. The latter constructs the actual quotient for nondegenerate branch intersections; the original Whitehead-type regions must NOT be assumed to shrink to singletons. Neither constitutes a proof of the geometric-control producer, design shrinking, or arbitrary Casson standardness.
