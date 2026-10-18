# Independent review: actual finite-kink children attachment

**PASS. No semantic defect or required correction found.**

Reviewer `supported_avoidance` read all three complete frozen sources and their
actual constructions. The reviewer did not author or edit these three sources.
No frozen, canonical, or dependency source was modified during this review.

## Checked sources

| Source | SHA256 | Public queries |
|---|---|---:|
| `FiniteOuterCoordinates.lean` | `14943049bf798332a540bbd4c0722a22306f16de1ea3b4640431dc240a91e102` | 10 |
| `FiniteKinkMarkedAttachment.lean` | `4a8eed6bbacf28aeceadcfb57e523cf9554e52b14322847975d75165567d2712` | 23 |
| `FiniteKinkChildrenAttachment.lean` | `e152d4bd5cdac0281f898c66d0bc63d0a38d33c96f74c6f5799a5a809d3b9df7` | 22 |

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
All three complete sources were independently compiled into this review's
`objects/`: exit 0, empty diagnostics, zero warnings. All **55** public axiom
queries passed using only `propext`, `Classical.choice`, and `Quot.sound`.
The declaration scanner strips leading whitespace as well as comments, so the
indented `coreDisk` definition and all named instances are included.
No forbidden proof tokens or unresolved imports were found. All source freeze
hashes matched before and after the run.

The actual import-header closure has **5090 source files**. Together with all
project/package configurations, 11 independent dependency objects and their two
peer verification records, **5136 hashes** were tracked unchanged. Exact
commands, declarations, source lists, object hashes and compiler search paths
are in `evidence/verification.json` and adjacent evidence files.

## Independent dependency lineage

The seven tube-construction dependencies were loaded from
`research/finite_kink_generator_tubes_peer_review/objects`, whose root review
passed 7 full sources and 90 public queries. The four positive circle-homotopy
dependencies were loaded from
`research/finite_kink_tube_generators_peer_review/objects`, independently checked
by this reviewer with 4 full sources and 42 public queries. Both peer records
were checked for PASS, exact counts, and exact live source hashes.

The compiler search path used this review's fresh three objects plus those
independent 7+4 objects and canonical/official package paths. No object produced
by the author of this three-source batch, nor an author object from either
raw dependency batch, was used. Precise hashes of all 11 dependency sources and
objects are recorded in this review's verification JSON.

## Semantic review

1. **Variable-radius outer marking coordinates.** `circleCoordinate n` uses the
   actual radius `FiniteKinkPorts.outerRadius n`, which is positive for every
   natural count, including zero. Sphere scaling, the complex unit phase circle,
   and the explicit additive circle homeomorphism are composed with their
   genuine inverses. `torusCoordinates` also scales the entire normal disk to
   the actual parent's chosen positive tube radius. Its normal-zero formula is
   proved, not an attaching-mark convention supplied as a hypothesis.
2. **Actual source cell and boundary.** `sourceCell n` is a constructed
   homeomorphism from the standard closed two-cell to the actual source disk,
   with explicit complex orthonormal coordinates and radial inverse. Its norm
   bounds, both inverse equations and both continuities are present. The
   boundary parameter has exactly the outer radius and agrees with the same
   circle-coordinate normalization. `coreDisk_boundary` is the actual finite
   core map's outer-circle formula; it does not posit a filling or an embedded
   core disk. Self-intersections of a core map do not obstruct it being a
   continuous filling disk.
3. **A genuine dependent-family adjunction.** The trace is
   `Sigma i, OuterTorus (count i)` and the children are
   `Sigma i, Space (sign i)`. The count and sign dependencies are preserved in
   all maps and subtype transports; children are not silently replaced by a
   common block. `childMark` is injective by its retained Sigma index and the
   actual closed outer marking. `parentMark` is injective from the explicit
   family injectivity and pairwise disjoint images. Both are continuous by the
   sum topology. `Space` is literally their ordinary adjunction quotient.
4. **Separation, compactness and embedded copies.** Finite indexing and actual
   compact blocks/traces give compactness by the surjective quotient map.
   Hausdorffness and closed embeddings of the parent, full Sigma of children,
   and each child are derived from the actual adjunction separation theorem,
   not included in input records. Different child images remain disjoint by
   injectivity of the whole Sigma inclusion. Its cover theorem is the genuine
   quotient-representative cover.
5. **Protected old open regions.** The exact preimage of *every* image subset
   of a protected old region is proved to be the single parent Sum branch.
   A hypothetical child representative would give an actual attaching trace
   in that disjoint region. The parent branch uses actual lower-inclusion
   injectivity. The complete preimage equality, rather than just pointwise
   injectivity or an assumed neighborhood, yields openness by the quotient
   topology. This lemma has only its stated trace-disjointness assumption.
6. **The actual parent and one child per actual generator tube.** `attachMap`
   composes the corresponding actual parent tube with the independently sized
   child's full outer-torus coordinates. Closed embedding and disjointness use
   the proved actual tubes. The actual `Next` is the dependent-family quotient;
   `nextTopology` is a reducible alias of its inferred quotient topology, not a
   separately chosen topology. Actual compactness, Hausdorffness and embeddings
   then follow from the generic quotient results.
7. **Actual disk fillings, pointwise boundary agreement and circle nullity.**
   `childCore` is the actual chosen child's core disk in its Sigma branch.
   `childCore_boundary` proves its trace equality for each boundary point.
   `coreFilling` maps that disk into the actual attachment quotient. Its boundary
   equals the actual included parent tube-center circle at exactly the existing
   `boundaryCircleHomeomorph` parameter. The nullity theorem first uses the
   actual disk filling and then explicitly cancels that boundary homeomorphism.
   The final canonical-circle nullity postcomposes the already-proved positive
   *free* tube/core homotopy with the parent inclusion and uses the correct
   inverse direction to transport nullity. It makes no fixed-basepoint claim.
8. **Zero counts and independent signs.** Parent count zero has no indexed
   attachments or circle assertions, as `Fin 0` is empty. Any selected child's
   own count may independently be zero: its outer radius is still positive and
   its actual core disk still supplies the required filling. Neither a positive
   child count nor constant sign choice was introduced. All nonzero counts and
   independently varying child signs are handled by the same dependent maps.

## Exact scope

This batch constructs the actual finite-family attachment of independently
sized finite-kink child blocks to the disjoint actual parent tubes, proves its
compact/Hausdorff quotient and embedded copies, and proves free nullity in that
quotient of every included actual tube center and specified canonical core
circle. It does **not** state whole-parent-map nullity, simple connectivity of
the new space, a new free-group basis, a manifold atlas for the attachment,
preferred or zero framing, or any infinite Casson-handle/Poincare recognition.
None of those conclusions is smuggled into the hypotheses.

Reproduce: `python3 research/finite_kink_children_attachment_peer_review/verify.py`.
