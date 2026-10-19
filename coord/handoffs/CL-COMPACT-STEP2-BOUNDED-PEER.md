# CL-COMPACT-STEP2 — bounded assembled semantic review

Date: 2026-10-19. Reviewer: Codex `boundary_consumer_packet`.

**PASS for the compact-neighbourhood flat-disk/image milestone.** The task is
already delivered; do not assign its construction again. The actual second
quotient and its fibre identification are still separate unproved obligations.

## Immutable delivered work

| Item | Commit |
|---|---|
| Delivery A: produced compact K, core in its interior, original disks flat in K | `b1ab48ecc0664d622d439f5b23e194d88385d660` |
| Delivery A handoff | `0dbc5bd00fd9da162871870109ea46c9c363a811` |
| Delivery B: literal restricted map, relative approximation, compact image flatness | `0d5448f46df9c6a922aadc260ed07ae05da08a20` |
| Delivery B handoff | `dd276783852b5794b9c88098096e567e9cc619e8` |
| Second-quotient proposal | `bca09740e442b70a9433a4f7b8dc3cf0366ff9f2` |
| Generic closed null relation and its disjoint-family setoid | `37c5fc6aa2c3fca0bfa49b664b381740b4081f50` |

Proof authorship is Claude; the handoffs identify `claude-opus-5-5`, effort
`max`. The reviewer specified the earlier task contract but did not implement
these proofs. This review covers the assembled A/B semantic obligations and
the new proposal's producer boundary, not the whole historical shrinking library.

The latest ten branch commits, the named source files, the relevant strengthening
diff, handoffs and small compile/axiom logs were inspected. The named mathematical
files had no tracked uncommitted modification at inspection. No source was
edited, no hash census or rebuild was run, and no new task/worker was started.
Root is to commit this review; the reviewer did not stage it.

## Why the compact flatness conclusion is genuine

1. **K is constructed.** `compactNbhd e δ` is literally
   `e '' Metric.cthickening δ (solidTorus 2)`. The positive radius and containment
   of its closed thickening in the original chart source are produced by
   compactness, rather than supplied as residual inputs to
   `exists_compact_thread_neighborhood` or `exists_compact_thread_flat_images`.
   Compactness is proved in the proper model `Ambient` and transported using
   `e.continuousOn`; properness or compactness of arbitrary X is not assumed.

2. **The core lies in the interior.** `D.stage e 0 = e '' solidTorus 2` lies in
   the open set `e '' thickening δ (solidTorus 2)`, which lies in K. This gives
   the actual `D.stage e 0 ⊆ interior K`, and K lies in `e.target`. The root disk
   consequently has room around its entire boundary in this enlarged space.

3. **Flatness is in K, not merely in X.** The strengthened
   `exists_flatChart_subset` constructs an open embedding of the entire E4 whose
   standard planar closed disk image is exactly the original chart plane disk,
   with its entire range in a prescribed open chart region. For high children,
   the region is `F.source ∩ χ ⁻¹' thickening δ (solidTorus 2)`; its openness and
   original-disk containment are proved. `isFlatTwoCell_subtype` then constructs
   the codomain-restricted embedding into K and proves openness there by the
   actual identity between each image and a subtype preimage of an open ambient
   image. It never assumes that inclusion of a closed K is an open embedding.
   Both root and high-child cases retain the original selected disks.

4. **The producer strengthening preserves the original theorem.** Commit A
   strengthens `ChartPlaneFlat` by exposing range control; the previous
   `isFlatTwoCell_chartPlane` statement remains as the `V = e.source` corollary.
   Its existing consumer was recompiled in the delivered evidence. The changed
   proof continues to use the original exact planar-disk image, not a smaller
   disk or a changed definition of flatness.

## Literal quotient restriction and actual image space

`restrictPiece π K` is the existing function
`fun x : K => ⟨π x, mem_image_of_mem π x.property⟩`, with codomain the subtype
`π '' K`. Here π is the original `D.designQuotMap e he` throughout.

`nearHomeomorphismRel_threadDisk_on_compact` uses the already-proved
`nearHomeomorphismRel_restrictPiece` directly: the root uses the original
defining sequence and root-disk shrinking; high children use its `shiftAdd`
sequence and `shrinksInside_rel_disk`. Every stage is shown to lie in K by
`stage_subset_stage_zero` followed by the actual core containment. Using this
off-free theorem instead of `nearHomeomorphismRel_restrictPiece_off` is valid
because the requested terminal fixes the disk only. It does not restrict an
arbitrary ambient homeomorphism and silently assume that its image is `π '' K`.

Finally `NearHomeomorphismRel.image_flatTwoCell` is applied between K and the
actual subtype `π '' K`. The conclusion is therefore interior flatness of
`restrictPiece π K '' {x : K | ↑x ∈ D.threadDisk e i}` in that actual compact
intermediate space. The accompanying nullity/disjointness are faithful subtype
transfers of the already-proved original family and fibre uniqueness.

## Evidence and acceptance scope

The delivered A/B compiler logs and exact-contract audit examples in
`research/git_claude/shrinking/design-compact-step2-build/` report official
Lean 4.35.0, exit 0, with no warnings/errors. Printed terminal axiom queries
contain only `propext`, `Classical.choice`, `Quot.sound`. The exact contract
examples have only original D, metric X, chart e and source containment he;
there is no added desired-flatness or desired-relative-approximation premise.

These are the author's recorded builds/axiom queries; their label “independent
audit” by itself is not evidence of a distinct-model mathematical review. The
source-level assembled semantic check recorded here is the separate review.
No concrete discrepancy warranted another compilation. This PASS does not
claim a fresh independent rebuild or a human literature certification.

## Exact remaining consumer; do not hide the second quotient

For the produced K set

- `X₁ := D.designQuotMap e he '' K`, with its existing subtype topology/metric;
- `πK := restrictPiece (D.designQuotMap e he) K`;
- `E i := πK '' {x : K | ↑x ∈ D.threadDisk e i}`.

A/B prove flatness, nullity and pairwise disjointness of these actual E i. They
do **not** construct `X₂` or `α₂ : X₁ → X₂`. No second-quotient fibre assertion
was assumed in the A/B proof; it remains absent rather than hidden. The next
real producer must construct a compatible metric quotient topology and prove

`α₂ y = α₂ y' ↔ y = y' ∨ ∃ i, y ∈ E i ∧ y' ∈ E i`.

It must then identify every nontrivial fibre with an original E i, and every
nonempty E i with the corresponding fibre, before the existing image flatness
can supply `theorem81_assembly.hflat₂` and the null-family API can supply hnull₂.
Compactness/closedness/nonemptiness of the actual E i should be discharged from
the delivered flat chart and compact-carrier data, not silently added as final
design-level hypotheses. The chosen relative attaching set and hdisj₂ remain
separate obligations, as do Step 3, identification with Freedman's actual α,
arbitrary Casson standardness, DET and the original project theorem.

## Current Claude producer boundary

At `37c5fc6a`, `NullDecomposition.lean` proves `isClosed_nullRel` for any null
family of closed subsets of a metric space, and defines `nullSetoid` for
pairwise-disjoint members with proved equivalence laws. The closed-relation
proof uses positive separation of the two limiting coordinates, finitely many
large family members, and recurrence in one closed member. This is relevant
new generic work and is disjoint from DeepSeek's nullity-transport APIs.

It does not yet provide the quotient type/topology, Hausdorffness, second
countability, compatible metric, continuous-surjective quotient map, or final
fibre law. Proposal `bca09740` explicitly says that the remainder awaits task
registration. Resume/assign that next producer, not compact-neighbourhood
flatness or the already-committed closed-relation lemma.

One non-blocking correction to the proposal's explanatory counterexample:
for a fixed family, strictly shortening every complementary Cantor interval
leaves a positive total length deficit, so that wording does not establish
zero chain distance. Use instead the **closures of the complementary intervals**
of the standard Cantor set. They remain pairwise disjoint and null; allowing
free jumps across all gaps through level n leaves total ordinary travel
`(2/3)^n`, while 0 and 1 share no member. Thus the warning that an unproved
chain pseudometric can identify extra points is sound. This prose correction
does not affect A/B or `isClosed_nullRel`, and need not delay the quotient-
topology/metrization route.
