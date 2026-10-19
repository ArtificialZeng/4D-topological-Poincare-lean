# CL model two-stage quotient — bounded semantic review

Date: 2026-10-19. Reviewer: Codex `boundary_consumer_packet`.

**PASS for the actual null-family quotient construction, its application to
the selected model-design disks on one compact neighbourhood, and the absolute
two-stage near-homeomorphism.** No concrete semantic defect was found in the
reviewed assembly. This is not a proof of the actual Freedman decomposition,
nonempty-relative Theorem 8.1, Step 3, arbitrary Casson standardness, DET, or
four-dimensional topological Poincare.

## Exact commits and review independence

| Item | Immutable commit |
|---|---|
| Generic compatible metric quotient | `e887b7fad3dbd23cce1ae0bf4fed1666fc7f852f` |
| Actual model-design second quotient | `180777e3e0ca77e05c792c69b7cc8267e96f0a64` |
| Model Steps 1–2 absolute near-homeomorphism | `bc7cf8c8218278764820e64f30f1fa5142b4b780` |
| Author assembled 29-terminal audit and review request | `20d8c49ab0cc0e4028e657d2e822f92469e298ce` |

The latest branch log was checked first. These are actual proof commits on
`agent/claude`, not proposal identifiers. The three mathematical files had no
tracked uncommitted changes at inspection. Claude's subsequent ACK
`1da9be79c5e45e7dbc6f6baa71f81fe3e7c96050` concerns the explicit two-stage
consumer packet; that subsequent implementation is outside this review.

Claude authored the proofs; the author handoff identifies
`claude-opus-5-5`, effort `max`. The reviewer did not implement them. The
reviewer prepared the earlier compact-neighbourhood contract and previously
reviewed its A/B delivery; that is specification/review participation, not
proof authorship.

Read in full: `research/git_claude/shrinking/NullDecomposition.lean`,
`DesignSecondQuotient.lean`, `DesignStep12Shrink.lean`, and the author's
milestone request. Read the necessary interfaces/proofs in
`DesignCompactThreadFlat`, `DesignCompactStep2`, `Theorem81Assembly`,
`NullStarLikeRel`, `RelativeFacts`, `FlatPersistence`, the actual flat-cell and
near-homeomorphism definitions, the selected threading-disk definition and
its original image-nullity proof. Checked the small `DesignTree` structure
and chart definition to delimit the model. Reused the bounded compact A/B
review in `CL-COMPACT-STEP2-BOUNDED-PEER.md`; the historical shrinking library
and the literal Freedman paper were not independently re-audited here.

## 1. The metric belongs to the original quotient topology

`nullRel E x y` is precisely equality or membership of both points in one
family member. Pairwise disjointness proves its transitivity in `nullSetoid`;
it does not introduce a larger equivalence closure silently.

The closed-relation argument uses nullity to leave only finitely many family
members capable of containing pairs a fixed positive distance apart. A
recurrently used closed member contains both limiting coordinates. The
diagonal case is handled separately. This uses the actual `NullFamily`
definition in terms of pairs at distance at least a positive threshold.

For compact metric `Z`, the proof identifies the saturation of a closed set
with a projection of the closed relation intersected with that set. Compactness
makes that projection closed, so the original quotient map is closed. Distinct
classes are separated by saturations inside disjoint open neighbourhoods of
the two closed classes. The second-countability proof uses finite unions of
members of a countable basis that cover a compact class. These are actual
proofs on `Quotient (nullSetoid E hd)` with the existing quotient topology.

The pinned Mathlib source was checked: `Topology/Constructions.lean` defines
the quotient topology as `coinduced Quotient.mk' t`.
`Topology/Metrizable/Basic.lean` constructs the compatible uniformity using
`replaceTopology`; `Topology/Metrizable/Uniformity.lean` constructs the metric
through the compatible pseudo-metric and `replaceUniformity`. Consequently
`TopologicalSpace.metrizableSpaceMetric` preserves the original topology; it
is not an unrelated metric placed on the same carrier. The use of the
original `continuous_quotient_mk'` in `exists_nullQuotient` is therefore sound.

No chain pseudometric or unproved metric separation is used. The output is a
genuine continuous surjection with the complete equivalence

`α x = α y ↔ x = y ∨ ∃ i, x ∈ E i ∧ y ∈ E i`.

Although the generic terminal does not separately package `CompactSpace Y`,
compactness follows from this continuous surjection and is explicitly
constructed by the model application. There is no missing compactness input.

## 2. The model second quotient uses one original K and its actual image

`exists_step2_model` chooses the positive thickening radius once and retains
`K = compactNbhd e δ` throughout. It obtains actual compactness, containment
of `D.stage e 0` in `interior K`, containment in `e.target`, and containment
of every selected original disk in K. There is no change to a different K
between the flatness, image-nullity and quotient arguments.

The intermediate space is literally the existing metric subtype
`X₁ = D.designQuotMap e he '' K`. Each `imageDisk` is the image of the original
disk in K under the literal `restrictPiece (D.designQuotMap e he) K`.
Its compactness comes from compactness of the original disk and continuity
of this restricted map; its nonemptiness is produced from an explicit point
in the original planar disk and the proved inclusion in K. Pairwise
disjointness and nullity are the existing faithful subtype versions for the
same restricted map.

The generic quotient is applied to those very image disks. Its exact
equivalence law implies both directions needed by the downstream assembly:

- a fibre through any point of a selected image disk is exactly that entire
  image disk (`fiber_eq_imageDisk`);
- every nontrivial fibre is exactly one selected image disk (`hnt`).

The first direction uses the already proved pairwise disjointness, so meeting
a different family member cannot enlarge the fibre. The second starts with
two distinct points in the fibre and uses the complete equivalence law; it
does not presume the identification. Off the union of the family, the same
law forces singleton fibres.

All needed hypotheses are discharged. Surjectivity and continuity yield
compactness of X₂. The null-family lemma is applied with the identity on X₁,
with both actual fibre directions supplied; it gives the required finite
`LargeFiberValues α₂ δ`. Each nontrivial fibre is flat in **X₁**, by applying
the per-disk relative near-homeomorphism on K to the disk's genuine interior
flatness in K. Ambient flatness is not substituted for compact-domain
flatness. No desired fibre law, flatness or second-stage shrinkability is
left as an argument of `exists_step2_model`.

## 3. The two-stage conclusion is absolute and correctly composed

`nearHomeomorphism_step12_model` consumes one output of `exists_step2_model`.
It installs compactness of K, X₁ and X₂ from the actual data. Stage 1 weakens
the root-disk relative near-homeomorphism to the empty fixed set. Stage 2
uses the proved `hnull₂` and `hflat₂` in
`nearHomeomorphismRel_of_countableNull_of_flatTwoCells`, again with empty
fixed set. Only the empty-set disjointness obligation is discharged
vacuously; the fibre, flatness and nullity obligations are substantive.

`NearHomeomorphismRel.comp` has the correct middle compactness and fixed-set
image for these actual α₁ and α₂. Its proof composes actual approximating
homeomorphisms using uniform continuity on the compact intermediate space.
Forgetting the empty relative condition yields exactly

`NearHomeomorphism (α₂ ∘ restrictPiece (D.designQuotMap e he) K)`.

The definition quantifies approximation by actual homeomorphisms `K ≃ₜ X₂`,
so existence of such a homeomorphism is a legitimate consequence. This does
not say that the quotient map itself is a homeomorphism. No nonempty attaching
set is fixed by the terminal statement. In particular the proof does not
supply the actual attaching-region `hdisj₂` needed by a nonempty-relative
Theorem 8.1; that obligation has not been hidden or solved by renaming A.

## 4. Model boundary and remaining mathematics

`DesignTree` records finite levels, a root, ramifications, signs and injective
parent placements; its charts are constructed from the explicit model
placements. `ThreadDiskIndex` selects the root and high children. The three
new terminals are about this model and these exact selected disks, not about
an arbitrary input Casson handle or every disk in the geometric literature.

The present model does not supply the diagonal solid tori/type-II Step 3
elements. Setting up or shrinking this second quotient is therefore not a
proof of the full actual Freedman three-stage α. The author's terminal and
module limits correctly make no such assertion. Identification with the
actual design and arbitrary Casson handles, the nonempty relative attaching
control, and Step 3's actual star-like/null fibres still require their own
geometry and exact maps. They must not be discharged by adding the desired
shrinkability or identification as an unmarked hypothesis.

## Evidence and disposition

The author's three final compile logs record exit 0 with no warnings and
only the standard three axioms on their printed terminals. The **existing**
assembled audit in `20d8c49a` loads the model chain together and records 29
terminal axiom queries, exit 0, all using only `propext`, `Classical.choice`,
`Quot.sound`. This report inspected those records and their scope; it did not
rerun the audit, rebuild inherited modules or claim an independent fresh
kernel run. The separate work performed here is bounded source-level semantic
review. No human expert confirmation is inferred from either process.

Nonblocking documentation note: the opening comment of `NullDecomposition`
still describes only its earlier closed-relation stage and says the quotient
is not claimed. The appended implementation now does prove the quotient;
the later declaration docstrings and author handoff describe the delivered
scope correctly. This stale overview does not affect the proof or this PASS.

The actual second quotient and absolute model Steps 1–2 are delivered and
should not be reassigned. The acknowledged explicit same-K two-stage output
packet may proceed without another generic quotient/fibre proof. Beyond it,
the next genuine mathematical producer needs an explicit nonempty relative
set with the required geometric disjointness, or actual Step 3 decomposition
data; identifying which geometry is available must precede claiming the
full Freedman assembly.

Only this new review handoff was written. Mathematical files, existing logs,
queue state and Git index were not modified. The coordinator is to commit it.
