# LEAD-R16-CX-H1-I4 handoff

Scope `research/git_codex/lead_h1_i4_chain_r16_cx`. Start UTC 19:25:45. T1 recorded UTC 19:35:02. The paired lane was excluded.

## Deliverables

- T1. [LANE_STATUS.md](LANE_STATUS.md) and [CHAIN.md](CHAIN.md) contain the exact declaration inventory, role and size of each statement, and a local source audit for excision, long exact sequences, Hurewicz and finite generation.
- T2. [I4XStatements.lean](source/I4XStatements.lean) freezes the new chain. [I4XReduction.lean](source/I4XReduction.lean) proves `Poincare4D.H1.Handle.I4X.i4GeometryWR21_of_leaves`. Official receipts [statements](build/I4XStatements-001.json) and [reduction](build/I4XReduction-001.json) both show exit 0.
- T3. [I4XCollar.lean](source/I4XCollar.lean) proves `collarExcisionLeaf_holds` without a leaf hypothesis. It is the inclusion map from the literal minus pair of the actual tail to the ambient pair, in degree two, with a compact positive-width frontier buffer. [Official receipt](build/I4XCollar-001.json).
- T3. [I4XSurgeryExcision.lean](source/I4XSurgeryExcision.lean) and [I4XTracePush.lean](source/I4XTracePush.lean) prove `controlledSurgeryExcisionLeaf_holds` and `controlledTracePushLeaf_holds`. These apply to every result of the selected batch under the original inputs `h ≤ b` and `originalTail R h ⊆ X`. Those inputs give compactness of the output frontier and the compact side. [Surgery receipt](build/I4XSurgeryExcision-001.json) · [Trace receipt](build/I4XTracePush-001.json).
- T3. [I4XPreservation.lean](source/I4XPreservation.lean) proves `invUpTo_three_cocoreSkeleton` and `preserveLeaf_of_cocore_removal`. [I4XCompactSide.lean](source/I4XCompactSide.lean) reduces compact-side excision to a relative side buffer. [I4XCompactFinite.lean](source/I4XCompactFinite.lean) proves finite `H₀` of the actual compact intersection and reduces the pair's finite generation to absolute degree one. [I4XDiskGeneration.lean](source/I4XDiskGeneration.lean) splits disk generation using the actual pair long exact sequence. [I4XCoreBoundary.lean](source/I4XCoreBoundary.lean) proves the closed-embedding property and identifies the actual core's full relative boundary. All have official exit 0.
- [I4XFinal.lean](source/I4XFinal.lean) proves `i4GeometryWR21_of_remaining_leaves`. [Official receipt](build/I4XFinal-001.json).
- [I4XAudit.lean](source/I4XAudit.lean) checks the exact target and theorem types. Its 256 declaration roots have closure axioms `propext`, `Classical.choice` and `Quot.sound`. The audit includes all 21 proof modules and the frozen goal, H1 consumer and handle-model producer. Two shared generated names are counted in the object enumeration. [Official exit 0](build/I4XAudit-001.json) · [Log](build/I4XAudit-001.log).

The selected sufficient route uses a single finite batch of index-two subtractions, with interior or mixed minus-side placements. The existing `handleNeatTargetR2_holds` supplies a nonempty result type for that batch. The proof retains the frozen Q4 input and the quantifier over every result. The existing R2.1 reduction supplies the parity-preserving stage selection `n ↦ n + 2*d`. The downstream consumer still requires I2, I3, I5 and `stagesMeetFrontier R`.

## Remaining mathematical inputs

The seven hypotheses of `i4GeometryWR21_of_remaining_leaves` are open.

| Hypothesis | Exact source and remaining work |
|---|---|
| `CompactSideBufferLeaf R` | [I4XCompactSide.lean](source/I4XCompactSide.lean). Build a closed side collar within the actual compact sublevel, compatible with the corner at the neat frontier. Its retreat must fix the selected side and cover an interior neighborhood of the compact intersection in the actual ambient base. |
| `CompactSideAbsoluteFiniteLeaf R` | [I4XCompactFinite.lean](source/I4XCompactFinite.lean). Prove finite generation of the compact neat side's absolute `H₁`. A finite good cover or a finite CW model of the actual compact sublevel is a sufficient geometric input. |
| `AbsoluteDiskImageLeaf R` | [I4XDiskGeneration.lean](source/I4XDiskGeneration.lean). Show the relative images of absolute degree-two classes are in the span of actual disk maps. |
| `ConnectingDiskImageLeaf R` | [I4XDiskGeneration.lean](source/I4XDiskGeneration.lean). Show the whole degree-one inclusion kernel of the full minus boundary is covered by the connecting images of actual disk classes. |
| `BatchRealizationLeaf R` | [I4XStatements.lean](source/I4XStatements.lean). Produce embedded subtractive representatives with appropriate placement, pairwise disjointness, a uniform lower depth and an open support in the original band. |
| `CorePairH1Leaf R` | [I4XStatements.lean](source/I4XStatements.lean). The individual model groups are zero by `localCoreH1_subsingleton_of_index`. `corePairH1Leaf_of_attachment_excision` reduces the finite-union step to `CorePairAttachmentExcisionLeaf R`, with the sum of the actual degree-one core inclusions. [Local model receipt](build/I4XLocalCoreHomology-002.json) · [Attachment reduction](source/I4XCorePair.lean). |
| `CocoreRemovalPreserveLeaf R` | [I4XPreservation.lean](source/I4XPreservation.lean). Transfer Inv1–3 from the actual union with cocores to the retained tail for all `HandleResultR2`. |

The lead's main route decisions concern I4b and I4d. Inv3 controls paths with endpoints on the selected side tail. Q4 gives a frontier point in each selected side component. A component of the full minus boundary can contain a frontier component disjoint from that side. The usual relative Hurewicz input needs a separate argument here. For a general pair, an annulus relative to its two boundary circles illustrates the problem: the difference of the two boundary classes lies in the inclusion kernel, while each extends nontrivially to the annulus, so disk maps have zero image. The annulus example concerns general pairs. Applicability of that obstruction to the frozen tail is open.

For I4d, the approved result record gives individual cocore embeddings and the two trace retractions. It has no pairwise-disjointness field on the cocores. The compiled retraction to the skeleton works with the existing record and the actual compact support. A general-position proof for the removal must handle that exact record. Whether the existing quantifier can be controlled by the supplied geometry is a decision for the lead.

`I4XGeneration-001.log` contains a single unused-tactic lint at the harmless `change x = y` in the side-retraction proof. Source, object and environment hashes for every accepted build are recorded as verified in [PROGRESS.md](PROGRESS.md).

The round deliverables are bounded proof engineering. `i4GeometryWR21 R`, H1 and the original four-dimensional topological Poincaré theorem remain open.

## Continuation 2

Start UTC 20:50:30. The paired scope was read for the continuation. Its
`I4CObstruction.not_seqProg_i4Allowed_of_clopen_obstruction` applies to the
frozen program. The lead-created [continuation environment](continuation2/environment/environment.json)
imports the paired I4 object, the I3 mixed-placement impossibility, and the
first-run objects. The first-run receipts are preserved.

- T1 reduced. [I4XAdjudicate](continuation2/source/I4XAdjudicate.lean) checks the exact
  existential depth in `i4GeometryWR21_iff_exists_depth`. An admissible bad tail
  at depth `d` contradicts `I4GeometryAtDepth R d`; for the whole target the
  remaining witness proposition is `∀ d, AdmissibleObstructedTail R d` for one
  fixed `R`. One admissible bad tail at any depth contradicts the first-run
  hypothesis `ConnectingDiskImageLeaf R`. Its proof uses the pair connecting
  map and the projection formula in
  [I4XClopenRead](continuation2/source/I4XClopenRead.lean). An arbitrary
  disk boundary has connected image and contributes zero to the obstruction.
  The argument gives `¬ FiniteDiskSpan n X` at this tail, so
  `BatchRealizationLeaf R` has an absent premise there.
- [I4XDetectedCavity](continuation2/source/I4XDetectedCavity.lean) derives the
  relative obstruction from a detected class in a clopen interior frontier.
  Inv3 supplies the matching class from the physical minus side using the
  degree-one Hurewicz theorem and the cofinal path-connectedness theorem for
  the neat tail. This eliminates the need to construct an explicit annulus
  representing the relative class.
- [I4XDrilling](continuation2/source/I4XDrilling.lean) preserves the exact
  `TailInput` through a certified compact interior cut. Both physical sides
  are identical, old frontier points survive, and a later original tail
  avoids the compact support. Inv1 is transferred by compactness of a putative
  drilled component plus the compact support. Inv2 uses path-component
  reflection and Inv3 uses path-homotopy reflection.
  [I4XDefiningCut](continuation2/source/I4XDefiningCut.lean) uses the product
  of the old defining function minus its level and the regular cut function.
  It computes the new frontier and proves the zero level clopen.
- [I4XCavityCut](continuation2/source/I4XCavityCut.lean) detects the boundary
  class by its image in the old tail. Its
  `admissibleObstructedTail_of_detected_cut` takes the exact `TailInput`,
  a smooth `InteriorCutFunction X g` with compact `{x | g x ≤ 0}`,
  path-component and path-homotopy reflection, and a map into the zero level
  carrying a nonzero degree-one class in the seed. [I4XDrillingCover](continuation2/source/I4XDrillingCover.lean)
  obtains the two reflection facts from a two-open cover and radial retreat.
  [I4XTubeReduction](continuation2/source/I4XTubeReduction.lean) supplies the
  required overlap isomorphism for compatible product charts with simply
  connected normal fibers. Its `cover_left_pathConnected` discharges the
  exterior connectedness from the overlap and old tail.
  [I4XRadialTube](continuation2/source/I4XRadialTube.lean) constructs the cover
  and retraction from compatible normal tube coordinates by clamping the
  radius on the open overlap and gluing to the identity. Its
  `admissibleObstructedTail_of_radial_tube` leaves the actual seed, the normal
  chart, its compatible smooth signed cut, and a class detected in the seed.
  [Official exit 0](continuation2/build/I4XRadialTube-001.json).
- Open witness geometry. At arbitrary `d`, produce a neat cofinal seed on
  the literal `W U` with `TailInput R d m n h X` and a detected compact
  interior tube. The paired sketch uses a side-to-side thickened (S^2)
  removal to supply the meridian, followed by an interior drilling around a
  parallel meridian. The fixed vertical product chart over a relatively
  compact subset of the cap cannot be carried to arbitrary depths with the
  same bottom footprint. A cofinal side-to-side chart and the first cut's
  Inv1–3 verification remain open. A proof that all admissible tails kill
  this detected class is also open.
- T2 done. [I4XNonmixed](continuation2/source/I4XNonmixed.lean) proves
  `stepW_i4Allowed_eq_nonmixed` and `batchRealizationLeaf_iff_interior`.
  The frozen program has interior and half sites only. The first-run
  sufficient batch is interior-only by its existing placement predicate,
  and `i4GeometryWR21_of_interior_leaves` uses that statement. Representing
  the required classes by legitimate sites remains a geometric obligation.
- T3 done. [VERDICT.md](VERDICT.md) gives the one proposed repair. It permits
  a finite interior subtractive index-one prelude and keeps the original
  index-two generator-killing phase from F:3510–3529. The exact downstream
  theorem is `improveTargets_of_geometry_prepared` in
  [I4XRepair](continuation2/source/I4XRepair.lean). Its old I2/I3/I5 and
  `stagesMeetFrontier R` inputs discharge the consumer interface. The
  new geometry hypothesis `i4GeometryPrepared R` is open. The converse
  frontier condition does not follow from the direction checked by Q4 in
  the compiled reduction. A nonempty interior cut gives a clopen frontier
  even when its induced class in the old tail is zero.

The [continuation audit](continuation2/build/I4XAdjudicationAudit-002.log)
checks the exact goal, depth and leaf refutations, nonmixed program and
candidate consumer. Its 23 proof roots have closure axioms `propext`,
`Classical.choice` and `Quot.sound`.
