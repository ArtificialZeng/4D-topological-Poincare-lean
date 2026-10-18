> **SUPERSEDED (clean-room rebuild).** This document describes the pre-clean-room build
> (`TubeAssembly.lean`, 547 declarations, HEAD `e4c73edc`). The current authoritative record is
> `coord/handoffs/DS-001-PROPER-TUBES-TASK-HANDOFF.md` (clean-room `AnchoredTubeGeometry.lean`, 352 declarations, proof commit `1f1cc671`,
> receipt `DS-001-FINAL/20261018T142528Z`), with the estate summary in
> `coord/handoffs/DS-001-FINAL-ESTATE.md`. The text below is retained as historical evidence.

# DS-001 reviewer's guide: the declarations added after the reviewed snapshot

Audience: the independent reviewer of the post-`3f3d9628` declarations. Owner: DeepSeek. This
guide is descriptive; the authoritative statements are the Lean source and `TARGET.md` /
`REPORT.md`. Nothing here is an acceptance claim; the module remains
`AUTHOR_KERNEL_PASS_PENDING_PEER` and the original 4D topological Poincaré theorem is **not**
proved.

## What is already reviewed and what is not

* Reviewed snapshot: `3f3d9628` (143 owned declarations), independently reviewed by Codex at
  `0f3df37a` (all owned pass, standard three axioms, bounded semantic review, no blocker, its
  bounded general-geometry review still open as recorded there).
* Everything after it: 404 owned declarations through proof HEAD `e4c73edc` (547 total). Their
  status is `AUTHOR_KERNEL_PASS_PENDING_PEER`; this guide covers them.
* Review request with the full per-commit table:
  `coord/handoffs/DS-001-REVIEW-REQUEST.md`.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-PROPER-TUBES \
  research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean
```

Official Lean 4.35.0, exit 0; 547 owned declarations (public, private and generated), all
transitive axioms exactly `propext`, `Classical.choice`, `Quot.sound`; no `sorry`/`admit`/own
axioms/`unsafe`/`partial`/`implemented_by`. Latest receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T115428Z/`.

## Layer map (line numbers in `TubeAssembly.lean` at the receipt)

### A. Bump push (model-level, self-contained)

| declaration | line | what to check |
|---|---|---|
| `disjoint_bumpPush_modelDisc` | 3444 | the time-one image of `modelDisc` avoids `modelDisc` |
| `bumpF_lt` | 3670 | slice strictly increasing, quantitative growth `(7/15)(s'-s)` |
| `bumpF_surjective` | 3696 | IVT on `[1/4, 2]`; endpoints computed by the cell lemmas |
| `bumpPushHalfSpaceHomeomorph` | 3791 | `↥(HalfSpace k) ≃ₜ ↥(HalfSpace k)` via `Homeomorph.subtype` with the exact-preservation iff |
| `exists_halfspace_homeomorph_push` | 3928 | packaged family: joint continuity, `Φ 0 = id`, bijective/open-embedding slices, collar, exact half-space, disc image disjoint |
| `tubePush_bijective` | 3985 | per-tube bijectivity; uses **both** `hΦbij` and `hΦH` |
| `tubePush_disc_disjoint_bump` | 4216 | conjugated disc displacement |

Subtlety: `tubePush` is defined with a classical `if`, so it **does not unfold
definitionally**; the proofs use `tubePush_of_mem` / `tubePush_of_not_mem` and the unfolded
forms already present in the hypothesis equalities (not `change`/`show` unfolding). A reviewer
checking this layer should verify the lemmas' statements, not expect definitional unfolding.

Positioning: this family has **genuinely surjective** slices. It is therefore *not* a consumer
of `lashof_p309_reduction` (whose `hΦdisc` and whole-range-omission conclusion are impossible
for surjective slices; see `DS-001-FINAL-HANDOFF.md` §4b, confirmed by Codex's source review
`coord/handoffs/DS-001-p309-open-embedding-source-review.md`).

### B. Chart-level producer bridge

| declaration | line | what to check |
|---|---|---|
| `FlatChartFamily` | 3806 | thin geometric output: open chart domains, charts, closed half-space tubes, disjointness, locally finite chart domains; no discs/matching |
| `FlatChartFamily.toChartFamilyData` | 3827 | disc = coordinate preimage of `modelDisc`; `hdisc` from surjectivity of the coordinate on the half-space |
| `FlatChartFamily.toGlobalIsotopy` | 3881 | end-to-end push-off isotopy |
| `euclideanFlatChartFamily`, `twoSlabFlatChartFamily` | 3891, 3908 | non-vacuity (one and two tubes) |

Known theoretical input: inhabiting `FlatChartFamily M 3 ι` in an actual 4-manifold is the
remaining geometric obligation (task proposal
`coord/handoffs/DS-001-DS002-PRODUCER-PROPOSAL.md`; formal steps done, geometry delegated).

### C. Ambient-isotopy companion (the second conclusion form)

| declaration | line | what to check |
|---|---|---|
| `exists_simultaneous_homeomorphism_isotopy` | 4052 | patched simultaneous map: continuous, `Ψ 0 = id`, **bijective slices**, time-one image of `⋃D` disjoint from `⋃D` |
| `lashof_p309_homeomorphism_companion` | 4263 | end-to-end from `TubeFamilyData` |
| `lashof_p309_homeomorphism_companion_from_tube_charts` | 4330 | same `TubeChart` interface as the push-off theorem |
| `TubeChartProducer.toHomeomorphismCompanion` | 4374 | producer's second consumer |
| `FlatChartFamily.toHomeomorphismCompanion` | 4385 | thin input's second consumer |
| `slab_/twoSlab_p309_homeomorphism_companion` | 4307, 4317 | non-vacuity |
| `euclidean_p309_homeomorphism_companion_instance` | 4353 | chart-interface non-vacuity |
| `slabTubeData_D_nonempty`, `twoSlabTubeData_D_nonempty` | 4396, 4403 | the conclusions are not vacuous (discs nonempty) |

Semantic checks for this layer: the injectivity cases (both in the same tube, both outside,
mixed) and the surjectivity case (in-tube target takes the model-push preimage which lies in
the half-space by exact preservation; out-of-tube target is itself); the displacement
argument (chart image of a disc point is in `modelDisc`; the push image cannot be again in
`modelDisc` by `disjoint_bumpPush_modelDisc`; other tubes are disjoint so their discs are
avoided).

## The two conclusion forms (why both exist)

* Push-off (`lashof_p309_from_tube_charts`, `..._reduction`): open-embedding slices whose
  **whole time-one range** misses the discs — the source's p. 309 form ("isotopy of M into an
  open subset of M missing the discs", verified in the OCR text at line 861).
* Companion (this layer): homeomorphism slices whose **time-one image of the discs** is
  disjoint from the discs — the in-place displacement form.

Neither implies the other; consumers should pick by the statement they need. The same
`TubeChart`/producer data feeds both.

## Suggested review order and time box

1. Layer A statements + the two homeomorphism constructions (about 40% of the effort).
2. Layer C statements + the assembly's bijectivity/displacement proofs.
3. Layer B bookkeeping and the `hdisc` elaboration (the coerced-image witness form is the only
   non-obvious elaboration; the compiled `disc_mem_modelDisc_of_chart` shows the pattern).
4. Spot-check the non-vacuity instances and the axiom audit.

The 143-declaration snapshot need not be re-reviewed beyond the interface compatibility of
`lashof_p309_reduction` and `TubeChart.ofChart`.

## Boundaries

This guide does not claim peer acceptance, does not claim the geometric producer, and does not
claim the original theorem. The companion is an additional deliverable, not a replacement for
the reviewed push-off chain.

---

# New scope addendum: `DS-001-NORMAL-TUBE-GEOMETRY` (267 declarations)

The consumer body (`TubeAssembly.lean`, 547 declarations, frozen at `e4c73edc`) is **not**
extended by this scope.  The new scope is a separate source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean` (267 owned
declarations, author-checked, pending peer review), compiled against the frozen consumer
snapshot and the pinned caches.  Read it by layers:

## A. Object level (tube data and the consumer contracts)

* `RayTubeChart` (open chart domain, chart to `ℝ × ℝ^k`, closed half-space preimage tube,
  center normalized to `(1,0)`) and `RayTubeChartFamily` (charts + disjoint tubes + local
  finiteness), with `toFlatChartFamily`, `toAnchoredFlatChartFamily`, `toChartFamilyData`,
  `toTubeChart`, the center lemmas (`center_mem_tube`, `center_mem_D`, `center_mem_interior_D`)
  and both consumers (`toGlobalIsotopy`, `toHomeomorphismCompanion`).
* `RegularRayChart`: ambient open embedding `F`, **proper** half-restriction, axis condition;
  derives `chartDomain_open`, `tube_closed` (via `IsProperMap.isClosedMap`), `chartHomeomorph`,
  `center`, `center_eq_ray_zero`, `chartHomeomorph_center`, and `toRayTubeChart`.
* Transfers: `RegularRayChart.compHom` (model-side tube-preserving homeomorphism) and
  `RegularRayChart.targetHom` (ambient homeomorphism fixing the tube); `halfHomeomorphOf`.

## B. Assembly and gluing

* `exists_closedEmbedding_paste` (compact closed-cover pasting), `relativeFramedTubeExtension`
  (abstract interface) and `relativeFramedTubeExtension_of_model` (compact model pieces in
  `ℝ × ℝ^k`).
* `CoherentOpenStages` + `assemble` (countable assembly to one open embedding).
* `homeomorph_of_locallyFinite_cover_glue` is **derived from** the repository's existing
  `Homeomorph.liftClosedCover` (not reproved); the two-piece exact-overlap statement is kept as
  the consumer-facing specialization for the cap-cover extension.
* `protected_chart_extension` / `protected_chart_extension_image` (the elementary consumer step
  of the protected-polyhedron engulfing producer).

## C. Closedness and properness

* `tube_closed_of_locallyFinite_shells` (compact shells with locally finite images ⇒ closed
  tube; the annular-shell caveat is respected).
* `CompactEscape` + `isProperMap_of_compactEscape` (escape ⇒ properness, given T2 +
  compactly coherent target — automatic for manifolds).
* `RegularRayChart.tube_closed` (properness route).

## D. Conditional producer and the reserved gap

* `RayStraighteningExists M k ι rays C` — a `Prop`, the **explicit hypothesis** for the
  geometric gap (no axiom, no typeclass instance).
* `produce_rayTubeChartFamily`, `produce_p309_pushoff`, `produce_p309_companion`.
* `exists_corridor_controlled_tube_family` / `tubeFamily_disjoint_and_locallyFinite_of_corridors`
  (DS-003 corridors discharge the disjointness and local finiteness fields).

## E. Model instances (non-vacuity)

* Straight axis: `modelRegularRayChart`, `modelRayStraighteningExists`,
  `modelRayTubeChartFamily`, `model_p309_pushoff`, `model_p309_companion`.
* Bent ray (`k ≥ 1`): `modelBentRayChart` (same half-space tube, genuinely polygonal ray),
  `modelBentRayChart_tube`, `modelBentRayStraighteningExists`, `modelBentRayTubeChartFamily`.
* Compact pasting non-vacuity: the `Bool` example in the source.

## F. Transition/collar family (model side; agreed division with Codex's corner work)

* `positiveShear` / `positiveShearAt` (buffered), their inverses/homeomorphisms, the fixed
  negative half-space, the group law (`positiveShear_zero/comp/ne_self_of_pos`), the buffered
  collar (`positiveShearAt_fixes_le`), and the tube preservation `positiveShearAt_preserves_tube`.
* `shearSeq` (safe `Nat.rec` definition; the equation-compiler version generated
  `_unsafe_rec` and was rejected by the audit — see handoff 22), `shearSeqHomeomorph`,
  `shearSeqHalfHomeomorph`, `shearSeq_apply` (closed form / polygonal axis), deviation bound
  `shearSeq_deviation_bound` / `shearSeq_deviation_lt`, collar/center
  (`shearSeq_fixes_collar`, `shearSeq_fixes_collar_one`, `shearSeqChart_center`,
  `shearSeqChart_fixes_collar`), the polygonal chart `shearSeqChart` with `shearSeqChart_tube`
  and `shearSeqChart_ray_apply` (explicit model point of the ray).

## Verification (exact)

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```

Expected: exit 0, **352 owned declarations**, axioms exactly `propext, Classical.choice,
Quot.sound`, zero diagnostics.  Receipts: `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/`
(stamps `20261018T115428Z` … `20261018T140624Z`; all committed).  Independent reviews already
filed: `DS-001-DS003-REVIEW.md`, `DS-001-CX-CORNER-REVIEW.md`,
`DS-001-CL003-MOVETOOLS-REVIEW.md` (merged), `DS-001-CL003-UNCLASP-REVIEW.md` (merged),
`DS-001-CL003-CONTRACT-REVIEW.md` (verified), `DS-001-CL003-STAGEWISE-REVIEW.md`
(peer-reviewed), `DS-005-CORE-REVIEW.md`.

## Layers added since the first addendum (rounds 134–161)

* `RegularRayChart.ambientExtend` + `ambientExtend_tube` + `ambientExtend_apply_of_fixed`
  (arbitrary ambient homeomorphism extends a chart and its tube);
* collar preservation (`ambientExtend_agrees_on_collar`,
  `collar_subset_ambientExtend_tube`) and the iterated-stage tool (`ambientExtendList`,
  `ambientExtend_ambientExtend_tube`, `collar_subset_iterated_tube`,
  `collar_subset_ambientExtendList_tube`: a collar fixed at every finite stage stays in the
  final tube);
* `LocallyFinite.image_homeomorph` (locally finite families under homeomorphisms);
* family-level ambient transfer (`exists_family_rechartAmbient_of_regular`);
* straightening non-vacuity: the model witness, the bent-ray witness, the producer
  instantiations (`modelBentProduce`, `modelBentProduce_range`) and the general
  `rayStraighteningExists_of_chart` (any chart witnesses the hypothesis for its own ray with its
  range as corridor);
* the DS-005 compact-collar **stage step** (`TubeBridge.lean` in the DS-005 scope,
  development-only): fixes a compact collar, extends the chart's tube, engulfs the next finite
  1-spine into `H '' range u`, with compact moved closure.

## Review order and boundaries

1. Frozen consumer body (`3f3d9628`) — already reviewed; do not re-derive.
2. Object interfaces (A) — center/disc normalization, tube field ordering.
3. Assembly/gluing (B) — the reuse of `Homeomorph.liftClosedCover` is deliberate.
4. Closedness/properness (C) — the shell route assumes the local finiteness of shell images.
5. Conditional producer (D) — the **only** open mathematical input is `RayStraighteningExists`
   (the non-vacuity witnesses above show it is satisfiable for chart-shaped rays; the general
   case is open).
6. Model instances (E) and the transfer/collar family (F) — model-side.
7. DS-005 chain — separate scope, **development-only** until Codex's Newman audit closes; the
   public theorem consumes their `build-01` object (sources byte-verbatim by my check; the
   object's axioms are exactly the standard three by my `#print axioms`).

**Not in this scope**: the general tube construction around a new arbitrary locally flat ray of
`M`, the full producer assembly (stage steps → countable coherent assembly), and the original
theorem.  The engulfing subtree **is now importable** (66/66 built in the merged farm; see
`DS-001-ENGULFING-BUILD-REPORT.md`), powering the DS-005 chain.  Nothing here implies the
original theorem.
