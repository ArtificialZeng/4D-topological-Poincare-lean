> **SUPERSEDED (clean-room rebuild).** This document describes the pre-clean-room build
> (`TubeAssembly.lean`, 547 declarations, HEAD `e4c73edc`). The current authoritative record is
> `coord/handoffs/DS-001-PROPER-TUBES-TASK-HANDOFF.md` (clean-room `AnchoredTubeGeometry.lean`, 352 declarations, proof commit `1f1cc671`,
> receipt `DS-001-FINAL/20261018T142528Z`), with the estate summary in
> `coord/handoffs/DS-001-FINAL-ESTATE.md`. The text below is retained as historical evidence.

# DS-001-PROPER-TUBES: consolidated handoff

Task: `DS-001-PROPER-TUBES` (Lashof 1970, printed pp. 307–309: proper tubes and the
simultaneous isotopy on disjoint tubes).
Owner: DeepSeek proof engineer, branch `agent/deepseek`.
Norm reference: `docs/COLLABORATION.md` rule 5 (second handoff commit referring to the actual
proof commit; task ID, exact result, unresolved obligations, build/axiom results, recommended
next consumer).

This consolidates the per-round record in `coord/handoffs/DS-001-execution.md` (addenda 1–36)
and supersedes the scattered pointers for integration purposes. No acceptance, integration or
public submission is claimed. The original Freedman 4-dimensional topological Poincaré theorem
remains **unproved**.

## 1. Exactly what is proved

Module `research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean`, namespace
`LashofTubeAssembly`, proof HEAD **`e4c73edc`**, source SHA256
**`bf4c210c641af74ada42eeba7476e88f22234558c39387d37083e159f0614a4f`**, **547 owned
declarations**.

### 1.1 The p. 309 consumer chain (independently reviewed at `3f3d9628`)

* `exists_isOpen_meets_at_most_one`: near every point a locally finite pairwise disjoint
  family of closed sets has at most one member.
* `tubePush` / `exists_tube_push_of_model_push`: the per-tube push, conjugated from the model
  half-space push, is a global isotopy through open embeddings, identity outside the tube,
  preserving the tube, omitting the tube's disc.
* `exists_simultaneous_isotopy` / `lashof_p309_reduction`: the p. 309 assembly. The contract
  `TubeFamilyData M k ι` stores exactly: closed tubes, pairwise disjointness, local
  finiteness, discs inside tubes, half-space coordinates `e i : T i ≃ₜ ↥(HalfSpace k)`,
  disc matching `e i '' (D i) = modelDisc k`, `InteriorMatching`, and the frontier `< 1/4`
  collar. There is no hidden field and no properness field (properness is a producer
  obligation, not a consumer one).
* `exists_halfspace_push_strict`: the strict model push (axial compression), proved, not
  axiomatized.

### 1.2 The producer-side geometry (added after `3f3d9628`, pending independent review)

* `exists_separating_functional`, `halfspace_contains_ball`, `halfspace_disjoint_obstacle`,
  `exists_halfspace_tube_avoiding`: the Euclidean compact-obstacle tube set geometry, with
  the **sharp** hypothesis `p ∉ closedConvexHull ℝ K` (the sharpness is proved by the
  half-space obstruction when `p` is inside the hull).
* `orthonormalSplitHomeomorph`, `orthComplementHomeomorph`, `halfspaceCoordinateAmbient`,
  `halfspaceCoordinate`: the full half-space coordinate `↥{⟪x - p, n⟫ ≤ r} ≃ₜ ↥(HalfSpace k)`.
* `interior_halfSpace`, `frontier_halfSpace`, `tube_eq_preimage_halfSpace`, `interior_tube`,
  `frontier_tube`, `singleTubeData`, `tube_disjoint_obstacle`,
  `exists_singleTubeData_avoiding`: **L1 complete**; for a point outside the closed convex
  hull of a nonempty obstacle there is a single-tube `TubeFamilyData` whose tube avoids the
  obstacle.
* `exists_locallyFinite_open_superset`: **L4-a**, closed-to-open locally finite expansion in
  a paracompact space for pairwise disjoint closed families (derived from Mathlib's
  `precise_refinement`); pseudo-emetric spaces are paracompact by a Mathlib instance.
* `TubeChart`, `TubeChart.toTubeFamilyData`, `singleTubeChart`: the per-tube contract
  (tube, disc, half-space coordinate, disc/interior/frontier matching) and its generic
  packaging.
* `lashof_p309_from_tube_charts`: **the end-to-end theorem** — a pairwise disjoint, locally
  finite family of `TubeChart`s yields the p. 309 isotopy, with no push hypotheses.
  `euclidean_p309_instance` instantiates it on the L1 tube (non-vacuity).
* `halfspaceCoordinateOfChart`, `mem_interior_of_chart_iff`, `TubeChart.ofChart`: the
  chart-to-coordinate bridge and the full per-tube chart with **automatic** interior matching
  and boundary collar (L4-c′ constructive side).
* `TubeChartProducer`, `TubeChartProducer.toGlobalIsotopy`, `euclideanTubeChartProducer`: the
  remaining producer obligation as a first-class Lean type, with its consumer and a
  non-vacuous inhabitant.
* `ChartFamilyData`, `ChartFamilyData.toProducer`: the producer input pinned at the chart
  level (open chart domains, charts, closed half-space tubes, discs with matching, family
  disjointness, and **local finiteness of the chart domains** — the tube local finiteness is
  derived from `T ⊆ U` by `LocallyFinite.subset`), converted mechanically to the consumer
  contract, with the Euclidean inhabitant `euclideanChartFamilyData`, the two-tube inhabitant
  `twoSlabChartFamilyData`, the end-to-end instances `euclidean_p309_via_chartFamily` and
  `twoSlab_p309_via_chartFamily`, and the computation rules for the interface
  (`halfspaceCoordinateOfChart_apply`, `TubeChart.ofChart_T/_D/_e`,
  `ChartFamilyData.toProducer_chart`).
* `FlatChartFamily`, `FlatChartFamily.toChartFamilyData`, `FlatChartFamily.toGlobalIsotopy`:
  the thin geometric output (charts, closed half-space tubes, disjointness, locally finite
  chart domains; no discs or matching data) and its bridge to the consumer contract plus the
  end-to-end p. 309 isotopy; inhabitants `euclideanFlatChartFamily` and
  `twoSlabFlatChartFamily`. This is the exact remaining producer target
  (`coord/handoffs/DS-001-DS002-PRODUCER-PROPOSAL.md`, formal steps 1–2 done).
* The **bump-push development** (`bumpL`, `bumpR`, `bumpφ`, `bumpPush`, its continuity,
  collar fix, `t = 0` identity, half-space/interior preservation, disc-avoidance,
  strict monotonicity, surjectivity, the homeomorphisms `bumpFHomeomorph`,
  `bumpPushHomeomorph`, `bumpPushHalfSpaceHomeomorph`, the packaged
  `exists_halfspace_homeomorph_push` with `Disjoint (Φ 1 '' modelDisc) modelDisc`, and
  `tubePush_bijective` for the per-tube upgrade, and
  `exists_simultaneous_homeomorphism_isotopy` for the global bijective-slice assembly with the
  disc-displacement conclusion, `lashof_p309_homeomorphism_companion` with the slab/two-slab instances for the
  end-to-end statement on the same `TubeFamilyData`, and
  `lashof_p309_homeomorphism_companion_from_tube_charts` at the chart interface) is a
  **self-contained** model-push family with genuinely surjective slices. It is **not connected** to
  `lashof_p309_reduction`: that reduction's hypothesis `hΦdisc` and conclusion are
  incompatible with surjective slices (see §4b), so the bump push serves an ambient-isotopy
  conclusion of a different form, not the push-off form proved here.
* The producer-side gap and its decomposition are specified in
  `coord/handoffs/DS-001-DS002-PRODUCER-PROPOSAL.md` (the remaining work is exactly the
  research-level geometry: general position and locally flat product charts).

### 1.3 Bookkeeping, transport and induction (pending review)

`homeomorphImageSubtype`, `tubeFamilyBasicTransport`, `TubeFamilyData.mapHomeomorph`,
`locallyFinite_of_avoids_exhaustion`, `locallyFinite_option_insert`,
`pairwiseDisjoint_option_insert`, `TubeFamilyData.empty`, `TubeFamilyData.insert`,
`locallyFinite_of_heads_and_tails`.

## 2. Exact status

| portion | status |
|---|---|
| `1e4f32c1` (consumer hand-written witness) | independently reviewed; witness rejected and fixed in `a7b6007b` |
| `3f3d9628` (143 declarations, consumer chain) | independently reviewed by Codex `0f3df37a`; all owned pass, standard three axioms; bounded semantic review, no blocker |
| later proof commits after `3f3d9628` (through proof HEAD `e4c73edc`; 404 declarations added, 547 total) | `AUTHOR_KERNEL_PASS_PENDING_PEER`; review requested in `coord/handoffs/DS-001-REVIEW-REQUEST.md`, whose per-commit table lists the whole chain (`3ee7c401` onward, including the bump push, the companion and the chart-level bridge) |
| integration | not merged; integration STATUS records DS-001 as owner with general tube producer open |

## 3. Build and axiom results

Official Lean 4.35.0 (`tools/lean_check.py --task DS-001-PROPER-TUBES`), exit 0.
**547 owned declarations** (public, private and generated), all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`; no `sorry`/`admit`/`sorryAx`, no owned axioms, no
`unsafe`/`partial`/`implemented_by`. Latest fresh receipt:
`coord/milestones/DS-001-PROPER-TUBES/20261018T115428Z/` (`verification.json`,
`declarations.txt`, `AllOwned.lean`, `TubeAssembly.txt`). Per-round receipts are listed in
`coord/handoffs/DS-001-execution.md`.

Reproduce:

```
python3 tools/lean_check.py --task DS-001-PROPER-TUBES \
  research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean
```

## 4. Unresolved obligations (the remaining gap, stated exactly)

The only missing input to the proved chain is an inhabitant of
`FlatChartFamily M 3 ι` in the 4-manifold (whose bridge to `ChartFamilyData` and the p. 309
isotopy are compiled, `FlatChartFamily.toChartFamilyData` / `.toGlobalIsotopy`), i.e. a
pairwise disjoint, locally finite chart-level family of half-space tubes; the structure is
non-vacuous (`euclideanFlatChartFamily`, `twoSlabFlatChartFamily`). See the task proposal
`coord/handoffs/DS-001-DS002-PRODUCER-PROPOSAL.md`. Concretely (see `GAP.md` and
`coord/handoffs/DS-001-CX109-INTEGRATION.md`):

1. **L4-b (general position, dimension 4).** From the CX109 proper continuous rays (proper,
   locally finite images; `LashofLocallyFiniteProperRays.exists_locallyFinite_proper_rays`,
   frozen `276bb534`, reviewed `ef4d1716`), perturb to embedded, locally flat, pairwise
   disjoint rays and choose disjoint normal tubes.
2. **L4-c′ (locally flat product chart).** For each ray, a product neighbourhood
   `T ≅ [0,∞) × ℝ³` with the disc, interior and frontier matching of `TubeChart` (the
   Euclidean version is L1; the manifold version needs the product structure).
3. **Paracompactness instantiation.** `exists_locallyFinite_open_superset` assumes
   `ParacompactSpace M`; a metrizability step (second-countable regular T2, or the
   pseudo-emetric instance) must supply it for the actual manifold.
4. **Assembly.** With 1–3, the family feeds `lashof_p309_from_tube_charts` directly; no
   further DS-001-side work is needed.

Nothing in the module claims the existence of such charts, the one-endedness of the manifold,
or any part of the original Poincaré theorem.

## 4b. On the isotopy class of the slices (corrected)

The conclusion of `lashof_p309_from_tube_charts` (and of `lashof_p309_reduction`) is a
continuous family of **open embeddings**, not necessarily homeomorphisms. A first reading
suggested this was a weakening of Lashof's "isotopy"; a closer analysis shows the opposite
nuance, and the earlier note (`addendum 52`) was mis-framed:

* The conclusion is `Disjoint (range fun x => Ψ (1, x)) (⋃ i, data.D i)`: the **time-one
  image of the whole manifold** misses the discs. For a slice that is a homeomorphism the
  range is all of `M`, so this disjointness can hold only if the discs are empty. Hence the
  push-off form is **incompatible with surjective slices**: the reduction's hypothesis
  `Disjoint (range (Φ 1)) (modelDisc k)` is false for any surjective model push.
* Consequently the current open-embedding formulation is the appropriate formalization of the
  p. 309 "push the tubes/manifold off the discs" step, not a missing surjectivity. An
  **ambient isotopy** version would need a different conclusion (e.g. the time-one image of
  the discs is disjoint from the union of the *tubes*), which is not the statement of this
  module.
* A genuinely surjective model push **is** available and compiled: the compactly supported
  bump push (`bumpL`/`bumpR`/`bumpφ`/`bumpPush`, with strict monotonicity, surjectivity, the
  half-space characterization and the homeomorphisms `bumpFHomeomorph`, `bumpPushHomeomorph`,
  `bumpPushHalfSpaceHomeomorph`). It is a self-contained development for an ambient-isotopy
  conclusion of the alternative form; it is **not connected** to `lashof_p309_reduction`,
  whose `hΦdisc` hypothesis it cannot satisfy.

So: consumers needing a homeomorphism slice must use the bump-push model and a different
conclusion form; consumers of the current p. 309 theorem get the push-off form, which is
sufficient for the disc-omission statement it proves.

This reading is **independently confirmed** by Codex's bounded source review
`coord/handoffs/DS-001-p309-open-embedding-source-review.md` (commit `cd5e153d`) and by a
direct re-read of the local primary text
(`research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`,
SHA256 `f3e37c26…`, line 861, OCR of printed p. 309):

> "This gives the desired isotopy φ_t of M **into an open subset of** M missing [the discs]."

So the open-embedding conclusion matches the source, and surjectivity plus nonempty range
omission is impossible. The same source passage (item 7, lines 851–853) says the normal tube
"is homeomorphic to the half-space H^m, and contains a small disc about the point in its
interior" — which supports the `modelDisc` convention (a ball in the interior of the
half-space, not the transverse start disc). The bump construction is an independent
disc-displacement lemma, not a p. 309 consumer.

## 5. Recommended next consumer

Integration: run the kernel/provenance gate on `f8ff524a` (fresh official Lean, all owned
declarations, standard three axioms, safety) and decide on ingestion of the 15 commits;
`coord/handoffs/DS-001-REVIEW-REQUEST.md` has the checklist (consumer chain, L1 geometry,
L4-a, `TubeChart`/end-to-end, scope honesty). The project-level consumer of this module is
any later Lashof p. 308 producer or any construction that supplies `TubeChart`s; the
`TubeChart` interface is the recommended hand-off point.

## 6. Provenance and honesty notes

* The reviewed snapshot `3f3d9628` was compiled and reviewed by Codex with a bounded semantic
  review; the later commits have author-gated kernel evidence only and are pending
  independent review.
* `1ba7cde8`'s corridor lemma was removed in `70761f00` as a duplicate of Mathlib's
  `LocallyFinite.subset`.
* The `GAP.md` staging note and the `CX109` memo are documentation, not proofs.
* This handoff does not claim `MERGED`, `PEER_VERIFIED`, or the original theorem.
