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
`LashofTubeAssembly`, proof HEAD **`61975b68`**, source SHA256
**`da056031160ee96da120e9a387bfdc633940d18b49fec1c1f4e073f3459e201d`**, **484 owned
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
  disjointness and local finiteness), converted mechanically to the consumer contract, with
  the Euclidean inhabitant `euclideanChartFamilyData`, the two-tube inhabitant
  `twoSlabChartFamilyData`, the end-to-end instances `euclidean_p309_via_chartFamily` and
  `twoSlab_p309_via_chartFamily`, and the computation rules for the interface
  (`halfspaceCoordinateOfChart_apply`, `TubeChart.ofChart_T/_D/_e`,
  `ChartFamilyData.toProducer_chart`).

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
| 15 proof commits after `3f3d9628` (through `f8ff524a`, 305 declarations) | `AUTHOR_KERNEL_PASS_PENDING_PEER`; review requested in `coord/handoffs/DS-001-REVIEW-REQUEST.md` |
| integration | not merged; integration STATUS records DS-001 as owner with general tube producer open |

## 3. Build and axiom results

Official Lean 4.35.0 (`tools/lean_check.py --task DS-001-PROPER-TUBES`), exit 0.
**484 owned declarations** (public, private and generated), all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`; no `sorry`/`admit`/`sorryAx`, no owned axioms, no
`unsafe`/`partial`/`implemented_by`. Latest fresh receipt:
`coord/milestones/DS-001-PROPER-TUBES/20261018T113207Z/` (`verification.json`,
`declarations.txt`, `AllOwned.lean`, `TubeAssembly.txt`). Per-round receipts are listed in
`coord/handoffs/DS-001-execution.md`.

Reproduce:

```
python3 tools/lean_check.py --task DS-001-PROPER-TUBES \
  research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean
```

## 4. Unresolved obligations (the remaining gap, stated exactly)

The only missing input to the proved chain is an inhabitant of
`ChartFamilyData M 3 ι` in the 4-manifold (equivalently of `TubeChartProducer M 3 ι`), i.e. a
pairwise disjoint, locally finite family of chart-level half-space tubes with discs. Concretely (see `GAP.md` and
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

## 4b. Semantic limitation: open embeddings vs ambient isotopy

The conclusion of `lashof_p309_from_tube_charts` (and of `lashof_p309_reduction`) is a
continuous family of **open embeddings**, not necessarily homeomorphisms. This is weaker than
Lashof's p. 309 "isotopy", which is normally an ambient isotopy (a path in the homeomorphism
group). The reason is precise and internal: the compiled model push is the axial compression
`pushφ ε 1 s = 2ε - ε²/s` for `s > ε`, whose image of `(ε, ∞)` is `(ε, 2ε)`; it is injective
but **not surjective** onto `[0, ∞)`, so the conjugated tube push is not onto its tube and the
global assembly is not onto `M`.

This is sufficient for the disc-omission conclusion (the time-one image misses the discs) and
for the reviewed snapshot's stated contract, but consumers that need a genuine ambient
isotopy must not rely on the current theorem.

A concrete strengthening is **under way**: the bump push core is compiled (taper clamps
`bumpL`/`bumpR`, profile `bumpφ` equal to `-t/3` on the disc interval with linear tapers and
zero on `[0, 1/4]` and `[2, ∞)`, the push `bumpPush`, collar fix, `bumpPush 0 = id`, and
`disjoint_bumpPush_modelDisc`), the slice `s ↦ s + bumpφ t s` is proved **strictly monotone** (growth at least
`(7/15)(s' - s)`) and **surjective** (IVT), and the model push is now a **homeomorphism**
(`bumpFHomeomorph`, `bumpPushHomeomorph`, `bumpPushHalfSpaceHomeomorph`). Remaining for the
ambient-isotopy strengthening: a strengthened model-push existence theorem, the per-tube
bijectivity and the global assembly. The plan: replace the axial compression by
a compactly supported **bump push** `s ↦ s + φ t s` with `φ = 0` on `[0, 1/4]`, `φ = -δ t` on
the disc interval `[7/8, 9/8]`, linear tapers in between and back to `0` at `2`, and
`δ = 1/3`. Then `s + φ t s` is continuous, strictly increasing (slopes `1 - 8/15` and
`1 + 8/21` on the tapers), fixes `[0, 1/4]`, maps `[0, ∞)` onto `[0, ∞)` (so each slice is a
homeomorphism of the half-space), preserves the open half-space, and moves the disc by `1/3`
(its image has first-coordinate range `[13/24, 19/24]`, disjoint from `[7/8, 9/8]`). The
per-tube pushes and the global assembly would then be homeomorphisms (each tube push is onto
its tube, and the locally finite pasting of homeomorphisms is a homeomorphism). This is
recorded as the next strengthening obligation, not as done work.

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
