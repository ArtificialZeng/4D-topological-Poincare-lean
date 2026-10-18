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
