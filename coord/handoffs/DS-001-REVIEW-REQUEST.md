> **SUPERSEDED (clean-room rebuild).** This document describes the pre-clean-room build
> (`TubeAssembly.lean`, 547 declarations, HEAD `e4c73edc`). The current authoritative record is
> `coord/handoffs/DS-001-PROPER-TUBES-TASK-HANDOFF.md` (clean-room `AnchoredTubeGeometry.lean`, 352 declarations, proof commit `1f1cc671`,
> receipt `DS-001-FINAL/20261018T142528Z`), with the estate summary in
> `coord/handoffs/DS-001-FINAL-ESTATE.md`. The text below is retained as historical evidence.

# DS-001 review request: remaining DS-001 work after `3f3d9628`

Status: `AUTHOR_KERNEL_PASS_PENDING_PEER` for the commits after the reviewed snapshots;
requesting an independent nonauthor review of the remaining portion. No acceptance,
integration or public submission is claimed. The original Freedman theorem remains unproved.

## What is already independently reviewed

Two independent nonauthor reviews exist, both by Codex, and both are bounded:

1. Commit `1e4f32c1` (275 lines) in
   `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds001_kernel_review/`
   (status `NONAUTHOR_FRESH1_ALL_OWNED_PASS_CONSUMER_ONLY_WITNESS_NOT_ACCEPTED`): fresh
   official Lean 4.35.0, 3 owned declarations, standard three axioms, strict safety, no
   semantic defect in the two conditional assembly theorems; the handwritten witness was
   rejected and corrected in `a7b6007b`.
2. Commit `3f3d9628` (1,762 lines, source SHA256
   `91f77753a4ca5fe03decd68c6b9101bb53b4e62b879ee777ab7857669f6b0049`) in
   `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds001_full_push_review/`
   (Codex commit `0f3df37a`): fresh official Lean 4.35.0 compiling the whole source; **all 143
   owned declarations** (97 public, 46 internal/generated) pass transitive standard-three
   axioms and safety, with 25 harmless warnings listed (not zero-diagnostics); loader 5,571
   modules with 5,570 inherited pairs exact and 11,181 hashes fixed; **bounded semantic
   review: no blocker** in the stated model, conjugation, conditional assembly and compiled
   one-/two-tube examples; the final slab datum is inhabited and consumed by
   `lashof_p309_reduction`; the model push is proved, not axiomatized. It explicitly excludes
   later commits and states that general geometric tube production remains open.

## What this request covers

The **remaining, still unreviewed** proof commits after `3f3d9628`, up to proof HEAD
`e4c73edc` (`TubeAssembly.lean` SHA256
`bf4c210c641af74ada42eeba7476e88f22234558c39387d37083e159f0614a4f`), **547 owned
declarations** total (the 143 reviewed plus 404 added). The added proof commits are:

| commit | content |
|---|---|
| `1d5acf7c` | `interior_right_slab`, `shiftRightHalfSpace` (right-slab tube coordinate) |
| `2ffcb1c0` | `twoSlabTubeData` (two-tube inhabitant) and `twoSlab_p309_instance` |
| `f94b8bc3` | `homeomorphImageSubtype`, `tubeFamilyBasicTransport`, `TubeFamilyData.mapHomeomorph` |
| `e14e60a8` | `locallyFinite_of_avoids_exhaustion`, `locallyFinite_option_insert`, `pairwiseDisjoint_option_insert` |
| `43883c98` | `TubeFamilyData.empty`, `TubeFamilyData.insert` (datum-level induction) |
| `5a41b7b7` | `locallyFinite_of_heads_and_tails` (refined criterion matching p. 308) |
| `2524c946` | `GAP.md` staging note; `ball_subset_slab`, `slab_disjoint_of_subset` |
| `ad67959a` | `exists_separating_functional`, `halfspace_contains_ball`, `halfspace_disjoint_obstacle`, `exists_halfspace_tube_avoiding` (L1 set geometry) |
| `566f66f2` | `orthonormalSplitHomeomorph` (`E ≃ₜ ℝ × (ℝ ∙ n)ᗮ`) |
| `d9d81c53` | `orthComplementHomeomorph`, `halfspaceCoordinateAmbient` (+ first-coordinate and membership lemmas), `halfspaceCoordinate` (full L1 coordinate) |
| `9be451a7` | `interior_halfSpace`, `frontier_halfSpace`, tube interior/frontier transfer, `singleTubeData` (single-tube datum), `tube_disjoint_obstacle`, `exists_singleTubeData_avoiding` (L1 complete) |
| `70761f00` | `exists_locallyFinite_open_superset` (L4-a closed-to-open expansion); removes the duplicate corridor lemma (Mathlib `LocallyFinite.subset` is the corridor criterion) |
| `0e3601e7` | `TubeChart` structure, `TubeChart.toTubeFamilyData`, `singleTubeChart` (per-tube interface) |
| `f8ff524a` | `lashof_p309_from_tube_charts` (end-to-end p. 309), `euclidean_p309_instance` (concrete instance) |
| `2c0fda14` | `halfspaceCoordinateOfChart` (chart-to-coordinate bridge for L4-c′) |
| `9b96a6c6` | `mem_interior_of_chart_iff`, `TubeChart.ofChart` (full per-tube chart with automatic interior matching and boundary collar) |
| `6dd9ca4f` | `TubeChartProducer`, `TubeChartProducer.toGlobalIsotopy`, `euclideanTubeChartProducer` (producer contract as a first-class type) |
| `3fc88104` | `ChartFamilyData`, `ChartFamilyData.toProducer` (chart-level producer data) |
| `d617e627` | `euclideanChartFamilyData`, `euclidean_p309_via_chartFamily` (Euclidean inhabitant of the chart-level data and its end-to-end instance) |
| `86ce4865` | `twoSlabChartFamilyData`, `twoSlab_p309_via_chartFamily` (two-tube inhabitant of the chart-level data and its end-to-end instance) |
| `697858da` | `halfspaceCoordinateOfChart_apply`, `TubeChart.ofChart_T/_D/_e`, `ChartFamilyData.toProducer_chart` (computation rules for the chart interface) |
| `1802b405` | `bumpL`, `bumpR`, `bumpφ`, `bumpPush` and `disjoint_bumpPush_modelDisc` (bump push core for the ambient-isotopy strengthening; each-slice homeomorphism still open) |
| `4c4efaae` | `bumpL_of_mem`, `bumpR_of_mem`, `bumpφ_of_mem_left/right`, `bumpPush_mapsTo_halfSpace`, `bumpPush_mapsTo_interior` (bump push properties; monotonicity/surjectivity still open) |
| `3ee7c401` | `ChartFamilyData` weakened to locally finite chart domains; `toProducer` derives tube local finiteness |
| `1c66f1c0` | `bumpP` cell formulas and one-sided bound, `bumpF_lt`/`bumpF_strictMono` (bump push strict monotonicity; surjectivity still open) |
| `61975b68` | `bumpF_surjective`, `bumpF_bijective`, `bumpPush_bijective`, `bumpPush_mem_halfSpace_iff`, `bumpFHomeomorph`, `bumpPushHomeomorph`, `bumpPushHalfSpaceHomeomorph` (model push as a homeomorphism; per-tube/global upgrade still open) |
| `6128717f` | `FlatChartFamily`, `FlatChartFamily.toChartFamilyData`, `FlatChartFamily.toGlobalIsotopy` (chart-level geometric output and its bridge; formal part of the producer proposal) |
| `910b8426` | `euclideanFlatChartFamily`, `twoSlabFlatChartFamily` (inhabitants of the chart-level output) |
| `b5357adc` | `exists_halfspace_homeomorph_push` (packaged alternative model push / disc displacement; not a reduction consumer) |
| `6cde4ff8` | `tubePush_bijective` (per-tube homeomorphism upgrade for bijective model pushes) |
| `7b6cf8cf` | `exists_simultaneous_homeomorphism_isotopy` (global assembly of the ambient-isotopy companion: bijective slices, disc displacement) |
| `363d24c5` | `disc_mem_modelDisc_of_chart`, `tubePush_disc_disjoint_bump`, `lashof_p309_homeomorphism_companion` (end-to-end ambient-isotopy companion on the same `TubeFamilyData`) |
| `7031718f` | `slab_p309_homeomorphism_companion`, `twoSlab_p309_homeomorphism_companion` (companion non-vacuity) |
| `94206094` | `lashof_p309_homeomorphism_companion_from_tube_charts` (companion at the `TubeChart` interface) |
| `a18ca69e` | `euclidean_p309_homeomorphism_companion_instance` (chart-interface companion instance) |
| `162a4b78` | `TubeChartProducer.toHomeomorphismCompanion`, `FlatChartFamily.toHomeomorphismCompanion` (both consumers on the producer and the thin input) |
| `e4c73edc` | `slabTubeData_D_nonempty`, `twoSlabTubeData_D_nonempty` (disc nonemptiness / non-vacuity) |

(`1ba7cde8` added `locallyFinite_of_subset`, which was removed again in `70761f00` as a
duplicate of Mathlib's `LocallyFinite.subset`; the current source does not contain it.)

The earlier review-request text and the older proof-commit table are superseded by this
section; the full per-round record remains in `coord/handoffs/DS-001-execution.md`.

## Recommended review checklist

1. **`exists_tube_push_of_model_push`** (commit `3cb99a1c`): check that its conclusion is
   exactly the per-tube input of `exists_simultaneous_isotopy` (continuous uncurried, slice
   open embeddings, `F 0 = id`, identity outside `T`, `T`-preservation, whole-image disc
   omission), and that its hypotheses are only the tube data (closed `T`, `e : T ≃ₜ H^k`,
   disc matching, `InteriorMatching`, frontier into the `< 1/4` collar) plus the model push.
   In particular, verify there is no circular assumption of the conclusion.
2. **`tubePush_isOpenEmbedding` / `isOpen_tubePush_image_interior`**: the interior open-map
   reduces to `e`-image ambient openness (`isOpen_image_e_of_isOpen`), `hΦemb`, and `e.symm`;
   the frontier/outside cases use `tubePush_eventuallyEq_id_of_frontier` and `Tᶜ`.
3. **`lashof_p309_reduction`** (commit `f54f4620`): the contract `TubeFamilyData` has no
   hidden field; the reduction is choice over the index plus assembly.
4. **Non-vacuity** (commits `3f3d9628`, `2ffcb1c0`, `9be451a7`, `f8ff524a`): the slab,
   two-slab and Euclidean L1 inhabitants and their instances; check that the
   `TubeFamilyData` fields really are the intended ones, and that `euclidean_p309_instance` is
   a genuine instance of `lashof_p309_from_tube_charts` (not a vacuous specialization).
5. **Transport and induction** (commits `f94b8bc3`, `e14e60a8`, `43883c98`): homeomorphism
   invariance; the exhaustion local-finiteness criterion; the Option insertion lemmas and
   the datum induction. Check that `TubeFamilyData.insert`'s new tube is genuinely disjoint
   from the family and that `empty` is the correct base.
6. **L1 geometry** (commits `ad67959a`, `566f66f2`, `d9d81c53`, `9be451a7`): the sharp
   hypothesis `p ∉ closedConvexHull ℝ K` of `exists_separating_functional` and its proof via
   the nearest point and the variational inequality; the half-space coordinate chain
   (`orthonormalSplitHomeomorph`, `orthComplementHomeomorph`, `halfspaceCoordinateAmbient`,
   `halfspaceCoordinate`) and the `finrank` hypotheses; the fields of `singleTubeData`
   (especially `hdisc`, `hint`, `hfront`, where the disc is defined as a coordinate
   preimage); and that `exists_singleTubeData_avoiding` really produces a datum whose tube
   avoids `K`.
7. **L4-a** (commit `70761f00`): `exists_locallyFinite_open_superset` — check the
   `ParacompactSpace` hypothesis, the pairwise-disjointness use in the cover
   `u i = M \ ⋃_{j ≠ i} S j`, and the derivation from `precise_refinement` (in particular that
   `S i ⊆ U i` follows from the covering plus `U k ⊆ u k`, and that no closedness of `U` is
   claimed).
8. **Per-tube interface and end-to-end theorem** (commits `0e3601e7`, `f8ff524a`):
   `TubeChart` has exactly the per-tube fields of `TubeFamilyData`; `toTubeFamilyData` adds
   only closedness (a field) and the `Unit` local finiteness; `lashof_p309_from_tube_charts`
   uses the compiled strict push and has no push hypotheses; the Euclidean instance's
   `iUnion_const` reduction is sound.
9. **Scope honesty**: the module proves nothing about the existence of a chart family in a
   general 4-manifold. The remaining gap is exactly the production of a pairwise disjoint,
   locally finite family of `TubeChart`s (L4-b general position + L4-c′ locally flat product
   chart), recorded in `GAP.md` and `coord/handoffs/DS-001-CX109-INTEGRATION.md`. The `GAP.md`
   note itself is documentation, not a proof.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-PROPER-TUBES \
  research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean
```

Latest fresh receipt: `coord/milestones/DS-001-PROPER-TUBES/20261018T115428Z/`
(`verification.json`, `declarations.txt`, `AllOwned.lean`, `TubeAssembly.txt`; 547 owned
declarations). Earlier receipts are listed per round in `coord/handoffs/DS-001-execution.md`.

## Status vocabulary

`AUTHOR_KERNEL_PASS_PENDING_PEER` for everything in this request. The reviewed baseline
`1e4f32c1` is independently checked (consumer-only). Nothing here is `MERGED`, and the
original Poincaré theorem is not claimed.
