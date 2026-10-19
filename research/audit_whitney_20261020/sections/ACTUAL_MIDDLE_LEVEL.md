# Actual W → four-dimensional middle-level DET input: bounded source audit

Author: Codex `/root/boundary_consumer_packet`. Date: 2026-10-20.
Scope: the actual capped cobordism, native regular slabs, original finite/ordered handle attachments, and directly relevant reference regular-level atlas. This is a static dependency audit plus **two fresh import-only Lean probes**, not a proof or refutation of Freedman's theorem. No original source was changed and no existing producer was rebuilt. Human mathematical confirmation: **false**.

## Decision

**The inspected actual-W chain does not yet produce a valid four-dimensional DET application packet.** It really produces the same W, its simple connectivity, native five-dimensional manifold/boundary, actual regular slab products, and separated original handle boxes. These are substantial correct inputs, but none of their signatures produces the required working four-manifold plus the actual disk/dual-sphere intersection and complement data.

This is an **unclosed formalization dependency**, not a claim that smoothing, DET, or topological Poincaré is an open mathematical problem. The already completed original puncture smoothing is not reopened by this audit. No architecture or completion percentage is changed here.

## What is actually established

| Item | Actual source and full Lean name | Precise reach |
|---|---|---|
| Same W, π₁(W)=1 | `stable435/formal/Poincare4D/Freedman/Proper/ActualWPackage.lean:41`, `Poincare4D.ActualProductConsumer.exists_actual_W_package` | From original `{M : Type u}`, topology, T2, E4 atlas, `h : M ≃ₕ Sphere4`, `p : M`, produces actual U and **ContractibleSpace W**, **SimplyConnectedSpace W**, SCI, and proper end equivalences. `W = CappedCylinder U`. Does not quantify an intermediate Morse level or disk complement. |
| Actual native smooth W | `.../CappedBoundary.lean:24,32`, `Poincare4D.CappedBoundary.cappedChartedSpace`, `.isManifold_capped` | Same subspace topology; model `E4 × EuclideanHalfSpace 1`. Smoothness needs a smooth atlas on the original puncture, now supplied by the separate completed smoothing line. This is dimension **five**, not the DET ambient. |
| Actual boundary | `.../CappedBoundary.lean:39,57,65,71`, `.boundary_eq_ends`, `.disjoint_ends`, `.side_boundary_empty`, `.four_dimensional_model_finrank` | Boundary is exactly bottom(P) ∪ top(U), disjoint; no additional side boundary. Finrank result is **5**. It identifies the boundary of W, not the boundary of a generic level `{g=a}`. |
| Literal regular level/slab | `research/terminal_codex_wave_20261018/proper_joint_handles/resume-006/NativeSlabHomeomorph.lean:18,42`, `Poincare4D.NativeRegularSlabProduct.NativeSlabProductRealization`, `.native_slab_product_of_complete_family` | Constructs `({x : W // g x=a} × {t : ℝ // t∈Icc a b}) ≃ₜ {z : W // g z∈Icc a b}`, with the actual flow, height formula, and both ends respected. Its level is a literal subtype with topology. The result does **not** provide its E4/halfspace atlas, simply connectedness, π₁-goodness, or a disk family. |
| Actual Morse/ordered data | `.../proper_joint_handles/resume-012/ActualOrderedSlabAttachments.lean:50`, `Poincare4D.OrderedInteriorSlabs.exists_actual_joint_handles_and_ordered_slab_attachments` | Original h,p plus the chosen smooth puncture atlas produce actual proper g, regular cofinal levels, real Morse charts, and ordered interior attachments on the same W. This declaration carries the smooth atlas explicitly; it can consume the completed smoothing result. |
| Scope of existing ordering | Same file:24, `Poincare4D.OrderedInteriorSlabs.HasOrderedInteriorSlabAttachments` | Ordered u–v slab conclusion requires **both original end functions regular throughout Icc u v** (lines32–33), not merely at endpoints. Recursive full-face adjunction and whole-upper homeomorphism are real, but do not themselves reorder/cancel to a middle-level 2/3-handle configuration. |
| Real separation | `.../proper_joint_handles/JointHandleSeparation.lean:211,234,246`, `Poincare4D.ProperJointHandles.InteriorFamily`, `.JointFamily`, `.exists_joint_family`; `research/git_codex/all_strata_common_cut_attachment/AllStrataAdjunction.lean:20`, `Poincare4D.AllStrataCommonCut.oldMaps_separated` | Different critical-point **closed handle/half-handle boxes** are disjoint in W, including mixed strata. These are not the later attaching/belt S² families in one four-dimensional middle level, and do not imply disjoint Whitney disks or π₁-negligible complements. |
| Actual critical complement | `research/git_codex/all_strata_common_cut_attachment/AllStrataCriticalComplement.lean:31,35,64`, `Poincare4D.AllStrataCommonCut.CutFamily.isClosedEmbedding_allCellMap`, `.complement_isOpen`, `.regular_off_cells` | Union of original cells is a closed embedding; its complement is open, and the original functions have no relevant critical point outside it. **No fundamental-group conclusion** is stated. “Regular complement” here means differential noncriticality, not π₁-negligibility. |

All listed C-relative source paths mean `/Users/zeng/Lean4D-worktrees/codex/…`; the original terminal-wave sources are also preserved under the historical L root. Full implicit typeclass and universe binders are recorded by the fresh `#check @...` probes below. In particular the original W package is universe-polymorphic, while the currently inspected ordered/all-strata assemblies use `M/P : Type`.

## The four-dimensional manifold infrastructure is present, but is not this actual packet

The reference library has genuine regular-level chart and smooth embedding producers, so “there is no regular-level manifold infrastructure” would be false:

- Full source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/RegularLevel/Collar/LevelAtlas.lean`.
- `DifferentialGeometry.Manifold.RegularLevel.levelChartedSpace`, line135.
- `DifferentialGeometry.Manifold.RegularLevel.levelIsManifold`, line145.
- `DifferentialGeometry.Manifold.RegularLevel.isSmoothEmbedding_level_inclusion`, line222.

Their **complete implicit precondition shape** is:

```lean
{m : ℕ} {H : Type u} [TopologicalSpace H]
{M : Type v} [TopologicalSpace M] [ChartedSpace H M]
(I : ModelWithCorners ℝ (MorseModel (m+1)) H)
[I.Boundaryless] [IsManifold I ∞ M]
{f : M → ℝ} {a : ℝ}
(hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
(hr : ∀ x, f x = a → mfderiv I 𝓘(ℝ,ℝ) f x ≠ 0)
```

The first returns a `ChartedSpace (MorseModel m) {y // f y=a}`; the second proves its smooth manifold structure; the third proves its actual inclusion is smooth embedding. At m=4 these are four-dimensional levels of a **boundaryless** five-dimensional ambient. A native Icc capped W has a boundary. Thus this exact API cannot simply be instantiated on all W by omitting `[I.Boundaryless]`. A genuine interior restriction/model-coordinate adapter, and a separate compatibility treatment for any included end intersection, must be supplied for the selected actual level. The inspected native product/ordered attachment sources do not make that construction.

This observation does not prove that a suitable selected level must meet the ends or that a boundaryless choice is impossible. The missing obligation is to specify and construct the intended actual DET ambient and its relationship to the original handle decomposition.

## Required DET data versus actual producers located

| Required geometric datum | Producer located on this actual chain? | What cannot substitute for it |
|---|---|---|
| An identified connected four-dimensional working manifold, including the intended boundary model and correct maps into W | **No complete actual packet located.** Generic reference regular-level atlas exists as above. | Five-dimensional native W chart; a level subtype; slab product alone. |
| Good π₁ of that working manifold | **No.** Actual proof gives π₁(W)=1. | `SimplyConnectedSpace W` or `ContractibleSpace W` with the ambient changed to a level. |
| Actual generic immersed disk family with the required locally flat embedded boundary | **No output of the inspected W/Morse/attachment declarations.** | Embedding an entire handle into W; disjoint original critical-point neighborhoods. |
| Actual algebraic dual sphere maps and required intersection/self-intersection equalities | **No.** No such sphere family is an output of the inspected chain. | Abstract handle counts, hypothetical matrix identity, vanishing ambient H₂, or merely names “dual”/“framing”. |
| Required framing data and its relation to the actual disk/sphere family | **No such DET-specific output located.** Original local handle parameterizations are real. | Product coordinates on the original local Morse handle alone. |
| π₁-negligible removal or an identified good fundamental group after removing the relevant neighborhoods | **No.** `regular_off_cells` says only that a derivative is nonzero. | Open complement, injective map, local flatness, or ambient simple connectivity. |
| Later geometric duals | **Not produced here.** | Must not strengthen the intended DET output by arbitrarily demanding all geometric dual spheres be embedded. Root's independent PRT Theorem A source check reports the allowed output is generic immersed geometrical duals; this audit does not replace that source check. |

The actual proper h-cobordism → DET input producer is therefore **not established by any of the inspected signatures**. This is a bounded negative finding on the actual dependency chain, not a proof of absence from every historical experiment in the repository. No global keyword census was used as a completion metric.

## Precise handoff boundary

The next eventual DET consumer must name its actual four-manifold A and the actual attaching/belt/immersed sphere-disk maps, then prove the exact topological and intersection/framing conditions for **those same objects**. Any later replacement `A ↦ A \ ν(disks)` must carry a proved group-control map; π₁(W)=1 cannot silently follow that replacement. Current regular slab flow, original full-face adjunction, and finite compact correction results may remain useful prerequisites. They do not close this packet by themselves.

There is a second, independent outstanding geometric boundary already explicit in `research/git_codex/all_strata_common_cut_attachment/WholeUpperComparisonContract.lean:28`: `CutFamily.WholeUpperComparison` still takes the relative whole-upper homeomorphism and end/deep properties as **structure fields**; `entireUpper` composes it with the proved union adjunction. It is not an established all-strata producer merely because its consumer compiles. Current end rounding work is directed at supplying that field, and is separate from the still unbuilt DET-specific middle-level packet.

## Verification and provenance

Fresh probes (official pinned Lean 4.35.0) are only checks of imported declarations and their signatures/axioms:

1. `../probes/actual_middle_level/MiddleLevelProbe.lean`: 10 exact actual-chain declarations, `#check @...` includes all implicit binders; transitive axiom collection enforces only `propext`, `Classical.choice`, `Quot.sound`. **exit0**. Full signatures and results: `probe.log`; invocation/source SHA and duration: `receipt.json`.
2. `../probes/actual_middle_level/ReferenceLevelProbe.lean`: 3 exact reference regular-level declarations, full implicit signatures and `#print axioms`. **exit0**, the same standard three axioms only. Evidence: `reference-probe.log`, `reference-receipt.json`.

The reference probe intentionally uses the original reference `.olean` bank separately: the first actual producer bank has an incomplete `DifferentialGeometry` directory and cannot resolve the additional LevelAtlas import. The initial missing-object diagnostic and an unsupported pretty-print option failure were preserved; neither was a mathematical defect. No dependency was rebuilt to work around them.

Existing author/root evidence reused: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/parametric_compactification/resume-019/root-acceptance.json`, status `ROOT_ACCEPTED`, same-value full original interior cluster adjunction; 104 owned declarations, standard axioms, zero diagnostics. Its old “distinct-value composition open” note is historical: resume-012 now contains the genuine ordered interior producer. This audit reads the later source rather than treating that old wording as current truth.

Source-read independence: this reviewer previously implemented the newer native end-family atlas adapters and local compact correction; those do not provide any of the missing DET-specific properties and are not counted as independent new verification here. The actual W package, regular slab product, reference LevelAtlas, and original ordered/full-face attachment producers were authored elsewhere.

No math source, task queue, architecture, completion percentage, or other agent's worktree was modified. No Git staging/commit was performed for this audit; root integrates this section.
