# Independent semantic review: actual original-W whole-clock strip

**Decision: PASS for the displayed local supplier types.** No concrete mathematical defect found. This is not acceptance of a complete relative (5,4) handle exchange, an ambient isotopy, or a product theorem.

Reviewer: Codex source reviewer, independent of the six Lean proof modules. The reviewer previously wrote only the BLL primary-source note; no Lean source for this packet was authored by this reviewer.

Reviewed frozen packet: `research/git_codex/actual_relative_handle_trace/READY_FOR_COMMIT.json`, six accepted mathematical modules, their seven final receipts including `Audit-001`, the displayed audit source/log, and directly relevant supplier definitions. Source commit was pending root's host commit when review began. The scope is the frozen source-manifest pins below, not arbitrary future edits. No compilation, dependency rebuild, all-library hash census, source alteration, Git mutation, task-state or UI operation was performed.

## Actual conclusion and exact context

Namespace: `Poincare4D.ActualRelativeHandleTrace`.

Terminals:

- `exists_original_bottom_whole_clock_trace F n i`, `source/ActualOriginalBottomClockTrace.lean:27`.
- `exists_original_top_whole_clock_trace F n i`, `source/ActualOriginalTopClockTrace.lean:27`.

Context is the original smooth `P : Type`, charted by `Euclidean4`, `IsManifold ... ∞ P`, `T2Space P`, open `U`, and `R : OriginalRealization U`. This review does not replace any preceding derivation of that smooth context from the original topological theorem.

For **the supplied** `F : CofinalFamily R` and original `n`, put `D = F.stage (n+1)`, `Q = physicalRefinement D`, and `S = (Q.bottom i).physical` or `(Q.top i).physical`. The theorem constructs a positive axis extension and an actual closed embedding into the literal `CappedCylinder (U : Set P)`, agreeing with the same selected calibrated map on its entire core, and controlled inside `interior (physicalTail F n)`.

The source is literally `(Icc (-ε) (1+ε) × closedBall (0 : Fin 3 → ℝ) r) × I`. The function-space norm makes the transverse ball a sup-norm cube. No Euclidean round-ball interpretation is needed or silently supplied.

## Interface-by-interface decision

| Check | Decision | Evidence and semantic reason |
|---|---|---|
| One actual positive extension width, not a supplied width/certificate | PASS | `exists_extended_strip_in_open` first gets uniform margins for both compact complete feet. The bottom/top controlled-width proofs intersect the open chart source with the preimage of `O`, then use `ε = min ζ (min η0 η1)`. Each margin is positive; final `ε < 1/4`. |
| All closed transverse labels and all physical clocks | PASS | Every quantified parameter ranges over the full `Metric.closedBall` and `s : I`, including lateral boundary, `s=0` and `s=1`. The compact-foot lemma uses `closedBall × I`, not its interior or zero section. |
| Central strip is SAME calibrated whole map, at every clock | PASS | `stripAmbient_core` is literal `rfl`. `hcore` consumes `S.smooth.restriction q` for arbitrary `q : WholeHalfHandleDomain r`. No new chart/map is selected separately on different clock slices. |
| Old retained-side readout on the whole extended strip | PASS | On `0 ≤ axis ≤ 1`, `S.retained` gives exactly the two feet and is transported by the same restriction equality. On each external wing, the already proved uniform ambient foot germ gives the same old retained set. The resulting iff is `retainedSet R m ↔ axis ≤ 0 ∨ 1 ≤ axis`. |
| Full feet and seams, not only centers/physical-zero labels | PASS | Previous item holds for every transverse label and every `s`. Its restrictions at axis `0` and `1` are full-foot equalities to actual `G`, by `hcore`. This includes the roof/free-face intersections. |
| Closed embedding including the entire free face | PASS | `f` is the same smooth chart on `stripAmbient`. Injectivity is chart injectivity on actual source plus injectivity of the half-clock parameter map. The whole domain is compact and the actual W is Hausdorff, giving `f.continuous.isClosedEmbedding`; no interior-only embedding was substituted. This does not identify the image's ambient frontier. |
| Physical clock is the actual native W coordinate | PASS | `S.clock` and `halfClock s = s/2` give `Wclock = width*s` at bottom, `Wclock = 1-width*s` at top. The equalities quantify over the entire extended strip, not merely the core. |
| Correct literal end, and no opposite-end contact | PASS | `mem_bottom_iff_clock_zero` / `mem_top_iff_clock_one` are proved from the literal capped-cylinder definitions. Positive width gives the zero-clock iff. Width bounds and `0 ≤ s ≤ 1` exclude the other physical end. |
| Original physical base at the zero slice | PASS | On original core labels, `hcore` followed by existing `calibrated.zero` gives the original bottom/top image of the same `calibrated.base.map`; `zero_original` identifies it with the same original neat tube. No new parametrized base appears. Outside original axis `[0,1]`, the theorem only claims the extended actual chart and correct end, not an old base formula on nonexistent original labels. |
| Same original stage/member, no hidden reselection | PASS | `physicalFamily D` is definitionally `(physicalRefinement D).family`; its `Sb/St` are the `.physical.smooth` fields of those exact `Q.bottom/top` members. Thus the range theorem used for control concerns the same `S`, not the old pre-refinement whole image. |
| Local derivative hypotheses discharged at original terminal | PASS | `bottomStageDerivativeSigns D i` / `topStageDerivativeSigns D i` use derivatives of the same original excursion pieces and original `R.data.*_smooth`. The displayed final types have no added sign premise. |
| Local open-control and source hypotheses discharged | PASS | The central whole range lies in next `Aphys` by `bottom_range_subset_Aplus` / `top_range_subset_Aplus` for `G = physicalFamily D`. `physicalTail_next_subset_interior F n` puts it in the previous open physical tail. This is the `hwholeO` used with `O = interior (physicalTail F n)`. Source extension and seams are then constructed internally. |
| No unproved stronger support band | PASS | The actual control is `interior (physicalTail F n)`. No theorem claims exclusion from `physicalTail F (n+2)` or membership in `actualBand F n`. The report/task specification correctly preserves this distinction. |
| No desired strip/trace/source input at original terminal | PASS | The final explicit parameters are `F`, `n`, and the actual dependent original member `i`, after the original manifold/U/R context. The intermediate `S`, derivative and open-`O` hypotheses do not survive as new assumptions. |
| Kernel/axiom evidence for the displayed packet | PASS (author evidence read) | All six final receipt exit codes are 0; all six mathematical logs are empty. `Audit-001` exits 0, checks all 21 owned declarations including 4 generated/internal helpers, rejects nonstandard axioms and owned axioms, and checks unsafe/partial/implementedBy flags. Twelve explicit `#print axioms` outputs contain only `propext`, `Classical.choice`, `Quot.sound`. No independent rebuild was required or performed. |

## Source pins and compilation evidence

The frozen manifest and corresponding final receipts agree on these source pins; each receipt records the same before/after source hash. These pins identify the reviewed packet and do not constitute a new transitive dependency hash census.

| Module | Source SHA-256 | Final receipt |
|---|---|---|
| `WholeClockStripParameters` | `9ee8cb60e8fed395932ab4a8b3ee8b6f7c81b8117d72cf6f0ad2c5948895f004` | `WholeClockStripParameters-002.json` |
| `ActualWholeClockStripWidth` | `39189cd1a9796c51248dcc8ac4f48a404586f757e8e7d13e1297e6936d7bc080` | `ActualWholeClockStripWidth-003.json` |
| `ActualBottomWholeClockTrace` | `b44b4d5ec323e3be26977f9ba73a1c6bc9ef9864995b865dc1cf43bd2cfc3da0` | `ActualBottomWholeClockTrace-002.json` |
| `ActualTopWholeClockTrace` | `4d3e65b7c47547d752619313dc14f46273eaf236d7917a0afc5af00605489b11` | `ActualTopWholeClockTrace-001.json` |
| `ActualOriginalBottomClockTrace` | `3996b6e5bc2488f33b7773806678d5c775d312eedd820230c7de1a5b87c21c65` | `ActualOriginalBottomClockTrace-001.json` |
| `ActualOriginalTopClockTrace` | `7448663fee3d86d1adf67dd149d8420c4c5adca1d0fb1041d9f1ab186a218849` | `ActualOriginalTopClockTrace-001.json` |
| `Audit` | `39b0a7182b4a76b1def9366cf57f92d2e825226d308e79298234c0ba8181dd51` | `Audit-001.json` |

Final audit completed at `2026-10-21T00:32:08.091350+00:00`, after both original terminal builds. Counts by owned module are `13 + 2 + 1 + 3 + 1 + 1 = 21`.

## Correctness boundary and remaining obligation

This is a genuine **local original-W full-clock supplier**, not a definition-only model, a physical-zero-square-only result, or an assumption of the wanted positive-clock seam. It resolves the specified local compatibility obligation.

It does **not** construct the other cut, prove a full attaching-face comparison between two independently defined trace cobordisms, compare complete incoming/outgoing faces, or establish an identity outside a compact region. It does not imply a homeomorphism `Aold → Aplus` preserving the whole physical trace; such an assertion would be the wrong component-changing consumer. It also does not prove relative handle exchange, levelwise π₀ injectivity, Whitney moves/DET, cancellation, a global proper product, or the original Poincaré theorem.

The earlier failed cylindrical-adjunction draft is explicitly excluded from the accepted six modules and all owned audit/imports. It was not used as evidence here. BLL65's source discussion is context for the remaining exchange obligation, not a substitute for it.
