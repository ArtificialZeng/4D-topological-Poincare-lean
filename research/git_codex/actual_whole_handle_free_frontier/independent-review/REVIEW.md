# Independent semantic review: actual whole-handle free frontier

**Candidate:** `74f42548188f55623b72af8453a54b64045345d8`. **Result: PASS for the stated local frontier package.**
Reviewer: Codex non-author agent `whole_free_frontier_semantics`. This is a bounded independent semantic review, not integration acceptance. No Lean source, dependency objects, task state, Git history or UI was changed; no new Lean compilation or audit probe was run.

## Statement actually checked

For the existing smooth `OriginalRealization U`, any `F : CofinalFamily R`, `n`, and member of the **same** `physicalFamily (F.stage (n+1))`, the actual calibrated whole map `G` satisfies

```text
G q in frontier (physicalTail F (n+1))
  iff ||q.normal : Fin 3 -> R|| = radius OR q.originalClock = 1.
```

This is an ambient frontier in the literal `CappedCylinder (U : Set P)`, not a frontier relative only to the selected handle. The normal has the unchanged sup norm. The terminal result concerns the chosen physical refinement; it does not identify that refinement with an earlier unrefined whole map.

## Checked obligations

| Obligation | Result | Evidence / reason |
|---|---|---|
| `original-context` | PASS | Final terminals quantify only the existing original smooth realization R, F, n and dependent selected member; they do not quantify an extra frontier/cover/source/seam certificate. |
| `same-physical-refinement` | PASS | physicalFamily D is (physicalRefinement D).family and physicalTail F (n+1) is its literal Aplus. No equality with the older unrefined D geometry is asserted. |
| `complete-whole-domain` | PASS | q ranges over WholeHalfHandleDomain, including both complete axial feet, normal closed cube and the full original unit clock. |
| `sup-norm` | PASS | The displayed normal is explicitly Fin 3 -> R with the existing Pi sup norm. No EuclideanSpace norm or round-sphere conversion is introduced. |
| `necessary-direction` | PASS | The forward alternative is the existing finite strict-interior result, instantiated using original stage derivative signs for the same physical family. |
| `actual-foot-supplier` | PASS | bottomWholeFoot/topWholeFoot are chosen from existing actual corner-chart theorems without frontier hypotheses. The selected chart fixes whole-foot labels and supplies actual retained-side and same whole-image readings. |
| `actual-free-supplier` | PASS | free_point_source follows from whole_source and the proved retained iff at strict axial interior; it has no frontier premise. freeNativeChart is an open target-complement restriction of the same native chart. |
| `complete-aplus-isolation` | PASS | Finite closed disjoint actual whole ranges give an open isolation containing the selected entire range; enlarged_iff_selected reduces literal complete Aplus to old retention union that selected range. |
| `escape-clock-legality` | PASS | escapePath native clock is a convex combination of the original native clock and 3/4, hence remains in I, including at physical clock zero. Whole original clock one is native clock 1/2. |
| `escape-foot-corners` | PASS | For positive path time the axis moves strictly into (0,1), also from either foot; old retained halfspaces are then excluded. Normal multiplication by 1+t and/or clock motion escapes the closed box. |
| `local-source-use` | PASS | The proof does not assume the entire path stays in a chart. Pulling back an assumed open interior neighborhood through the actual chart gives a nonempty open set in I, which contains a positive parameter satisfying the source condition. |
| `no-frontier-circularity` | PASS | The reverse proof uses the actual foot/free suppliers and isolation directly. It never invokes a frontier-atlas existence theorem whose input is the frontier conclusion. |
| `both-literal-ends` | PASS | Bottom and U-valued top are proved separately. Original signs are supplied internally; the complete whole map misses the opposite literal physical end. |
| `exact-image-end-laws` | PASS | The ambient intersection equals the image of normal-boundary OR roof. Its own physical-end intersection equals the image of normal-boundary AND original clock zero; feet or the physical zero face alone are not added as free faces. |
| `recorded-kernel-audit` | PASS | Six fixed candidate receipts have exit 0 and unchanged before/after source fields. Audit001 covers all 24 owned declarations (18 named plus 6 generated), 18 explicit print-axioms queries, only propext/Classical.choice/Quot.sound, and no owned axiom/unsafe/partial/implementedBy. |

All five immutable mathematical proof bodies were read. Exact main locations: `WholeFreeFrontierEscape.lean:15-89`; `ActualWholeFreeFrontierNecessary.lean:25-46`; `ActualBottomWholeFreeFrontier.lean:50-109`; identical separately instantiated top proof at `ActualTopWholeFreeFrontier.lean:50-109`; final iff, image, end-intersection and opposite-end statements at `ActualOriginalWholeFreeFrontier.lean:26-134`.

Necessary dependency checks were limited to the cited actual suppliers: `FinitePhysicalLocalCharts.lean:45-113`, `OpenFootPairChartData.lean:18-32`, `NativeWholeImage.lean:21-78`, `ActualFreeFaceCharts.lean:55-63,200-208`, `ActualFiniteBranchIsolation.lean:44-112`, `ActualFiniteIsolatedCharts.lean:48-67`, `FiniteStrictHalfhandleInterior.lean:100-131`, and `OriginalPhysicalStageRefinement.lean:30-42`. In particular, no frontier-dependent `exists_whole_*_chart` result is used in the new reverse proof.

## Primary-source correspondence and scope

Freedman, *The topology of four-dimensional manifolds* (1982), printed pp.440-441, local `research/sources/freedman1982.txt:3544-3584`, explicitly requires successive modifications of actual end triples and an index-one handle-pair exchange of dimensions (5,4), followed by the opposite-end operation. The candidate supplies one concrete local face-identification ingredient for that operation. For the rectangular local model `I x D3 x I`, the nonphysical remaining face is `I x ((boundary D3 x I) union (D3 x {{1}}))`; that is the candidate's normal-boundary OR roof formula. Its intersection with the distinguished physical face at original clock zero is `I x boundary D3 x {{0}}`. This model-to-code correspondence is the reviewer's explicit elementary boundary calculation, not a claim that Freedman's paper states the displayed Lean theorem verbatim.

The prior BLL65 primary-source note under `actual_relative_handle_trace/primary-source/` correctly records that generic handle-tracing methodology is not itself a ready-made proof of the relative (5,4) exchange. This review did not re-audit that PDF. It directly checked the local Freedman passage above and the candidate's actual formulas; it does not close the broader exchange by citation.

## MISSING beyond this package

- **`actual-relative-exchange` — MISSING:** Not established here: a complementary changed cut, full exchange comparison and its support/iteration laws.
- **`component-map-improvement` — MISSING:** Not established here: same-stage physical trace component-map injectivity or the full back-and-forth improvement.
- **`deep-final-theorems` — MISSING:** Not established here: isotopy, Whitney move, DET, geometric 2/3 cancellation, proper product or the final Poincare theorem.

No concrete defect or additional hypothesis was found in the bounded package. The build claim above is supported by the immutable author's final receipts (Escape003, Necessary002, Bottom004, Top001, Original001, Audit001); it is not presented as a fresh independent recompile. The reviewed declarations and audit policy are scope-matched, and neither kernel compilation nor this semantic PASS is being used to claim the original theorem complete.
