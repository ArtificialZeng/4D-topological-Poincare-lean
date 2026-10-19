# Independent L2 review: finite original end-cell pasting on actual W

Verdict: **PASS_EXACT_BOUNDED_MILESTONE** for the four mathematical sources frozen at **6b8e18cd762c58ff9aef6dad33e341955a86e6eb**, subject to the explicit scope below.

Reviewer: independent Codex subagent `/root/native_spatial_field_peer`. I did not author these four modules. This is a new assembly-milestone audit, not repeated routine review of every older DeepSeek helper.

The accepted statement simultaneously pastes all original bottom/top cell pairs on the unchanged actual `ProperCobordism.CappedCylinder U`, retaining every original interior correction in the baseline. It then composes the resulting subset homeomorphism with the actual normalized-to-original-upper transport. It does **not** yet replace the interior corrections by all original interior attached cells.

## Exact sets and nonvacuity boundary

The code defines, with the same actual A and original F:

```lean
interiorBaseline A x =
  g x + ∑ i : Index F c, match i with
    | .inl p => correction A (.inl p) (x,0)
    | .inr _ => 0

endAttachmentSource A =
  {x | interiorBaseline A x ≤ c-A.b/4} ∪ ⋃ i, endCell A i
endAttachmentTarget A = {x | normalizedFamily A (x,0) ≤ 0}
```

`EndIndex` is the actual sum of original bottom and top critical-point index types at c. The `endCell` branch is the range of the complete original physical map `bottomHalf`/`topHalf`, using `closedHandle (F.bottom/top.D p.val)`, the original extent `F.bottom/top.e p.val`, and **all** `x : Cell` through `parameters (bottomCut/topCut A p) x`. The cell is not replaced by a point, shortened to an artificial boundary, or assumed to inhabit a stratum. Finite/empty index cases are both permitted by the actual finite index construction.

No hypothesis declares interior critical points absent. They remain in the actual sum on the source and in the actual global normalized family on the target. Thus this is a real end-cell theorem, while its remaining interior task is explicit.

## PASS / MISSING interface table

All source line numbers refer to the original four frozen files, reproduced byte-for-byte under `snapshot/` in this review package.

| Interface | Result | Exact existing Lean evidence and semantic check |
|---|---|---|
| All original interior corrections → actual retained baseline | PASS | `ActualFiniteEndPairPasting.interiorBaseline`, `InteriorBaselineAndEndCells.lean:27`, is the literal original g plus every interior correction. No no-critical-points premise is added. |
| Whole original end-cut cells → `endAttachmentSource` | PASS | `endCell`, line 40, and `endAttachmentSource`, line 50, retain the entire original Cell domains, original physical end maps, original handle charts/extents and same A cuts. They do not substitute a model cell space as W. |
| Actual correction kernels and whole caps lie strictly in each region interior | PASS, existing producer consumed | `endKernel_subset_interior` / `endCell_subset_interior`, `ActualFiniteEndPasting.lean:28,35`, invoke the actual strict-energy/native-image interior producers. The underlying statements are for original kernels and every original cap point, not caller-supplied gluing hypotheses. Existing DS-078 consumer evidence is reused; its whole historical library is not recompiled. |
| Actual native end-region closedness and pairwise disjointness | PASS, existing producer consumed | `ActualNativeRegionContainment.nativeEndRegion_isClosed` follows from compact actual native image and original Hausdorff W. `nativeEndRegions_pairwise_disjoint` follows from containment in the pairwise separated original maps. The finite pasting call supplies these real theorems, not new assumptions. |
| Source restricted to one actual region = actual local source | PASS | `source_inter_region_eq_local`, `InteriorBaselineAndEndCells.lean:102`. The interior baseline becomes g on that end region because every other original-stratum correction vanishes there; disjoint region uniqueness removes other end-cell branches. Both directions are proved. This is a regional equality, not a global deletion of interior corrections. |
| Actual source/target restrictions → genuine local pair | PASS | `endRegionPair`, `NativeEndSeamFixing.lean:69`, has exactly `(endAttachmentSource A ∩ nativeEndRegion A i) ≃ₜ (endAttachmentTarget A ∩ nativeEndRegion A i)`. `Homeomorph.setCongr` only transports the proved source equality and intersection order; the actual native bottom/top pair map is retained. |
| Original W noninterior seam → local pair pointwise identity | PASS | `bottomPair_fixes_seam` / `topPair_fixes_seam`, lines 27 and 47, lift an actual source point into the original native source coordinates. If its energy were strictly below R₂², the genuine strict-energy native-interior theorem would contradict seam membership. The resulting energy≥R₂² is the actual outer-fixing hypothesis of the original pair. `endRegionPair_fixes_seam`, line 81, transports this equality without changing point values. No closed image is asserted globally open and no Boundaryless atlas is placed on W. |
| Outside all actual region interiors → source/target membership iff | PASS | `endSourceTarget_outside_interiors`, `ActualFiniteEndPasting.lean:46`: strict support/cap containment excludes both every end kernel and every end cell there. `jointFunction_eq_interiorBaseline` removes only those end corrections. Literal H0 then equals `interiorBaseline-c+b/4`; arithmetic proves the iff at exactly c-b/4. |
| Unique local choice → inverse of finite pasted map | PASS | Read the existing `finiteRegionMap_on_region`, `finiteRegionMap_leftInverse` proof bodies in `FiniteClosedRegionPairPasting.lean`. Pairwise disjointness gives the unique actual region, and local target membership keeps its image inside the same region. Reverse local maps and identity outside give both inverse laws. There is no circular assumption of a global inverse. |
| Finite pasted forward and inverse continuity | PASS | Read `continuous_finiteRegionMap` and `symm_fixes_seams` in that same existing source. On the actual source subtype, the regions and complement of their interior union form a finite closed cover. Local map continuity and seam identity give forward continuity. Inverse seam identity is derived from forward fixing and the outside membership iff; the same finite closed-cover proof gives inverse continuity. The argument does not require S itself globally closed and has no hidden infinite locally-finite assumption. |
| All original end pairs → actual global subset homeomorphism | PASS | `endCellPastingHomeomorph`, `ActualFiniteEndPasting.lean:76`, consumes the actual finite index, actual closed/disjoint regions, actual local pair, outside iff and seam fixing. `_on_region` and `_outside_interiors` preserve the literal underlying map formulas. |
| Original F → literal original-upper transport of this source | PASS | `exists_actual_end_cell_upper_transport`, `ActualEndCellUpperTransport.lean:26`. Its exact original-F/hends/hc/positive-η/smooth-g/compact-sublevels/two-baseline inputs internally obtain the same A and actual ambient upper-transport E. The final e is `endCellPastingHomeomorph A` followed by the actual normalized-to-g-upper subset homeomorphism; the underlying point formula is proved. No local pair, gluing, field, suspension, flow or wanted homeomorphism certificate is added as an input. |
| All interior correction terms → complete original interior attached-cell union | MISSING / outside this milestone | The source intentionally still has `interiorBaseline A`, not original g plus all three strata of attached cells. These four files do not prove the missing interior-cell replacement. |
| Entire composite subset map e preserves each original end | MISSING / unclaimed here | The final theorem proves end-range membership iff for ambient E and E⁻¹. It does not separately assert that the earlier `endCellPastingHomeomorph` or full composite e has this property. This extra pair assertion must not be inferred merely from E's end preservation. It is not an omitted hypothesis of the theorem actually accepted. |
| Pointwise relative deep fixing, full cancellation/product/DET/Poincaré | MISSING / outside this milestone | None is a conclusion of root commit 6b8e18cd7. A later separate relative transport package does not retroactively enlarge this commit's accepted statement. |

## Independent actual-source and kernel verification

The four mathematical `.lean` sources were extracted directly from Git commit 6b8e18cd7 into this package's `snapshot/`, with their exact Git source paths and byte hashes in `SOURCE_MANIFEST.json`. They were compiled in order into this package's **initially empty** `objects/`. The original author's `actual_finite_end_pair_pasting/objects` prefix was removed from the inherited dependency path. `INDEPENDENT_OBJECT_PATH_CHECK.json` records that no other dependency path supplied any of these four logical modules. Old accepted dependencies were reused, not rebuilt.

`Audit.lean` checks every declaration owned by the four modules, including private/generated names, requires each module to occur and the exact recorded total of **34**, and rejects owned mathematical axioms, unsafe/partial/implementedBy declarations and transitive axioms outside the standard three. It additionally prints the actual baseline and source definitions, exact local/global/final theorem types, and explicit principal `#print axioms` results. Exact commands, source bytes, durations, exit codes and logs are preserved in build/ and VERIFICATION.json.

No original author mathematical source was edited. This acceptance is an independent bounded formal and source-semantic L2 review; it is not a claim that a human expert has confirmed the full Freedman theorem correspondence. No global completion percentage is changed.
