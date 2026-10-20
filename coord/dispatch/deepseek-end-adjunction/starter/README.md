# DS079 compiled CP1–CP3 assistance / Codex takeover

Author: **Codex** child agent `/root/progress_claude`, not DeepSeek and not
external Claude. These are newly proved prerequisites supplied to unblock
the measured DS079 API-mapping stall. No DS or DS4 source, index, process or
working-tree file was modified by this assistance.

`EndAdjunctionStarter.lean` proves CP1 and CP2 on the same original W and A:

* the exact original end-index Sigma of complete `A.cut.cellMap (.inr i)`
  cells, with a real `CompactSpace` instance;
* `endCellMap_face_iff`, derived from the actual original lower-face theorem
  and the actual equality of `interiorBaseline` with g on end regions;
* genuine `endAttaching`, `endAdjunction`, lower/cell copies;
* continuous and injective original cell map;
* `range_endCellMap = ⋃ i, ActualFiniteEndPairPasting.endCell A i`.

`EndAdjunctionUnion.lean` proves CP3:

```lean
endAdjunctionUnionHomeomorph A
  (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) :
  endAdjunction A ≃ₜ ActualFiniteEndPairPasting.endAttachmentSource A
```

The actual baseline's smoothness is produced from original g plus the finite
sum of the original interior correction slices; it is not an extra caller
premise. The actual lower/cell point-value formulas and the exact trace for
every subset Q of original W are retained. Interior critical points are not
assumed absent, and `interiorBaseline` is never replaced globally by g.

Namespace: `Poincare4D.EndAdjunctionStarter`.
The literal native product model is written out, avoiding unrelated alias
search. It imposes no whole-W boundarylessness assumption.

`python3 compile.py EndAdjunctionStarter EndAdjunctionUnion Audit`.
Official Lean 4.35.0, exact environment/source SHA-256 values and selected
successful receipts are in `environment.json` and `verification.json`.
The audit covers every owned declaration of both mathematical modules,
including generated/private declarations, and prints actual terminal types
and transitive axioms. It is an author gate, not an independent milestone
acceptance claim.

## Bounded successor for DS079

Use this compiled module as a dependency, with attribution retained. Do not
rebuild these Sigma/face/compactness/baseline prerequisites. CP4 is exactly
composition with the already-proved `endCellPastingHomeomorph A`:

```lean
(endAdjunctionUnionHomeomorph A hg).trans
  (ActualFiniteEndPairPasting.endCellPastingHomeomorph A)
```

Prove the lower/cell point formulas as true compositions, not identity on
the entire lower copy. Root may then assign the original-F existential
upper-sublevel composition using its already-proved producer. These
successors were intentionally left to the separately bounded DS task.

This proves no DET, cancellation, proper product, smoothing, arbitrary
Casson standardness or original Poincaré theorem. DS080's separate full
all-stratum quotient consumer is not duplicated here.
