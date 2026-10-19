# CX-ACTUAL-ALL-STRATA-PAIR-PASTING

Proof commit: `f1f93b5474998d1478bea647724b62e8dd160e76`, branch `agent/codex`.
Author: Codex child agent `/root/progress_claude`, **not external Claude**.
Scope: `research/git_codex/actual_all_strata_pair_pasting/` only.
Status: author-verified; immediately usable by DS080 and root consumers.
Independent milestone semantic acceptance is separate.

## Closed obligation

`Poincare4D.ActualAllStrataPairPasting.allStrataPastingHomeomorph A`:

```lean
(A.cut.lowerSet ∪ Set.range A.cut.allCellMap : Set originalW) ≃ₜ
  ({w | normalizedFamily A (w,0) ≤ 0} : Set originalW)
```

The original **entire** `Index F c` is pasted at once: all interior points,
all bottom points and all top points. Every actual original complete
`A.cut.cellMap` appears in the same source. True old-map separation gives
all-index region disjointness. Strict original-cell/kernel containment,
actual selected-function equalities and each map's outer-seam identity are
proved, not supplied by the caller. There is no absent-interior-stratum
premise and no whole-W boundaryless premise.

`exists_actual_all_cell_upper_transport` additionally produces ρ, A, E and
the real homeomorphism from that full original low-cut/cell union to the
entire original `{g ≤ c+A.b/4}` sublevel, from original F inputs only. Its
point value is explicitly `E (allStrataPastingHomeomorph A x)`; no local pair,
global desired map, spatial field, suspension or flow certificate remains
as an external assumption.

## Consumer API

Import `AllPasting` for fixed-A initial-set comparison, or
`ActualAllCellUpperTransport` for the complete original-F upper producer.
Prefix this scope's `objects/` to the existing environment. The full exported
terminal types are printed in `build/Audit-001.log`.

`allStrataPastingHomeomorph_on_region` gives the exact original local map on
each region. `allStrataPastingHomeomorph_outside_interiors` proves pointwise
identity outside every region interior.

DS080 can compose the existing `A.cut.unionHomeomorph` (from the original
actual adjunction quotient to this literal union) and this homeomorphism,
then the existing actual upper transport. That quotient task was deliberately
not duplicated here. The same original A is retained throughout.

## Actual evidence

Official Lean 4.35.0 release, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Four mathematical sources and Audit compiled with **zero warnings**.
All **29** owned declarations, including private/generated declarations,
passed transitive standard-three-axiom and unsafe/partial/implementedBy/
owned-axiom gates. Exact commands, source SHA-256 values and successful
receipts are in `verification.json`.

Dependencies include root's actual endpoint-pair pasting `6b8e18cd7`, the
actual interior pair `ef3649436c8e43eb4605c0ffd7e14e6cd2f47cb7`, finite
closed-region gluing `205a32e277b145888f13b68b4fb937a3593284b9`, and actual
whole-W upper transport `198393cc4927b09df1f5c07f64f9c979880b96ab`.

## Not included

The ambient E preserves both original ends in both directions. This scope
does **not** additionally claim preservation of ends by the entire composed
sublevel map e, or low-cut pointwise fixing. Those need their own true
relative consumers. Distinct-value iteration, infinite proper assembly,
Whitney/2–3 cancellation, proper product, smoothing, arbitrary Casson
standardness, DET and the original theorem remain unproved here.
