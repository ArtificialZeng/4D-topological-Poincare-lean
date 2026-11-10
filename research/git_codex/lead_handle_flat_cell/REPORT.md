# LEAD-CX-OB-FLATCELL proof report

The frozen central-cell obligation is proved without changing its statement:

```lean
Poincare4D.IdealHandleModel.typeIIIFlat_holds :
  Poincare4D.IdealHandleModel.typeIIIFlatTarget
```

This is `IsFlatFourCell typeIII`, for the literal product cell with base norm at most 3 and normal norm at most 1 inside the frozen `Handle`. There are no additional hypotheses and no Step 3 assumption. This result is one obligation of the ideal-handle reduction. Theorem 8.1 and the original Poincare theorem remain INCOMPLETE.

## Construction

`FlatCellNeighborhood.lean` supplies `exists_compression`. For every open neighborhood U of the closed Euclidean unit ball, it produces an open embedding of the WHOLE `E4` into U whose image of the whole closed unit ball is exactly that ball. It uses the existing `ChartPlaneFlat.compress` and its proved norm, injectivity, openness and surjectivity facts. A compact-neighborhood thickening supplies room for the compression. This is a setwise ball-preserving compression; it need not fix its individual points.

`HandleTypeIIIFlat.lean` first defines `centralProduct` as the closed radius-3 complex disk times the closed radius-1 complex disk. It proves compactness, real convexity and that this product is a neighborhood of zero. A continuous real linear equivalence identifies E4 with the complex coordinate product; it is not assumed to preserve norms. Pulling the product back along that equivalence gives a compact convex neighborhood in E4. Mathlib's `exists_homeomorph_image_interior_closure_frontier_eq_unitBall` supplies the ambient gauge-rescaling homeomorphism. Inverting it and composing the coordinate equivalence gives a homeomorphism that maps the WHOLE closed round four-ball onto `centralProduct`.

Both factors of the central product lie strictly inside radius 4. Pull back that open radius-4 product neighborhood and apply the compression helper. The resulting whole-space chart has image in the retained handle and is a continuous injective open map into its subtype. Its closed-ball image is proved equal to the entire frozen `typeIII`, including both product boundary faces. This constructs the exact witness required by `IsFlatCellOf (univ : Set E4) typeIII`; abstract contractibility or a chart of only the cell interior is not substituted.

The supplied `CompactInjectiveChart` helper and the Ambient/C′ proofs were not needed: the convex gauge theorem and existing Euclidean compression give the requisite whole-space open embedding directly. No target from those other proof packages is claimed here.

## Official validation

All builds use the supplied unchanged Lean 4.35.0 environment with 240-second / 8-GiB caps. The receipts bind source snapshots, logs and output objects. The completed receipt and exit-code ledger is in `HANDOFF.md`.

| Module | Official receipt | Exit |
|---|---|---|
| `FlatCellNeighborhood` | `build/FlatCellNeighborhood-001.json` | 0 |
| `HandleTypeIIIFlat` | `build/HandleTypeIIIFlat-001.json` | 0 |
| `AuditHandleTypeIIIFlat` | `build/AuditHandleTypeIIIFlat-001.json` | 0 |

`AuditHandleTypeIIIFlat` throws unless the endpoint is a theorem whose type is syntactically exactly `mkConst` of the frozen `typeIIIFlatTarget`, and that target originates from `IdealHandleTargets`. It also checks the endpoint proof's module origin. It enumerates every constant of both proof modules via module metadata, including private/generated declarations, and any persistent local audit declarations. Each constant must be safe, not partial, not implementedBy, not a newly declared axiom, and have transitive axioms contained in `propext`, `Classical.choice`, `Quot.sound`.

Both the audit probe and the official audit report 19 owned constants, `EXACT_FROZEN_TYPE_AND_MODULE_ORIGIN_PASS`, and `ALL_OWNED_SAFE_STD3_PASS`, and print exactly those three standard axioms for the endpoint. All three official builds passed on their first attempts. All final mathematical source files contain no proof gaps or forbidden proof shortcuts. The only helper-module warnings are style lints about `<;>`.

## Retained development failures

There were three failed probe compiles and no failed official proof builds:

- `002-FlatCellNeighborhood`: missing sqrt side condition, an incorrect openness constructor name, and addition order. Corrected in successful probe 003.
- `004-HandleTypeIIIFlat`: attempted to treat nested image equality as definitional equality. Corrected by explicit `image_image` rewriting.
- `005-HandleTypeIIIFlat`: simplification did not identify a lambda identity-image expression with the named `id` lemma. Corrected by applying that lemma directly; successful probe 006.

The import probe 001 and audit probe 007 passed. All failed snapshots and logs are preserved. Probe counts by module are helper 1, endpoint 2, audit 0; all remain below the fifteen-failure limit. No watchdog fired and no cap was changed. Only the assigned proof scope was written; the frozen sources, all other worktrees, configuration, environment and Git state were left unchanged. No installs or sub-agents were used.

The frozen model's `TARGET_FREEZE.sha256` verification passed during this run and again after the official audit; all three frozen sources were `OK`. The final handoff includes SHA256 values for every file in this scope, with its own hash supplied separately in `HANDOFF.sha256`.
