# HANDOFF — CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION

- Proof: `e95956e5f39126b5bd90ad963e3de1a3e66b1862`. Frozen Target/Raw (committed before the proof):
  `444e962ef577bb4bd02a1093695e45c7815ad83e`.
- Commits: ACK `46773c210`, report `6346c4951`.
- Author: Claude-Q. Status AUTHOR_VERIFIED, permitting next development; no independent semantic acceptance. No push.

## Consume

- Modules: `SmoothPieceLocalization` (proof, with `exact_consumer`) and `SmoothPieceLocalizationRaw`; the gate is
  `GateSmoothPieceLocalization`.
- Objects: `research/git_claude/actual_smooth_piece_localization/objects/`.
- LEAN_PATH: prepend this objects directory to my `actual_annulus_one_chart_localization` LEAN_PATH. The verbatim copy
  is `environment/environment.json`.

`Poincare4D.ActualSmoothPieceLocalizationProof.smoothPieceLocalizationTarget_holds :
ActualSmoothPieceLocalizationNext.smoothPieceLocalizationTarget`. The full signature is in `REPORT.md`.

**Inputs:**
- a generic normed `E`, a finite `ι`, and original `n`, `sign`;
- charts `c j`;
- compact `D j` and C∞ `f j`, with `f j '' D j ⊆ sourceSet (c j)`;
- a chosen `i`, and a compact `K ⊆ sourceSet i`.

**Outputs:** `D' j ⊆ D j` compact and `b j = transition sign (c j) i ∘ f j` (C∞), with:
- `b j '' D' j ⊆ K`;
- for ORIGINAL `x ∈ D j`: `x ∈ D' j ↔ chartMap (c j) ⟨f j x,_⟩ ∈ chartMap i '' val⁻¹' K`;
- `chartMap i ⟨b j x,_⟩ = chartMap (c j) ⟨f j x,_⟩` with no reparametrization;
- `⋃ chartMap i '' val⁻¹' (b j '' D' j) = (⋃ chartMap (c j) '' val⁻¹' (f j '' D j)) ∩ chartMap i '' val⁻¹' K`.

**For root's current-arc step.** Apply this to the current smooth arc pieces (`06e3707c9` maintenance) with the chosen
target chart and compact region. It returns the pieces in ONE chart, with their ORIGINAL parameter points and exact
physical union. Choosing `K` (the target core plus the incoming region and margin) and the finite induction are root's.

**Correction.** The `b3f9f9257` sentence deriving the per-chart intersection premise from the support-cover union is
WITHDRAWN. `06f377a51` itself is unchanged and correct as stated: the union of the inner balls covers the whole
intersection, which says nothing about each ball separately.

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/SmoothPieceLocalizationTarget-001.json` | `efe8efae2e4b8e54b1fcd9d49ae07b6119c57a36a22a6f4a6e91404bf7d6c97c` | `3e3110d32f50f83067813071345535bed5bfbe8b7c2c96467d0c362b87d742b3` |
| `build/SmoothPieceLocalizationRaw-001.json` | `4af7e4c5d83ecd4d9d922e6fb735b11aaf6b67647f17d30029e2c60d07c89935` | `aaed6461f9fe528270af8aa72ce7d9665f4a2d0fe175074ebc10320617a1e026` |
| `build/SmoothPieceLocalization-001.json` | `d0fd946b25a8915166591d6deb0c10d19a51acfbe1a8c3e9d1c1eb60ebece5ce` | `d48839333c512a086070132ebe4f2cfaa8cb7b05f34d78868d24d6e2e2807d40` |
| `build/GateSmoothPieceLocalization-001.json` | `26d85a4b38106de9d3b9ecdba8ef67e8ce7167831d9bcb9f89411d38de68d12b` | `392716dab4cc0d245e8da55749fde4b5153af13b7a96c5491e7d124a9d8add5c` |

**Gate-001:** ALL7 (private 0, generated 2), closure 28,370, std3/safety/`@exactRaw`, 7 direct USES.

**Direct pin:** my `cf1c23d39` `AnnulusOneChartLocalization`. Its olean matches its receipt, and the receipt's source
matches both the commit blob and the live file. Canonical stable435 is used directly.

## Remaining (not claimed)

- target-core clearing and finite iteration (root);
- changed-`C_j` arcs;
- framing, 4.2/4.3, infinite Casson, DET.

The original theorem is OPEN.
