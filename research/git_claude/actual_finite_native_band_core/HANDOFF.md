# HANDOFF — CL-ACTUAL-FINITE-NATIVE-BAND-CORE

- Proof: `06f540abb8461e36b95252bf4830e44c5c7d83e2`. Frozen Target/Raw (committed before the proof):
  `a7752ceb12b6b756817d42328fc4f11cbe436cce`.
- Commits: ACK `75e85f9c9`, report `d4bc53c93`.
- Author: Claude-Q. Status AUTHOR_VERIFIED; independent semantic acceptance is separate. No push.

## Consume

- Modules: `FiniteNativeBandCore` (proof, with `merged_bands`, `specializes_single_band` and `exact_consumer`) and
  `FiniteNativeBandCoreRaw`; the gate is `GateFiniteNativeBandCore`.
- Objects: `research/git_claude/actual_finite_native_band_core/objects/`.
- LEAN_PATH: prepend this objects directory and `research/git_claude/actual_annulus_intersection_support_cover/objects`
  to root's `actual_chart_target_core_clearing` LEAN_PATH. The verbatim copy is `environment/environment.json`.
- Namespace: `Poincare4D.ActualFiniteNativeBandCoreProof`.

| theorem | statement |
|---|---|
| `finiteNativeBandCoreTarget_holds.1 n sign κ k r s hrs ι c D f i z a b R ε P …` | root `d08bf1215`'s full core clearing for `B = ⋃ l, range (nativeBand sign (k l) (r l) (s l))`, with ONE common `ρ`, `v`, `h`, `H`; final `Disjoint (H 1 '' arcs) (B ∩ chartMap i '' val⁻¹' closedBall z a)` |
| `finiteNativeBandCoreTarget_holds.2 n sign κ k r s hrs A U hA hU hAU` | finite nested support cover of `A ∩ B` (outer images compact, in `U`, boundary-disjoint; inner images cover `A ∩ B`), with per-band `block_local` at every outer ball |
| `merged_bands` | Σ-merged per-band `block_local` at a compact `K`, with the EXACT image `B ∩ chartMap i '' val⁻¹' K` |
| `specializes_single_band` | root's UNCHANGED single-band `targetCoreClearingTarget`, from (1) at `κ = Unit` |

**For root's finite iteration.** Use (1) in place of the single-band producer: it clears ALL bands' target core in the
chart at once, so no per-band sequencing is needed. Use (2) to choose the finite chart supports for `A ∩ B`.

As before, the union cover gives coverage only, not per-ball containment. Per-ball localization and the induction are
root's.

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/FiniteNativeBandCoreTarget-001.json` | `850a74dce16533c0967351e6bd7e377e9047def7a7671def58c66da34543a86d` | `2ed7c4762de8dbf28d5b5482b7e1b39f326b698c2490ec10046a4a6eaf58e3d1` |
| `build/FiniteNativeBandCoreRaw-001.json` | `340625363071d3191c9f715520fb2873181f443cfe03ae27327e67c8bd3f9887` | `335804d8a5befdc8a8a3512726c439db06492927ff16a7be11e2c63c1462fb2b` |
| `build/FiniteNativeBandCore-001.json` | `cadade963a320032ef0d4f73fb8cdc92b1f87df5c3b5f601f05a8c76e1e170b0` | `877ee19d3ab633a76543547275bcae4abb127d79515a7961e6df644108e43f23` |
| `build/GateFiniteNativeBandCore-001.json` | `2934e1679f1a5ab8aca1a31cd96d5dfe0ad4fb5dea9be262625c280f3747859a` | `812f269a4005ff1284da8271f68f7db06bb1093cf127a92f9f38b41ec93807c7` |

**Gate-001:** ALL9 (private 0, generated 2), closure 86,290, std3/safety/`@exactRaw`, 11 direct USES.

**Direct pins** (`SUPPLIER_PINS.json`; efficiency clause, no census). Each olean matches its receipt, and each
receipt's source matches both the commit blob and the live file:
- root `d08bf1215` (`TargetCoreTarget`);
- root `06e3707c9` (`FiniteChartRegularMain`);
- root `b8153fb6f` (`TerminalCompactChartCore`);
- my `cf1c23d39`, `e95956e5f` and `06f377a51`.

## Remaining (not claimed)

- the full finite multi-chart iteration (root);
- 4.2/4.3 changed-`C_j` arcs;
- infinite Casson, Whitney/DET.

The original theorem is OPEN.
