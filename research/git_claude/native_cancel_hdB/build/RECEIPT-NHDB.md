# RECEIPT — CL-NATIVE-CANCEL-HDB (root dispatch `8981d63d5fa321346058ee8eb018c2b4de151c26`; spec at Codex `c82d1c966`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_cancel_hdB/`; ACK `6ad44c094`.

## Read-only sources

- **Reference.** `stable435/.../Cancellation/Setup/CancelTransverse.lean:1136–1276` (`pBall`,
  `transverseField_chart_p_orth`, `transverseField_chart_p_smul`) and `CancelField.lean:2103–2133` (`w_eq_sheet_ζ`)
  plus `2470–2592` (`exists_dB_neg_level`, `flowedSheet_ζ`, `ne_zero_of_mem_openChartTube`, `exists_dB_neg`). These
  are ported, NOT imported; the reference bank is not rebuilt.
- **My actual dependencies**, called and not redone:
  - `LevelTransition.native_level_transition`, `H_mem_tube`, `index_zero_level`, `normSq_negPart_sheet`,
    `negPart_sheet`, `posPart_sheet`, `eq_of_parts`, `axialL`, `perpL`, `transitionAxial_eq_sum`
    (`df7899d2`);
  - `TransverseField.hasDerivAt_G`, `eventually_G`, `G_zero`, `mdifferentiableAt_G_curve`, `tube_w_spec`,
    `normSq_negPart_w`, `band_not_mem_closedSmallBall`, `smallBall_level_ne` (`dabc46d6`);
  - `IndexZeroFlowRay.native_flow_ray_of_index_zero`, `morseNorm_smul'` (`c7fb177b`);
  - `LevelTransitionCone.hasDerivAt_morseNorm_sq_half`, `morseNorm_sq_eq_sum`.
- **Native APIs:** `F.f_flow_eq_sub_of_levels`, `F.π_flow`, `F.add`, `F.flow_zero`, and the generic `MorseNormalChart`
  lemmas.
- **Exact targets.** `source/NativeCancelHdBTarget.lean`, sha256
  `331495bacbd047a6e3f32176191870a175245b8a2eea3644f68a9234ed3d303c`. It is byte-identical (`cmp`) to the packet's
  `ExactTarget.lean.txt` at integration `8981d63d5`. Root's builds `-001` and `-002` are both exit 0.

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `a1f7c0010ad7cf1af836661f6aa10878c91c8a99d4a91810304e4b3f6c6fd45f`), with 629
  `LEAN_PATH` entries.
- Self-watchdog: builds 16–36 s, gate 12 s, peak RSS < 4.3 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeCancelHdB.lean` | `d63cf78643a22f27208118f22eb15ac1239287faef82e79854a79e2921dddba2` | `build/NativeCancelHdB-005`: exit 0, no messages |
| `source/GateNHDB.lean` | `f19a278e94929066e81fac1c07eea882748d8197b53c8134013b1907045dfb5b` | `build/GateNHDB-001`: exit 0 (first run) |

The olean, not committed, is `NativeCancelHdB.olean`, sha256
`16efa7bcf2a87a61c2a75b9b4362fbce105ccdff48e431cc29a4b69fddd70f01`.

## Honest attempt history (all receipts kept)

- `NativeCancelHdB-001`: exit 1, with two error kinds.
  - `failed to synthesize T2Space P` at every use of the actual flow ray `IndexZeroFlowRay.native_flow_ray_of_index_zero`.
    It is a genuine premise gap: see "Challenge" below.
  - One `rw` failure, from mixing `set` abbreviations in the stage-2 decomposition.
- `NativeCancelHdB-002`: exit 0, after adding the ambient `[T2Space P]` and factoring the stage-2 vector algebra into
  `level_dB_neg_of`. There were lint warnings: two deprecations, unused `T2Space` on helpers, and an unused `hε`.
- `NativeCancelHdB-003` and `-004`: exit 0. The `omit [T2Space P]` lints were applied in batches.
- `NativeCancelHdB-005`: exit 0, clean. This is the final source.
- `GateNHDB-001`: exit 0.

## Challenge: the target Props omit `T2Space P`

- **Where it comes from.** The target file declares `[T2Space P]` in its `variable` list, but the bodies of
  `nativePChartZRadialTarget` and `nativeCancelHdBTarget` do not mention it, so Lean omits it from the Props. Root's
  `#check` prints them without `T2Space`.
- **Where the proof needs it.** My proof uses the actual native flow ray (`native_flow_ray_of_index_zero`), whose
  supporting Codex lemmas need `T2Space`: critical-point stationarity `F.flow_crit` and model confinement
  `F.flow_mem_of_negPart_eq_zero`, via uniqueness of integral curves.
- **What exactly needs it.** The compiler's `omit` lints pin it down. `pChartZ_smul`, `flow_eq_chart_smul`,
  `native_cancel_hdB` and the two `_holds` theorems need it. Orthogonality, the sheet identification and all the
  scalar or vector algebra do not.
- **What is proved.**
  - `nativePChartZRadialTarget_holds : ∀ … [T2Space P] …, nativePChartZRadialTarget`
  - `nativeCancelHdBTarget_holds : ∀ … [T2Space P] …, nativeCancelHdBTarget`

  Both are under the ambient Hausdorff hypothesis, which holds for every actual consumer (`P` is the Hausdorff
  4-manifold).
- **Not proved.** The literal Props for non-Hausdorff `P` are not proved; there they are plausibly false, since
  integral curves can branch. Suggested target amendment: add an explicit `[T2Space P]` binder inside both Props.

## Gate (`build/GateNHDB-001.log`)

- The gate is strict and ALL-owned, including private and generated declarations. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeCancelHdB 31`, `MODULE NativeCancelHdBTarget 13` (spec, safety only), `COUNT 44`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both `_holds` theorems, `native_cancel_hdB`,
  `pChartZ_smul` and `pChartZ_orth`.
- `#check` shows the `[T2Space P]` binder explicitly.
- Independent `example`s re-prove both targets for arbitrary `P`/`U`/`g`/`a`/`b` under `[T2Space P]`.
- The source contains no `sorry`, `admit` or `axiom`.
