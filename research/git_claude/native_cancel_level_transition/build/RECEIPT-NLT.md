# RECEIPT — CL-NATIVE-LEVEL-TRANSITION (root dispatch `9120636a5646dff871419a810bffa9776d2a9126`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_cancel_level_transition/`; ACK `7d0033581`.

## Read-only sources

- **Reference.**
  - `stable435/.../Cancellation/Setup/CancelField.lean:28–150` (`CancelModel.exists_pos_norm_le_of_injective`,
    `exists_pos_inner_of_injective`);
  - `CancelField.lean:2016–2501` (Holonomy: `sheet`, `flowedSheet`, `pSheetCoordinates`,
    `pTransverseField_pSheetCoordinates`, `sheetProjection`, `axial_fderiv_pSheetCoordinates_zero`,
    `fderiv_pSheetCoordinates_zero_injective`, `perpL`, `transverseSheetMap`, `exists_dB_neg_level` up to the
    positive inner product);
  - `CancelTransverse.lean:204–224` (`morseNorm_sq_eq_sum`, `hasDerivAt_morseNorm_sq_half`).

  These are ported, NOT imported; the reference CancelField/CancelModel bank is not rebuilt.
- **My actual dependencies**, called and not redone:
  - `TransverseField.hasDerivAt_G`, `band_not_mem_closedSmallBall`, `negPart_lev`, `posPart_lev`
    (`dabc46d6`);
  - `IndexZeroFlowRay.morseNorm_smul'` (`c7fb177b`).
- **Native APIs:** `F.f_flow_eq_sub_of_levels`, `F.contMDiff_flow`, `F.add`, `F.flow_zero`, and the generic
  `MorseNormalChart` lemmas `contMDiffAt_chart`, `contMDiffAt_symm`, `symm_image_eq`, `hnorm`, `hsrc`.
- **Exact target.** `source/NativeLevelTransitionTarget.lean`, sha256
  `218d8a4934b0fee528baa3ead36f98075e1e1a2dd74589d15bb45f7da17ae8d8`. It is byte-identical (`cmp`) to the packet's
  `ExactTarget.lean.txt` at integration `9120636a5`. Root's build `build/NativeLevelTransitionTarget-001` is exit 0.

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `900ab8fe3d061ea0af22789b355e8652f2dc4912c28d64c142942b4723f673bf`), with 627
  `LEAN_PATH` entries.
- Self-watchdog: every build 9–11 s, peak RSS < 4.1 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeLevelTransitionCone.lean` | `2f99f406ff06904dbefc7889137af1bfd4f59f820edde2215f63dc1ba1c723e5` | `build/NativeLevelTransitionCone-001`: exit 0, no messages (first build) |
| `source/NativeLevelTransition.lean` | `74fe94e186ffbfa83e47596d62fc8f14020c03eab64099aebaecb04a380d5f5b` | `build/NativeLevelTransition-003`: exit 0, no messages |
| `source/GateNLT.lean` | `58767bd0b3f5e5744c85730e494e4e25ea1aee742d4d15a532da0991cb7a4516` | `build/GateNLT-001`: exit 0 (first run) |

Objects (not committed):
- `NativeLevelTransitionCone.olean`: `b6fded951f77e520897bfc522be74964efe07f163a004f7b49c763c830960595`;
- `NativeLevelTransition.olean`: `2fe7864aa9600a70e4beb6a4cfe1c5120206384ae670a5aef8c0d5e2d796b5f0`.

## Honest attempt history (all receipts kept)

- `NativeLevelTransition-001`: exit 1. The single error was "linarith failed" in `hlev`: `rw [hc₁] at h1` also
  rewrote the `c₁` inside `pChartTransition`, so the atoms differed. The fix passes `hc₁` to `linarith`. The build
  also flagged a "Try this: intro …" lint.
- `NativeLevelTransition-002`: exit 0, with one deprecation warning (`ContinuousLinearMap.sub_apply`, use
  `sub_apply`).
- `NativeLevelTransition-003`: exit 0, clean. This is the final source.
- `GateNLT-001`: exit 0.

## Gate (`build/GateNLT-001.log`)

- The gate is strict and ALL-owned, including private and generated declarations. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeLevelTransition 46`, `MODULE NativeLevelTransitionCone 11`, `MODULE
  NativeLevelTransitionTarget 16` (spec, safety only), `COUNT 73`, `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `nativeLevelTransitionTarget_holds`,
  `native_level_transition` and `exists_pos_inner_of_injective`.
- `nativeLevelTransitionTarget_holds` has LITERALLY the type `NativeLevelTransitionTargets.nativeLevelTransitionTarget`.
- An independent `example` re-proves the target for arbitrary `P`/`U`/`g`/`a`/`b`, with the target's own instance
  arguments.
- Neither own source contains `sorry`, `admit` or `axiom`.
