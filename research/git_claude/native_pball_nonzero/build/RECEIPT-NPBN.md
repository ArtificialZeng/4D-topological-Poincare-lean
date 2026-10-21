# RECEIPT — CL-NATIVE-PBALL-NONZERO (root dispatch `27acf6192655939a079b8d7f24de08bf0b8d48a5`; spec `3049fb2f6`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_pball_nonzero/`; ACK `de9141217`. Root's CP1 pointer `f560e2645` (`ROOT_CP1_GUIDANCE.md`)
was followed: CP1 is proved from `w_eq_sheet_ζ`, `sheet_zero` and `C.data.entry`, and is not a premise.

## Read-only sources

- **Reference, ported and NOT imported.** `stable435/.../Cancellation/Setup/CancelField.lean`:
  - `1603–1787` (`cancellationField_ne_zero_p`);
  - the helpers it consumes: `760–975` (`axis_of_ζ_eq_zero_p`, `axis_p_mem_orientedChartTube`), `1041`, `1136–1160`
    and `1525–1600`.
  - `MorseNormalChart.mfderiv_chart_symm_apply` (`Rearrangement/Transversality.lean:69`) is copied natively as
    `pb_chart_mfderiv_symm_apply`. The reference module is not imported.
- **Suppliers called, not reproved.** Each is pinned by source sha256.

| supplier | used for | source sha256 | commit |
|---|---|---|---|
| DS184 `NativeCancellationBuffers.lean` | whole regular band, avoidance, scale inequalities | `ef552247b7a550b1…` (olean `22f1add7a5785c29…`) | `6f8246f34` |
| my `NativeCancelHdB.lean` | `w_eq_sheet_ζ`, `pChartZ_orth`, `band_level_transport`, `flow_eq_chart_smul` | `d63cf78643a22f27…` (olean `16efa7bcf2a87a61…`) | `2c67983bd` |
| my `NativeLevelTransition.lean` | `sheet_zero`, `index_zero_level`, `transitionAxial_eq_sum` | `74fe94e186ffbfa8…` | `df7899d29` |
| my `NativeTransverseField.lean` | `Z_eq_zero_iff`, `tube_w_spec` | `60d7da42c4ef6856…` | `dabc46d6f` |
| Codex `NativeCancelOrientedAxisCone.lean` / `NativeCancelAxisTube.lean` | `orientedTube`, `qUq`, `axis_mem_orientedConeDomain` | `8b4a7de1…` / `85757092…` | — |
| Codex `NativeBridgeArmGeometry.lean` | `armPt`, `eq_armPt_of_mem_leftModelSphere` | `ad76990151e205fe…` | — |
| Codex `NativeModelFlowConfinement.lean` / `NativeGradientRegularTransport.lean` | backward confinement, level formula | `d58b053e…` / `d842c4fd…` | — |
| frozen `NativeCancelModel.lean` | model inequalities and support facts | `f1330b707b4e94e0…` | — |

  All 5 files listed in Codex's `native_pball_nonzero_spec/SOURCE_MANIFEST.json` re-hash OK, including my
  full-constants proof `d7710c64a` and root's canonical cone `af405cd9d`.
- **Exact target.** `source/NativePBallNonzeroTarget.lean`, sha256
  `afab650633bfbad80d7131805d221c3320fa179c0046e7201a84026f45985b51`. It is byte-identical (`cmp`) to the packet's
  `ExactTarget.lean.txt`. It binds `[_instT2 : T2Space P]` explicitly.

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `9bfc3755f5ec059bf8d4f76eddaefccca1a9970faada88db86a8f7e205f2fe26`), with 642
  `LEAN_PATH` entries.
- Self-watchdog: target 9 s, proof 36 s, gate 9 s, peak RSS < 4.2 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativePBallNonzeroTarget.lean` | `afab650633bfbad80d7131805d221c3320fa179c0046e7201a84026f45985b51` | `build/NativePBallNonzeroTarget-001`: exit 0 |
| `source/NativePBallNonzero.lean` | `a6f02967d22fba068a1846fafed44d2fff3437de4ea87295e6b3230b65ee70ae` | `build/NativePBallNonzero-002`: exit 0, empty log (no messages) |
| `source/GateNPBN.lean` | `e92273f115d6958668fe06086cbfc351ade45d6bf21d80b1b56865e573799efd` | `build/GateNPBN-001`: exit 0 (first run) |

The oleans are not committed:
- `NativePBallNonzero.olean`, sha256 `adc034bbe94f0d6f23df89c886a6dfef12f2c0f527f81b439d119924bb070fd4`;
- `NativePBallNonzeroTarget.olean`, sha256 `5033f23fa9d7e4a71e160f0cbf1177b1646693bea3952aaa64de1a3b37e48813`.

## Attempt history (all receipts kept)

- **`NativePBallNonzero-001`: exit 1, kept.** Source sha256 `9789603ece2f8947…`. There were two errors, both caused
  by the same instance mismatch: `rw [map_zero]` met `(0 : Fin 5 → ℝ)` where `(0 : TangentSpace …)` was expected.
  - In `pb_chartZ_ne_zero`, the rewrite pattern was not found.
  - In `hZv`, an unsolved goal `0 = 0` remained.

  The fix was `rw [h] at h1; rw [← h1]; exact map_zero _`, which unifies up to defeq. The same build also gave four
  `push_neg` deprecation warnings, fixed with `push Not`, and one unused-section-variable lint, fixed with `omit`.
- **`NativePBallNonzero-002`: exit 0, no messages.**

## Gate (`build/GateNPBN-001.log`)

- The gate is strict and ALL-owned, including private and generated declarations. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativePBallNonzero 19`, `MODULE NativePBallNonzeroTarget 8` (spec, safety only), `COUNT 27`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms nativePBallNonzeroTarget_holds` gives `[propext, Classical.choice, Quot.sound]`.
- An independent `example` re-proves `NativePBallNonzeroTargets.nativePBallNonzeroTarget` for arbitrary
  `P`/`U`/`g`/`a`/`b`, with the target's explicit `T2Space` binder.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

`PBallNonzero.nativePBallNonzeroTarget_holds [T2Space P] : nativePBallNonzeroTarget`. The literal
`pChartCancellationModel C k y ≠ 0` holds for EVERY actual `p`-coordinate with `morseNorm² < 3ε`.

- **Band.** The regular band comes from DS184's producer on the SAME `D`/`F`/`g`/`hε`/`hchart`/gap. It is tied to `C` by
  `C.gamma_eq`, `C.nu_eq`, `C.lo_eq`, `C.hi_eq`, `C.rhoA_eq` and `C.rhoB_eq`, and the `bufferEta` formula is `rfl`.
  `λ > 0` follows from `η < ν − r_q²/2`.
- **CP1, ζ = 0 in the oriented tube.**
  - `pb_pi_of_zeta_zero`: `π c₂ x = χ_q u₀`, via `w_eq_sheet_ζ` and `sheet_zero`.
  - `pb_axis_of_pi`: `y = ‖y‖ • axis`, from the SAME `entry` and the actual index-zero flow ray.
  - `pb_level_le_of_pi`: `g x ≤ g q − ε`. The two actual arms at level `g q − ε` flow back injectively onto the
    level-`c₂` sphere, then backward confinement and `D.disjoint` give the contradiction.
  - Then `ψp + ψm = 1`, `βp = βm = 1` and `Z = 0`, so the formula is a positive multiple of `e₁` (`axis_ineq_p`).
- **CP2, ζ ≠ 0 in the oriented tube.**
  - `pChartZ ≠ 0` (`pb_chartZ_ne_zero`). Orthogonality is `pChartZ_orth`.
  - `perpSq = 0`, axial part `> 0`: `pb_pi_of_axis_band` gives `ζ = 0`, a contradiction.
  - `perpSq = 0`, axial part `< 0`: the `Z` and `e₁` components contradict.
  - `perpSq > 0`: `k.hdB` (via `C.e₁_eq` and `‖ζ‖ < δ'` from `βm' ≠ 0`) and `axialDefectDeriv_e₁_neg` force
    `A = Bc = C = 0`. The support nesting `Bc = 0 → C = 0` is proved from the cut and plateau facts.
- **CP3, outside the oriented tube.**
  - `ψp = 1` and `ψp = 0` are the model cases.
  - Otherwise `y = ‖y‖ • e₁` with `‖y‖ ∈ (ρA, ρB)`, and `C.data.axis_mem_orientedConeDomain` puts `χ_p y` inside the
    tube, a contradiction.

## Boundaries

- The ambient total field `S` and its pullback identity are not claimed. Neither is the `q`-ball (DS187), compact
  support, the 0/1 cancellation, Whitney/DET, a product, or Poincaré.
- There is no new premise. In particular there is no axis-of-ζ-zero, level, positive-λ or nonzero certificate.
- The target and frozen suppliers are unchanged. There was no push, and no account, model or permission change.
