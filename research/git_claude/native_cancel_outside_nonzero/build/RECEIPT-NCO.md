# RECEIPT — CL-NATIVE-CANCEL-OUTSIDE-NONZERO (packet `554bb359f2bff2422dafe1e5ee8f68f926762aa0`; spec `1aaf42f24`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_cancel_outside_nonzero/`, prepared by root in `f43f6c096`; ACK `c96cba92e`. The task was
started only after the p-ball handoff `75838859f`, from the exact READY row in shared state (see `ACK.md`).

## Read-only sources

- **Reference, ported and NOT imported.** `stable435/.../Cancellation/Setup/CancelField.lean:1961–2003`
  (`cancellationField_ne_zero_outside`). No Boundaryless argument and no reference `D.flow` is used; the actual `F` is
  used throughout.
- **Suppliers called, not reproved.** All 11 files in Codex's `native_cancel_outside_spec/DEPENDENCY_SOURCES.json`
  re-hash OK. In particular:

| supplier | sha256 |
|---|---|
| `NativeCancelFieldAssembly` (the SAME `S`) | `1aa6c5c3…` |
| `NativeCanonicalMiddleParameters` (`lam_pos`) | `0927e8a2…` |
| `NativeMiddleField` (coefficients) | `b03cde30…` |
| `NativeCancelPush` (push support) | `f1dec7a4…` |
| DS185 `NativeCancelSupport` (`Kp`/`Kq` inside `‖y‖² < 3ε`) | `321c1958…` |
| DS184 `NativeCancellationBuffers` | `ef552247…` |

  My suppliers are used too:
  - `TransverseField.df_Z` and `Z_eq_zero_iff`, commit `dabc46d6f`;
  - `CancelHdB.chart_p_injective`, commit `2c67983bd`;
  - `LevelTransition.normSq_negPart_u₀`, commit `df7899d29`;
  - the frozen p-ball helper `PBallNonzero.pb_pi_of_zeta_zero`, commit `3d06fd3f0`. It is IMPORTED, not copied
    (olean `adc034bb…`).
- **Exact target.** `source/NativeCancelOutsideTarget.lean`, sha256
  `cb766fbc35b926280dec8204b4d5b94d49e93fa9eb614f88f2fa88073ca2b830`. It is byte-identical (`cmp`) to the packet's
  `ExactTarget.lean.txt`. My rebuild `NativeCancelOutsideTarget-001` reproduces root's object
  `a030944877042d1729a122e8291b6d0e36c9a97deeef297860f931da1ae47895`.

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `7fbf186fd1e5dd612a0006acd09b272243afe97580c740baf72d290a90b8ae74`,
  with a 240 s cap and source copies).
- `environment/environment.json` (sha256 `7c0078d918ee4f323561e70e74c19af3386a54ae681a69c0fba5304e6a2b76cd`). Root's
  649-entry `LEAN_PATH` has ONE added entry, `research/git_claude/native_pball_nonzero/objects`, placed second (ACK
  `c96cba92e`). All 13,222 other modules resolve to byte-identical oleans.
- Self-watchdog: target 9 s, proof 28 s, gate 9 s, peak RSS < 4.3 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeCancelOutside.lean` | `a83be4b7c2c69afefd98a627d526a7e9d18b32ddca8a97fa1876ab5dd7ce20d1` | `build/NativeCancelOutside-004`: exit 0, empty log |
| `source/GateNCO.lean` | `2e364ac3fe7a7f454050807fca09d3a29d7a07e95fd7d70601cd04647b6f157c` | `build/GateNCO-001`: exit 0 (first run) |

The olean is not committed: `NativeCancelOutside.olean`, sha256
`60e9961d98d9b90a7129ea1ff9fa059d98b45c566975fd4ee2689d07316ab74d`.

## Attempt history (all receipts kept, with source copies)

| build | result | cause and fix |
|---|---|---|
| `NativeCancelOutside-001` | exit 1 | A second `dsimp only` had nothing left to zeta-reduce: the first had already done it under the binder. The line was removed. |
| `NativeCancelOutside-002` | exit 1 | `by linarith` faced a set-membership goal. Fixed with `show`. There was also one unused simp-argument warning. |
| `NativeCancelOutside-003` | exit 0 | One unused-tactic lint, for a no-op `unfold`. |
| `NativeCancelOutside-004` | exit 0, no messages | — |

## Gate (`build/GateNCO-001.log`)

- The gate is strict and ALL-owned, including private and generated declarations. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeCancelOutside 11`, `MODULE NativeCancelOutsideTarget 13` (spec, safety only), `COUNT 24`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms nativeCancelOutsideTarget_holds` gives `[propext, Classical.choice, Quot.sound]`.
- An independent `example` re-proves `NativeCancelOutsideTargets.nativeCancelOutsideTarget` for arbitrary
  `P`/`U`/`g`/`a`/`b`, with the explicit `T2Space` binder.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

`CancelOutside.nativeCancelOutsideTarget_holds [T2Space P] : nativeCancelOutsideTarget`. Write `k` for
`canonicalFieldParameters D F hp hq hg hε hchart hlt C`, the SAME actual `S`. Then `k.field x ≠ 0` for every `x` with
`g x ∈ Icc a b` that lies outside both actual chart images of `{‖y‖² < 3ε}`.

- **Pushes.** Both vanish. The push target gives `x ∉ χ_p''Kp ∪ χ_q''Kq ⇒ baseField = V`, and DS185 puts `Kp` and `Kq`
  inside `‖y‖² < 3ε`.
- **CP1, in the oriented tube.**
  - Apply `dfL` to `S = 0`. With `df V = −1` (`D.unit`, the band avoiding the small balls) and `df Z = 0` (`df_Z`),
    this gives `βψ = ½`.
  - So `β′ψ′ = 1`, and `λ > 0` gives `Z = 0`.
  - Hence `ζ = 0` and `β = 1`, so `ψ = ½`, a fade level.
  - The middle oriented tube equals `C.cone.data.orientedTube C.cone.σ` (`lo`/`hi` equations, and `uq ≡ qUq`). Then
    `pb_pi_of_zeta_zero` gives `π c₂ x = χ_q u₀`.
- **CP2, capture.**
  - **p side** (`outside_p_capture`). `g x < lo₂ = g p + ρB²/2` gives `x = χ_p(l • ρB • axis)`, by
    `axis_eq_flow_entry` and the actual index-zero ray. Here `‖·‖² ≤ ρB² < 3ε`.
  - **q side** (`outside_arm_to_u₀` and `outside_q_capture`). `hi₁ < g x` gives `g q − ε < g x`. One of the two actual
    arms at level `g q − ε` flows back onto `χ_q u₀`. Backward confinement, nonpositive time only, gives `x = χ_q z`
    with `‖z‖² ≤ 2ε`.
  - Either capture contradicts the exclusion hypotheses.
- **CP3, off the tube.** `S = V`, and `D.neg` excludes zeros, because `x` is not `p` or `q`: both are the chart images
  of `0`.

## Boundaries

- No new premise: no orbit, capture, coefficient or nonzero certificate.
- Not claimed: the combination with the p-ball and q-ball, compact support, the 0/1 cancellation, Whitney/DET, a
  product, or Poincaré.
- The target and frozen suppliers are unchanged. There was no push, and no account, model or permission change.
