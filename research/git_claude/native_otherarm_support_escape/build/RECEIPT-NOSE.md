# RECEIPT — CL-NATIVE-OTHERARM-FULL-SUPPORT-ESCAPE (packet `98df8e78b9d0cb1c47ed5b28c3498747dc06e2a6`; setup `34e4143b9`)

- **Mathematical author.** Claude, the same single desktop writer. ACK `3aa091b90`.
- **Status.** Human expert NOT_REVIEWED. Independent semantic review PENDING. Original theorem NOT_COMPLETE.

## Suppliers called (not reproved)

| supplier | identity | used for |
|---|---|---|
| DS193 recovery `NativeMiddleTubeBasinTargets.nativeMiddleTubeBasinTarget_proof` | `ac28bedf9` (Codex/DeepSeek mixed authorship preserved) | the honest `δ₀` and the closed-tube basin family |
| my `OtherArmEscape.nativeOtherArmFiniteEscapeTarget_holds` | `555d90d8a` | nonbasin, antitone level, closed-p-ball avoidance, finite exit |
| my `OtherArmEscape.fin2_zero_or_one` | `555d90d8a` | the Fin 2 case split |
| DS185 `nativeCancelSupportTarget_proof` | — | `ρB < rm`, `uB² < 2ε`, the `qK` radius ≤ R |
| `NativeCancelFieldAssembly.Parameters.isClosed_carrier` | — | closedness of the carrier |
| my `LevelTransition` sheet lemmas | `df7899d29` | the opposite sheet |
| `GoodPairScale.armPt_negPart_coord` | `63063f4d6` | the sign of the opposite arm |
| Codex native flow laws | — | flow invariance, joint continuity |

- **Not redone and not used.** The selected-sheet inverse, DS192's continuity and DS194.
- **Exact target.** `source/NativeOtherArmSupportEscapeTarget.lean`, sha256 `717e79690462338c791b80b318da9282e915c3359c67685de742f7cfd7a29cd4`. It is unchanged since setup
  `34e4143b9`.

## Runtime

- Official Lean 4.35.0.
- Inherited `environment/build.py` (`7fbf186fd1e5dd61…`) and `environment/environment.json` (`55aab9826bbe0a12…`), unchanged.
- No dependency rebuild.
- Self-watchdog: main 25 s, gate 11 s, peak RSS < 4.1 GB.

## Source

| file | sha256 | build |
|---|---|---|
| `source/NativeOtherArmSupportEscape.lean` | `f64227073947e9e25eef73deb4bb13beae408d29bcdd153a60d38fbae6b95f45` | `build/NativeOtherArmSupportEscape-001`: exit 0, empty log, FIRST build |
| `source/GateNOSE.lean` | `14b188d10f77790eaf1b66cab165a86cae3b6e67843da70112fe0bb02f651131` | `build/GateNOSE-001`: exit 0 (first run) |

The olean is not committed: `NativeOtherArmSupportEscape.olean`, sha256 `c6b550b7d7e8e245d83c91aa82df9306f8c89563c226695870551c81f2b00b53`. There are no failed attempts.

## Gate (`build/GateNOSE-001.log`)

- The gate is all-owned and module-indexed, including private and generated declarations. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeOtherArmSupportEscape 7`, `MODULE NativeOtherArmSupportEscapeTarget 8`, `COUNT 15`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives std3 only.
- An independent exact `example` re-proves the target, with the explicit `T2Space` binder. The full type is printed.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

`OtherArmSupportEscape.nativeOtherArmSupportEscapeTarget_holds [T2Space P]` proves EXACTLY
`NativeOtherArmSupportEscapeTargets.nativeOtherArmSupportEscapeTarget`. It outputs `r = δ₀ > 0`. For EVERY
`K : NativeFullCancelConsts C.data C.σ ε` with `K.δ' ≤ r`, it gives `ρ₁` and `T₂` such that every opposite
ε-sheet point (`nf = g q − ε`, `C.σ·uq < 0`, `4 neg² pos² ≤ ρ₁⁴`) avoids the ENTIRE literal `k.carrier` on
`Icc 0 T₂`, and `g < a` at `T₂`.

- **CP1.** `k.middle.carrier` is `canonicalClosedMiddleTube C K.δ'`, which lies in the basin. The opposite arm is not
  in the basin, and flow invariance completes the step.
- **CP2.**
  - `pK ⊆ {‖·‖ ≤ ρB}` with `ρB < rm`, which lies in the closed p ball, so my CP1 avoidance applies.
  - `qK` has height `> g q − ε` (normal form, `uq² ≤ uB² < 2ε`). The antitone orbit stays at or below `g q − ε`.
- **CP3.** The carrier is closed, so `robust_sheet_of_avoid` applies: compact-time joint continuity, the opposite
  sheet's continuity and 1-D unique reconstruction, and the product bound.

## Boundaries

- This is the original-flow Good.harm producer for sufficiently narrow constants.
- Not claimed: full Good, escape of the new field, cancellation, Whitney/DET, a product or Freedman.
- No push, and no account, model or permission change.
