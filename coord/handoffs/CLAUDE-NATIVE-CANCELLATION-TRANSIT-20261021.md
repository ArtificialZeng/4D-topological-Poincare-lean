# CLAUDE handoff — CL-NATIVE-CANCELLATION-TRANSIT (root dispatch `03dd31f8e8c7cce035280cfb140c659b3bf1217d`)

**Proof commit `a421e5df46c22dc4fa7ffd733c0db8107154d05e`.** Scope `research/git_claude/native_cancellation_transit/`; ACK `ac889a496`.
- **Sources.** `source/NativeCancellationTransit.lean` and root's byte-identical
  `source/NativeCancellationTransitTarget.lean`.
- **Receipt.** `build/RECEIPT-NCT.md`, plus each build's `build/*.json` and `build/*.log`.
- **Gate.** `source/GateNCT.lean`, run in `build/GateNCT-001.log`: own 6 + spec 6, COUNT 12, std3 only, with an
  independent exact-target `example`.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_cancellation_transit/objects` on `LEAN_PATH`, then `import
  NativeCancellationTransit`, which imports `NativeCancellationTransitTarget` and `NativeIndexZeroBasinLevelEntry`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.CancellationTransit.native_cancellation_transit`.

**Inputs.** EXACTLY the target's inputs:
- `D : GradientLikeStrip fiveModel g a b {p,q}`, `F : RelativeGradientFlow D`, `hg`, `hp`, `hq`;
- `hε : 0 < ε` and `hgood : F.nativeGoodPairAt ε p q hp hq`;
- `hcst : r₀² < 2ε ∧ 8ε < rm²`;
- `hlt : g p + 2ε < g q`;
- `hmid`: middle small-ball avoidance on `[g p + ε, g q − ε]`.

**Output.** Literally the target's conclusion:
- `hk : (D.chart q hq).k = 1` and `i : Fin 2`;
- the arms `z₀ = χ_q (armPt i)` and `z₁ = χ_q (armPt (i+1))`;
- `T = g q − g p − 2ε > 0`;
- `z₀ ∈ basin p` and `z₁ ∉ basin p`, both at height `g q − ε`;
- `g (F.flow s z₀) = g q − ε − s` on `[0, T]`;
- `χ_p y₀ = F.flow T z₀`, with `‖y₀‖ < rm`, `‖y₀‖² = 2ε` and `y₀ ≠ 0`;
- the ray `F.flow s z₀ = χ_p (l • y₀)` with `0 < l ≤ 1`, for every `s ≥ T`;
- a first exit `T₁ > 0` with `g (F.flow T₁ z₁) = a` and `g > a` on `[0, T₁)`;
- `F.flow s z₀ ≠ F.flow t z₁` for all `s`, `t`.

**Exact target.** `nativeCancellationTransitTarget_holds` has LITERALLY the type
`NativeCancellationTransitTargets.nativeCancellationTransitTarget`.

**Helper.** `exists_first_time'`, a pure-topology port of the reference.

## Dependencies called, not reproved

- Codex `F.mem_modelBall_of_mem_indexZeroBasin` (`NativeIndexZeroBasinLevelEntry`, Codex `2b30ef5f8`).
- My `IndexZeroFlowRay.native_flow_ray_of_index_zero` (`c7fb177b8`).
- `F.leftSphere_terminal` and `F.nativeCaptured_index_zero_eq_basin` (`NativeBridgeClassBase`).
- `F.f_flow_eq_sub_of_levels`, and `F.nativeGoodPairAt` with `armPt`.

## Exact remaining inputs (not done here)

- **Native cancellation.** The crossing field and the cancel function (reference CancelField/CancelFlow), which
  consume this transit, then the actual 0/1 cancellation itself.
- **Codex.** The q/p moves.
- **DS183.** The final two-critical strip.
- Not claimed: Whitney/DET, a global proper product, Freedman/Poincaré. The original goal is NOT COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
