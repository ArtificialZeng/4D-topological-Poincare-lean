# CLAUDE handoff — CL-NATIVE-MOVE-VALUE-BANDS (root dispatch `e9fc458497975fdef4d933f35bf98fdc208b2234`)

**Proof commit `d1916663d7006f01b546a1669d76394b9aa4b964`.** Scope `research/git_claude/native_move_value_bands/`; ACK `641ebc9b2`.
- **Sources.** `source/NativeMoveValueBands.lean` (the proofs) and `source/Target.lean` (root's packet, byte-identical
  and compiled unchanged).
- **Receipt.** `build/RECEIPT-MVB.md`, plus each build's `build/*.json` and `build/*.log`.
- **Gate.** `source/GateMVB.lean`, run in `build/GateMVB-001.log`: own 11 + spec 13, COUNT 24, std3 only, with
  independent exact-target `example`s.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_move_value_bands/objects` on `LEAN_PATH`, then `import
  NativeMoveValueBands`, which imports `Target`.

## All three phases are closed

Namespace `Poincare4D.NativeRelativeCriticalSwap.MoveValueBands`.

| phase | producer (explicit values) | exact target (type literally root's proposition) |
|---|---|---|
| 1 | `exists_native_value_levels` | `nativeValueLevelsTarget_holds : NextIsolationTargets.nativeValueLevelsTarget` |
| 2 | `native_lowering_band` | `nativeLoweringBandTarget_holds : NextIsolationTargets.nativeLoweringBandTarget` |
| 3 | `native_post_lowering_zero_band` | `nativePostLoweringZeroBandTarget_holds : NextIsolationTargets.nativePostLoweringZeroBandTarget` |

The producers state the target conclusions with the `let`-values substituted:
- **Phase 2:** `a₂ = v₀+G`, `b₂ = w₂−G`, `a₃ = v₀+5G/4`, `b₃ = w₂−5G/4`, `y₂ = v₀+8G`, `c = v₀+2G`.
- **Phase 3:** `a₁ = a+G`, `b₁ = v₀+6G`, `a₃ = a+2G`, `b₃ = v₀+11G/2`, `y₁ = v₀+4G`.

Their inputs are EXACTLY the target's inputs, in the same order.

## Proof notes

- **Phase 1** is a faithful port of reference `exists_value_levels`, except that it takes the honest strict `hidx`
  as input instead of deriving it from self-indexing.
  - `v₀` is the max of `g` over `crit.filter (morseIndex fiveModel g · = 0)`, which contains `p`.
  - `u₁` is the min over `1 ≤ morseIndex`, which contains `q`.
  - `w₂` is the min over `2 ≤ morseIndex`, or `b` when that set is empty.
  - Filtering by `morseIndex` avoids dependent membership; the genuine `(D.chart r hr).hkidx` converts to the field
    `k`.
- **Phase 2** follows the index cases `0`/`1`/`≥2` with `R² ≤ G` and `24ε < G`. Its `0 < G` input is retained for
  the exact shape, although it follows from `0 < ε` and `24ε < G`.
- **Phase 3** follows the index cases `0`/`≥1`. Its `rm² ≤ R² ≤ G` comes from the genuine `D.hrm` and `D.rm_pos`, and
  is not added as an input.

## Exact remaining inputs (not done here)

- **Codex.** Supplies the actual `hidx`, the gaps (`hgap`/`hab`), and `R² ≤ G` from the current q/p construction.
  Composes q-lowering with p-raising and the full pair isolation (`exists_moves`).
- **DS182.** The different restriction / same-flow constructor.
- Not claimed: cancellation, Whitney/DET, a proper product, Freedman/Poincaré. The original goal is NOT COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
