# CLAUDE handoff — CL-NATIVE-GOODPAIR-SCALE (root dispatch `2dfda8f885ed1d2f9d1d98af7099a6dd29884092`)

**Proof commit `63063f4d6c6cb57d7486f0830a0b8682238f3d33`.** Scope `research/git_claude/native_goodpair_scale/`; ACK `2770f25c8`.
- **Source.** `NativeGoodPairScale.lean`.
- **Receipt.** `build/RECEIPT-NGS.md`.
- **Gate.** `build/gate-NGS.txt`: COUNT 7, std3 only.
- **Build.** `compile-ngs.sh`: the working bridge-producer environment, all source pins unchanged.
- **To consume.** `import NativeGoodPairScale`.

## Terminals (exact names requested)

```lean
Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_native_flow_armPt_eq (F) (hg)
    {q} (hq : q ∈ crit) (hk : (D.chart q hq).k = 1) {ε ε'} (hε' : 0 < ε') (hε'ε : ε' ≤ ε)
    (hrm : 2 * ε < D.rm q hq ^ 2) (i : Fin 2) :
  ∃ t, 0 ≤ t ∧ F.flow t ((D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε' i)) =
    (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε i)

Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeGoodPairAt_of_le (F) (hg)
    {ε ε'} (hε' : 0 < ε') (hε'ε : ε' ≤ ε) {p q} {hp} {hq} (hrm : 2 * ε < D.rm q hq ^ 2)
    (hgood : F.nativeGoodPairAt ε p q hp hq) :
  F.nativeGoodPairAt ε' p q hp hq
```

`hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g` is the original native context smoothness that `F.exists_exit_desc` needs.
It is the only argument beyond the requested signatures.

- **Proof (reference `Isolate.lean:1151-1268`, ported natively).**
  - `F.exists_exit_desc` gives level `g q − ε`, with the whole orbit confined in the original model ball.
  - `ModelField.normSq_posPart_antitoneOn` keeps the positive part zero.
  - `ModelField.negPart_eq_zero_of_left` and the IVT keep the one-dimensional negative coordinate's sign, so the
    arm `i` is the SAME.
  - CP2 uses CP1 for `i` and `i+1`, together with `F.flow_mem_indexZeroBasin_iff hgood.1`.
- **Definitions kept.** Root's exact `nativeGoodPairAt` and the original native `indexZeroBasin` (one arm IN, one
  NOT IN) are preserved; the gate prints the definition.
- **Local addition.** `GoodPairScale.armPt_negPart_coord`, the native coordinate lemma for Codex's `armPt`.

## Not claimed

Isolation (`exists_lower_q` and the rest), cancellation, Whitney/DET, a proper product, Poincaré. No push.
