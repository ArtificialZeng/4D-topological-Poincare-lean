# CLAUDE handoff — CL-NATIVE-BRIDGE-PRODUCER (root dispatch `91b36d4f6ddacdaa87d317168f5d847fa8a73c8e`)

**Proof commit `9ff28780b1a2b5f5e5404d172b5fb879461bed79`.** Scope `research/git_claude/native_bridge_producer/`; ACK `9d68d3547`.
- **Source.** `NativeBridgeProducer.lean`.
- **Receipt.** `build/RECEIPT-NBP.md`.
- **Gate.** `build/gate-NBP.txt`: COUNT 3, std3 only.
- **Build.** `compile-nbp.sh`: the re-shrink environment plus the appended bridge-only prefixes, verified
  conflict-free.
- **To consume.** `import NativeBridgeProducer`, namespace `Poincare4D.NativeRelativeCriticalSwap.BridgeProducer`.

## Primary terminal: `exists_nativeGoodPair_of_original`

```lean
exists_nativeGoodPair_of_original (D) (hg) (htan) (hint) (hinj) (hidx)
    {p₀ q} (hp₀ : p₀ ∈ crit) (hk₀ : (D.chart p₀ hp₀).k = 0) (hq : g q ≤ a) (γ : Path p₀ q) (hγ : ∀ t, g (γ t) ≤ b) :
  ∃ ε E FE, 0 < ε ∧ (∃ p q hp hq, FE.nativeGoodPairAt ε p q hp hq) ∧
    (∀ r hr, E χ/k/R/R' = D χ/k/R/R') ∧ TangentToEnds (toNativeField E.V) ∧ (E chart-ball interiority) ∧
    (∀ x ∈ ends, E.V x = D.V x) ∧ (∀ FD : RelativeGradientFlow D, ∀ x ∈ ends, ∀ t, FE.flow t x = FD.flow t x)
```

- **How `harm` is discharged.** Root's `exists_bridge_at_of_bounded_path` input `harm` is supplied by family 2 of
  my from-original all-pairs producer (`ed3667129`), with `ρ = r'`. It is not assumed.
- **What is unchanged.** The same `g`, cut and path.
- **Transfers.** `hidx` and `hk₀` transfer through the exact chart identity, and `24ε < rm²` gives `8ε < rm²`.
- **Definition used.** `nativeGoodPairAt` is root's EXACT definition; the gate prints it.

## Optional second terminal: `exists_nativeGoodPair_of_original_connected`

It goes through root's `exists_bridge_at`, with LABELLED extra inputs `hconn_EXTRA : ConnectedSpace (g ⁻¹' Icc a b)`
and `ha_EXTRA : (g ⁻¹' {a}).Nonempty`. Neither is derived here.

## Explicit open gaps (not hidden)

- `D` is given, not constructed. There is no `OriginalMorseData` or admissible triad function.
- The current whole-window boundary noncritical hypotheses of the original strip constructor remain.
- `hinj` and `hidx` remain honest outstanding original Morse inputs.
- This is the next real input to the isolated-pair / 0–1 cancellation. It is not cancellation, Whitney/DET, a
  proper product or Poincaré. No push.
