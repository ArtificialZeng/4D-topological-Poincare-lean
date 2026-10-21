# RECEIPT — CL-NATIVE-BRIDGE-PRODUCER (root dispatch `91b36d4f6ddacdaa87d317168f5d847fa8a73c8e`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_bridge_producer/`; ACK `9d68d3547`.

## Frozen suppliers (blobs equal their committed blobs)

| file | commit | blob |
|---|---|---|
| my `NativeAllPairOriginal.lean` | `ed3667129` | `88fa8ff1313a78642d8024e211c46e92e3d5168e` (= `88fa8ff1313a78642d8024e211c46e92e3d5168e`) |
| root `NativeCommonEpsilonBridge.lean` | `4004130767` | `b2141f696422fd4589dbf5f0c85b66518e801008` |
| root `NativeCommonEpsilonClassification.lean` | `4004130767` | `6b3fa2ef431f1866dce1d66d398945d6ed38441d` |

Transitively: re-shrink `5b1c41b72`, no_ball `81b5b9172`, my stage `eba288b48`, DS174 `f53094fe6`.

## Runtime

- Official Lean 4.35.0.
- `compile-nbp.sh` (sha256 `fb41281d5e4f8d9a64f79305af7aa19af0edb6146989d0c25f43be2d66c75095`) builds `LEAN_PATH` in this
  order:
  1. this scope's objects;
  2. my all-pair objects;
  3. Codex no_ball objects;
  4. the EXACT re-shrink `LEAN_PATH`;
  5. APPENDED: the 223 bridge-environment prefixes not already present.
- A bounded check found 0 modules resolving differently, and the `Mathlib` and `DifferentialGeometry` roots are
  identical.
- Self-watchdog: build 10 s and gate 9 s, peak RSS < 4.3 GB.

## Source

| file | sha256 | compile |
|---|---|---|
| `NativeBridgeProducer.lean` | `08ca0c6cc5dc03fcb39270b3c9096c1bddf5df2eb7d450de074bda964f221562` | exit 0, no messages (`build/compile-NativeBridgeProducer.txt`) |

## Strict ALL-owned gate (`build/GateNBP.lean.txt` → `build/gate-NBP.txt`, exit 0)

```
MODULE	NativeBridgeProducer	3
COUNT	3
STD3	#[propext, Classical.choice, Quot.sound]
```

- `exists_nativeGoodPair_of_original` and `exists_nativeGoodPair_of_original_connected` both depend on
  `[propext, Classical.choice, Quot.sound]`.
- The gate prints root's EXACT unchanged `RelativeGradientFlow.nativeGoodPairAt`: `(D.chart p hp).k = 0 ∧
  ∃ hk : (D.chart q hq).k = 1, ∃ i, χ_q (armPt … ε i) ∈ F.indexZeroBasin p hp ∧ χ_q (armPt … ε (i+1)) ∉
  F.indexZeroBasin p hp`.

## Not claimed

`OriginalMorseData`, admissible triads, whole-window boundary regularity, cancellation, Whitney/DET, a proper
product, Poincaré. The second terminal's `ConnectedSpace` and nonempty-level inputs are labelled EXTRA and not
derived.
