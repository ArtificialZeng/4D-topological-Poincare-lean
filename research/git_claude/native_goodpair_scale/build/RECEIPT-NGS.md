# RECEIPT — CL-NATIVE-GOODPAIR-SCALE CP1–CP2 (root dispatch `2dfda8f885ed1d2f9d1d98af7099a6dd29884092`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_goodpair_scale/`; ACK `2770f25c8`.

## Read-only native suppliers (working-tree blob vs Codex HEAD blob)

| file | last commit | blob | status |
|---|---|---|---|
| `NativeBridgeArmGeometry.lean` | `3c48b9bc1` | `000256a66dcdf1c6b1cd3b5cb8ac5a60d95844e7` | MATCH |
| `NativeIndexZeroBasinTube.lean` | `48c3b9646` | `8733ab1917f4ac46526d7f387c87e588a03db93a` | MATCH |
| `NativeModelFlowExits.lean` | `ff37ddebe` | `225462ba5a44b97061b6e0a6893f4e8da5aa66c9` | MATCH |
| `NativeModelFlowConfinement.lean` | `ff37ddebe` | `3a2c1987a7c56a30ab0283c4730c8028401a576d` | MATCH |

The reference guide `Cancellation/Setup/Isolate.lean` is ported, not imported: lines 988 (arm coordinate),
1151–1266 (`exists_flow_armPt_eq`) and 1268 (`goodPair_of_le`).

## Runtime

- Official Lean 4.35.0.
- `compile-ngs.sh` (sha256 `a057f0b25867477a8f07b1b507c22ed478124e106642c04afb975d6ea6162f81`) is the bridge-producer
  environment with this scope's and my bridge-producer objects prepended. The suppliers are unchanged.
- Self-watchdog: build 10 s and gate 8 s, peak RSS < 4.3 GB.

## Source

| file | sha256 | compile |
|---|---|---|
| `NativeGoodPairScale.lean` | `5d3799c7aabb11b912e8e872eeae5b06c6846919a2a7654e0b15bf1a4ee2081c` | exit 0, no messages (`build/compile-NativeGoodPairScale.txt`) |

Attempt 1 (`build/compile-NativeGoodPairScale-attempt1.txt`) had one unsolved `simp` goal in the coordinate
lemma. It was fixed with `split_ifs <;> simp`; CP1 and CP2 were unchanged.

## Strict ALL-owned gate (`build/GateNGS.lean.txt` → `build/gate-NGS.txt`, exit 0)

```
MODULE	NativeGoodPairScale	7
COUNT	7
STD3	#[propext, Classical.choice, Quot.sound]
```

- `GoodPairScale.armPt_negPart_coord`, `RelativeGradientFlow.exists_native_flow_armPt_eq` and
  `RelativeGradientFlow.nativeGoodPairAt_of_le` depend on `[propext, Classical.choice, Quot.sound]` only.
- Root's `nativeGoodPairAt` is printed unchanged.

## Not claimed

Isolation, cancellation, Whitney/DET, a proper product, Poincaré.
