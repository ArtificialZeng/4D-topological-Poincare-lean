# RECEIPT — CL-NATIVE-MOVE-VALUE-BANDS (root dispatch `e9fc458497975fdef4d933f35bf98fdc208b2234`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_move_value_bands/`; ACK `641ebc9b2`.

## Read-only sources

- **Reference.** `stable435/.../Morse/Cancellation/Setup/Isolate.lean:1915–1964` (`exists_value_levels`) and the
  numeric blocks of `exists_moves` (`Isolate.lean:1992–2117`). These are ported, NOT imported.
- **Exact target.** `source/Target.lean`, sha256
  `ea82909bde27662fa6314c044963520e4b1e3c5834760834dfb4ba79f3cb02d6`. It is byte-identical (`cmp`) to the
  packet's `coord/dispatch/claude-native-move-value-bands/ExactTarget.lean.txt` at integration `e9fc45849`. It was
  compiled unchanged, as module `Target`, in `build/Target-001` (exit 0; its log holds only the file's own `#check`
  output).

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `4d401af9261e3ae20461830ccb4d6520c9e4ed77376b5c722371ceb14e61c8fd`), with 619
  `LEAN_PATH` entries.
- Self-watchdog on every run: 5–6 s each, peak RSS < 3.8 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeMoveValueBands.lean` | `01542ecea5714b28f55575b43d9c2e814a702c68e0f6885c54ea21dd3e81363e` | `build/NativeMoveValueBands-003`: exit 0, no messages |
| `source/GateMVB.lean` | `d162adfcac7fdee4a752d31b99440c3033eeb097905cef397cfdd00f4d95de8a` | `build/GateMVB-001`: exit 0 |

Objects (not committed):
- `NativeMoveValueBands.olean`: `76f519590fd1947a480af7253b61aae76db0249458571583259ef011235f140d`;
- `Target.olean`: `787bd72ddcf1c4fe88084b54aed5b911ef5100d5e580caffac3b51ad7ffdcd94`.

## Honest attempt history

- `NativeMoveValueBands-001`: exit 0. All three phases and the three exact-target checks compiled on this first
  build. There were lint warnings only: unused `T2Space` on the three producers, and unused `hG` in phase 2, where
  `0 < G` follows from `0 < ε` and `24 ε < G`.
- `NativeMoveValueBands-002`: exit 0. I added `omit`s on the producers and renamed the phase-2 binder to `_hG`; the
  target's input is kept. `T2Space` lints remained on the three `_holds` checks, because the target definitions do
  not take `T2Space`.
- `NativeMoveValueBands-003`: exit 0, clean. This is the final source.
- `GateMVB-001`: exit 0, on the first run.

## Gate (`build/GateMVB-001.log`)

- The gate is strict. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- It covers `NativeMoveValueBands` (own) and `Target` (root's spec, audited for safety).
- Result: `MODULE NativeMoveValueBands 11`, `MODULE Target 13`, `COUNT 24`, `STD3 #[propext, Classical.choice,
  Quot.sound]`.
- `#check @` prints the exact type, and `#print axioms` gives `[propext, Classical.choice, Quot.sound]`, for each of
  the three producers and the three `_holds` theorems.
- The three `_holds` theorems' types are LITERALLY `NextIsolationTargets.nativeValueLevelsTarget`,
  `nativeLoweringBandTarget` and `nativePostLoweringZeroBandTarget`.
- The gate also re-proves all three, by independent `example`s for arbitrary `P`/`U`/`g`/`a`/`b`/`crit`.
- The source contains no `sorry`, `admit` or `axiom`.
