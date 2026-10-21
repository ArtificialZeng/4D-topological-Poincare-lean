# RECEIPT — CL-NATIVE-ALLPAIR-GEOMETRY CP0–CP1 (root dispatch `57a1d5134797b9df95305d6b7dc8afc45e996042`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`, exclusive scope
`research/git_claude/native_allpair_geometry/`. ACK: `27c89a592`.

## Runtime

- Official Lean 4.35.0, in the WORKING stage environment.
- `compile-nag.sh` builds `LEAN_PATH` in this order:
  1. this scope's `objects`;
  2. my `native_equal_index_stage/objects` (`eba288b48`; stage blob `e161649b57ef0e33f78c36ee9d62f2baf89b83bc` = committed);
  3. `native_finite_twist`;
  4. `native_equal_index`;
  5. DS173 `5f40832d3`;
  6. the exact DS174 `f53094fe6` environment (DS174/172/171/170, Codex low-handle, then the native `ff37ddebe`
     base).
- The pending uniqueness module is not used.
- Self-watchdog: build 9 s and gate 10 s, peak RSS under 4 GB. No `pp.deepTerms`, no optional negative controls.

## Source

| file | sha256 | compile |
|---|---|---|
| `NativeAllPairGeometry.lean` | `95f16dd4bbfef3bfd347443244f08efe8c2224440ace0c8040b3c4f8641a42ed` | exit 0, no messages (`build/compile-NativeAllPairGeometry.txt`) |
| `compile-nag.sh` | `a86cdbb883a0685437a323b45e6ef6e3569d10a6a6ae1745b02544cdba426c10` | |

The reference `EqualIndexPosition.lean` is ported, not imported: lines 363–383 (chart level), 1426–1492 (orbit
separation) and 1493–1496 (left sphere).

## Strict ALL-owned gate (`build/GateNAG.lean.txt` → `build/gate-NAG.txt`, exit 0)

```
MODULE	NativeAllPairGeometry	5
COUNT	5
STD3	#[propext, Classical.choice, Quot.sound]
```

`orbit_separation_of_tube_noBall`, `leftSphere_avoid_of_tube_noBall` and `allPairs_of_tube_noBall` depend on
`[propext, Classical.choice, Quot.sound]` only.

## Conditional status

Every terminal theorem takes the explicit LOCAL whole-tube no_ball statement `hnoball` (reference 1327–1383
conclusion) as a hypothesis. Its supplier is Codex's `native_no_ball_tube_repair`, not yet delivered here. Until
it is discharged, and root's uniform re-shrink (1224–1326) is frozen, no from-original all-pairs producer is
claimed.

## Not claimed

The no_ball supplier, the re-shrink, the from-original all-pairs producer (CP2), cancellation, Whitney, DET, a
proper product, Poincaré, or whole-window boundary regularity.

## Addendum: the no_ball supplier consumed (`NativeAllPairOfTubes.lean`)

- **Supplier.** Codex `native_no_ball_tube_repair` `81b5b9172`, frozen. `NativeNoBallOfTubePoint.lean` blob
  `c2d2ebbc7af74c3bab2bc3205271736e5aedceb8` equals its committed blob.
- **Build environment.** `compile-nag.sh` now adds `native_no_ball_tube_repair/objects` before DS173.
  `NativeAllPairGeometry` was recompiled in it (`build/compile-NativeAllPairGeometry-recheck.txt`, exit 0, no
  messages).
- **Source.** `NativeAllPairOfTubes.lean` sha256 `44ae4dff1e3393ad65906de17c3ce64f5d30078135bafd9fe15ec85e7f9f2e9b`.
  Compile: exit 0, no messages, 5 s (`build/compile-NativeAllPairOfTubes.txt`).
- **Gate.** `build/GateNAG2.lean.txt` → `build/gate-NAG2.txt`, exit 0:
  `MODULE NativeAllPairGeometry 5`, `MODULE NativeAllPairOfTubes 2`, `COUNT 7`, std3 only.
- **Result.** `allPairs_of_tubes` is the reference all-pairs output with NO no_ball hypothesis. It is still
  conditional on the real tube geometry (root's uniform re-shrink, 1224–1326).
- **compile-nag.sh** sha256 `0dceb90414571346005e0c03afd5ab4eab43e9dde3e14cc23654ab5d0d613fa4`.

## CP2: the from-ORIGINAL all-pairs producer (`NativeAllPairOriginal.lean`)

- **Suppliers (frozen, consumed).**
  - Root re-shrink `5b1c41b726dd8a80f1bd49e4d6e05cfd0f3c90fe` (Codex `native_uniform_pair_tube_shrink`):
    `NativeUniformPairTubeShrink.lean` blob `6e02706245409556eb259d87b73446eb54960f1b` and
    `NativePairTubeShrinkTransfer.lean` blob `a0ff775f1c5c61cf9dcf73c311710bf382be5999`, both equal to their
    committed blobs.
  - Codex no_ball `81b5b9172`.
  - My CP3 `eba288b48` (DS174 `f53094fe6`).
- **Build environment.** `compile-nag2.sh` sha256 `0ed91e251aa8abc4578ac36cd5af1734898615125460c7e35ed3482947f4a586`.
  `LEAN_PATH` is this scope's objects : Codex no_ball objects : the EXACT re-shrink `environment.json`
  `LEAN_PATH` (re-shrink, DS176, root pair-tube control, my stage / finite twist / equal index, DS173, then the
  DS174 environment ending in the native `ff37ddebe` base).
- **Source.** `NativeAllPairOriginal.lean` sha256 `a2d2b6a7337ee6bf9e79f419a8d9e8ab69122862993161baf27561c83a528ffc`.
  Compile: exit 0, no messages, 8 s, peak RSS 3.6 GB (`build/compile-NativeAllPairOriginal.txt`).
- **Final gate.** `build/GateNAG3.lean.txt` → `build/gate-NAG3.txt`, exit 0, 8 s:
  `MODULE NativeAllPairGeometry 5`, `MODULE NativeAllPairOfTubes 2`, `MODULE NativeAllPairOriginal 2`,
  `COUNT 9`, STD3.
- **Exact final axioms.** `'Poincare4D.NativeRelativeCriticalSwap.AllPairGeometry.exists_nativeAllPairs_of_original'
  depends on axioms: [propext, Classical.choice, Quot.sound]`.
