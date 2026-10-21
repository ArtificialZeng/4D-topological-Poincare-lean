# RECEIPT — CL-NATIVE-FINITE-TWIST (root dispatch `f9f3a63b1056bd5dd6a4856034a70cde1441cea9`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. The scope is
`research/git_claude/native_finite_twist/` (exclusive). ACK: `e67476799`.

## Runtime (official, same native environment)

- Lean: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
  This is the binary named by Codex's frozen `native_relative_critical_swap/environment.json`.
- `compile-nft.sh` sets `LEAN_PATH` to three parts, in order:
  1. this scope's `objects/`;
  2. my `native_equal_index/objects` (built from the `b37b1d9cb` sources, unchanged since);
  3. the EXACT 375-entry `LEAN_PATH` of that `environment.json`.
- Only own-object prefixes are added. No old-library rebuild.

## Frozen inputs (working-tree git blob = committed blob)

| file | commit | blob |
|---|---|---|
| `NativeEqualIndexSard.lean` | `b37b1d9cb` | `d6c168c819ae5fc8a7d0e066f80a4c47fab5a306` |
| `NativeEqualIndexPosition.lean` | `b37b1d9cb` | `e62c26403577025501bf37c2d5103888667e2a30` |
| `NativeEqualIndexEnds.lean` | `b37b1d9cb` | `74fb1f7c346ff91a8404dae655d322fde68d2e68` |
| `NativeTwistedSpheres.lean` | `ff37ddebe` | `60ed8fc4c9e1bfa2774fd4cb8037eebe3ce00152` |
| `NativeTwistedSphereDisjoint.lean` | `ff37ddebe` | `553f897d2e355b200588ce40dc68e2af1143cb0f` |
| `NativeRelativeSard.lean` | `ff37ddebe` | `e8f298d767d04a655a6e8a9e9df0ef97bdef15a2` |
| `ActualNativeGeneralPosition.lean` | `ff37ddebe` | `c9cc1be30a4ecc7454234b2b4c47173a7fff7592` |
| `NativeRelativeGradientFlow.lean` | `ff37ddebe` | `4bb77f8c540911e8fa0c6efed749accc044bfc80` |

The reference `EqualIndexPosition.lean:473-551` is ported, not imported.

## Source

| file | sha256 | compile |
|---|---|---|
| `NativeFiniteTwist.lean` | `c808ffeab147f8aca26d9f8ff29993015c5929d301e29bee5d7d6ebb0846084e` | exit 0, no messages (`build/compile-NativeFiniteTwist.txt`) |
| `compile-nft.sh` | `376d9ebbda837b35dc81bfda0767ae3e2a36f1c5e846e1b00d2beb0eb52a8d74` | |

The namespace is `Poincare4D.NativeRelativeCriticalSwap.FiniteTwist`, a new sub-namespace. Native names resolve as
in the frozen producer.

## Strict ALL-owned gate (`build/GateNFT.lean.txt` → `build/gate-NFT.txt`, exit 0)

```
MODULE	NativeFiniteTwist	5
COUNT	5
STD3	#[propext, Classical.choice, Quot.sound]
```

```
Poincare4D.NativeRelativeCriticalSwap.FiniteTwist.exists_native_twist_stage_ends	#[propext, Classical.choice, Quot.sound]
Poincare4D.NativeRelativeCriticalSwap.FiniteTwist.exists_native_twist_stage	#[propext, Classical.choice, Quot.sound]
_private.NativeFiniteTwist.0.Poincare4D.NativeRelativeCriticalSwap.FiniteTwist.fiveIsManifold	#[propext, Classical.choice, Quot.sound]
Poincare4D.NativeRelativeCriticalSwap.FiniteTwist.exists_sard_z_finite_index_one	#[propext, Classical.choice, Quot.sound]
Poincare4D.NativeRelativeCriticalSwap.FiniteTwist.disjoint_spheres_twisted_le	#[propext, Classical.choice, Quot.sound]
```

The 4 terminal theorems print `[propext, Classical.choice, Quot.sound]`.

There are two POSITIVE checks in the gate (both compiled):
- `disjoint_spheres_twisted_le` implies Codex's frozen `disjoint_spheres_twisted`. The frozen form needs strict
  `c < g q - ε` and the corridor up to `g q - ε`; it yields `c ≤ g q - ε`, `c ≤ b` from `g q < b`, and the
  corridor through `c`. So the local statement is a genuine generalization.
- `exists_sard_z_finite_index_one` instantiates at `Q = ∅`.

## Controls (expected failures; `build/Control*.lean.txt` → `build/control-*.txt`)

1. **`ControlFrozenCorridor`.** The frozen `disjoint_spheres_twisted` on the REFERENCE inputs fails with
   "Application type mismatch: `hcq : c ≤ g q - ε` … expected `c < g q - ε`".
2. **`ControlSinglePair`.** The one-pair `EqualIndex.exists_sard_z_index_one` for a single `q₀ ∈ Q` does not give
   avoidance for ALL `q ∈ Q`: `Type mismatch`.
3. **`ControlTangencyEnds`.** End tangency `htanE` is not the pointwise `E.V y = D.V y`: `Type mismatch`.

## Not claimed

Finite-stage induction, `arm_avoids_of_tube` (DeepSeek DS173), all-pairs, positive-time arm avoidance, common ε,
corners and cap family (Codex), cancellation, a proper product, Poincaré.
