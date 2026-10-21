# RECEIPT — CL-NATIVE-EQUAL-INDEX CP0–CP2 (root dispatch `0210928e3`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`, scope
`research/git_claude/native_equal_index/` (exclusive). ACK: `89ddaa63b`.

## Runtime (official)

- Lean: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
  This is the `lean` binary named by Codex's frozen `native_relative_critical_swap/environment.json`.
- `compile-ne.sh` sets `LEAN_PATH` to this scope's `objects/`, followed by the EXACT 375-entry `LEAN_PATH` of
  that `environment.json`. Entry 0 is the native `dependency_objects`, entry 1 is the native `objects`, and the
  Mathlib pin is the same. `LEAN_SYSROOT` and `LEAN_SRC_PATH` are unset.
- No new prefix and no rebuild of any frozen module.

## Frozen inputs (read-only; working-tree git blob = blob at `ff37ddebe`)

| file | blob |
|---|---|
| `ActualNativeGeneralPosition.lean` | `c9cc1be30a4ecc7454234b2b4c47173a7fff7592` |
| `NativeRelativeSard.lean` (= blob at `a4f1c3622`) | `e8f298d767d04a655a6e8a9e9df0ef97bdef15a2` |
| `NativeNoCommonTrajectories.lean` | `ce82aabf49dc90a4ed64c509903cd63935969c80` |
| `NativeTwistedSphereDisjoint.lean` | `553f897d2e355b200588ce40dc68e2af1143cb0f` |
| `NativeTwistedSpheres.lean` | `60ed8fc4c9e1bfa2774fd4cb8037eebe3ce00152` |
| `NativeRelativeGradientFlow.lean` | `4bb77f8c540911e8fa0c6efed749accc044bfc80` |
| `NativeFlowLevelComparison.lean` | `d989c0035e24ae5222494b19c1ed04edaae17e94` |
| `NativeGradientFlowLaws.lean` | `20dcc3f9a1c46a527958da797f6c240737d6dee7` |

The reference `stable435/.../EqualIndexPosition.lean` is NOT imported. Lines 23–93 were PORTED with provenance:
`exists_avoid_finite`, `toE_smul`, `sphereParam_smul` and `sphereParam_index_one` (all generic). The native forms
of the two `D.sardMap` statements are stated for the actual `F`.

## Sources (sha256)

| file | sha256 | compile |
|---|---|---|
| `NativeEqualIndexSard.lean` (CP0) | `5b5f47f2fdb2eb84fd3ed841fe76696f996677c99762a1497949bb7cb31dcb57` | exit 0, no messages (`build/compile-NativeEqualIndexSard.txt`) |
| `NativeEqualIndexPosition.lean` (CP1) | `683d425565172baa18b0a20e75a1af20f5f3afb7f7ad3f2df050e6e629da0d6b` | exit 0, no messages |
| `NativeEqualIndexEnds.lean` (CP2) | `324b8286e1174f39b0096364802d1d00aa9a15dff53a34155b8abf61aabd7fac` | exit 0, no messages |
| `compile-ne.sh` | `553ce71715d2753c7eb9272328ca5b3d9114d1472ed472a46d5df07d26dae318` | |

Namespace: `Poincare4D.NativeRelativeCriticalSwap.EqualIndex`, a NEW sub-namespace.
- With it, the copied proof resolves names exactly as the producer does.
- A plain `open` made the native lemmas ambiguous with their Boundaryless `GradientLikeStrip` namesakes, and the
  first build timed out at `disjoint_spheres_twisted`.

## Strict ALL-owned gate (`build/GateNE.lean.txt` → `build/gate-NE.txt`, exit 0)

```
MODULE	NativeEqualIndexSard	19
MODULE	NativeEqualIndexPosition	2
MODULE	NativeEqualIndexEnds	5
COUNT	26
STD3	#[propext, Classical.choice, Quot.sound]
REPLACED	hidx (index 20) -> hkq : (D.chart q hq).k = 1 ; hkp : 1 ≤ (D.chart p hp).k
OUTPUT	10 later binders + complete output	reducible-defeq; only-producer #[_private.ActualNativeGeneralPosition.0.Poincare4D.NativeRelativeCriticalSwap.fiveIsManifold]; only-CP1 #[_private.NativeEqualIndexPosition.0.Poincare4D.NativeRelativeCriticalSwap.EqualIndex.fiveIsManifold]
```

Prefix binders before `hidx`: each is structural, or reducible-defeq where the only differing constants are the two
modules' private `fiveIsManifold` proofs of the Prop-valued `IsManifold fiveModel ∞ W`.

```
0 P structural
1 inst#3 structural
2 inst#6 structural
3 inst#10 structural
4 inst#36 structural
5 U structural
6 g structural
7 a structural
8 b structural
9 crit structural
10 hf structural
11 D reducible-defeq; only-producer #[_private.ActualNativeGeneralPosition.0.Poincare4D.NativeRelativeCriticalSwap.fiveIsManifold]; only-CP1 #[_private.NativeEqualIndexPosition.0.Poincare4D.NativeRelativeCriticalSwap.EqualIndex.fiveIsManifold]
12 F structural
13 htan reducible-defeq; only-producer #[_private.ActualNativeGeneralPosition.0.Poincare4D.NativeRelativeCriticalSwap.fiveIsManifold]; only-CP1 #[_private.NativeEqualIndexPosition.0.Poincare4D.NativeRelativeCriticalSwap.EqualIndex.fiveIsManifold]
14 hint reducible-defeq; only-producer #[_private.ActualNativeGeneralPosition.0.Poincare4D.NativeRelativeCriticalSwap.fiveIsManifold]; only-CP1 #[_private.NativeEqualIndexPosition.0.Poincare4D.NativeRelativeCriticalSwap.EqualIndex.fiveIsManifold]
15 p structural
16 q structural
17 hp structural
18 hq structural
19 hpq structural
```

Every one of the 9 printed terminal theorems depends on axioms `[propext, Classical.choice, Quot.sound]`.

## CP1 audit

- `build/cp1-diff-vs-producer.txt`: the diff against producer lines 21–275 has exactly two hunks.
  - The name and `hidx` become `hkq`/`hkp`.
  - The 4 strict lines (`hlt` and `F.exists_sard_z … hlt …`) become one `exists_sard_z_index_one` line.
- After the swap, no `hidx`, `hlt` or `morseIndex` occurs in the proof, and no strict-index fact is in scope. The
  proof compiles, so none of the downstream lemmas consumes a strict index.

## Controls (expected failures; `build/Control*.lean.txt` → `build/control-*.txt`)

1. **`ControlStrictIndex`.** At both chart indices one, the producer's `hidx` reduces to `1 < 1`: `omega could not
   prove the goal`.
2. **`ControlDimZero`.** Finite avoidance at receiving dimension 0 needs `1 ≤ 0`: `omega could not prove the goal`.
3. **`ControlTangency`.** End tangency `htan'` is not the pointwise end equality `D'.V y = D.V y`: `Type mismatch`.

## Not claimed

The finite all-pairs equal-index stage, positive-time arm avoidance for `leftSphere_direct`, global `armsAgree`, the
bridge, cancellation, working-level SC, a proper product, and Poincaré.
