# HANDOFF — CL-ACTUAL-NATIVE-ANNULAR-FULL-DISK

- Proof: `0c2c12779655019ef93f21b367a728f954973d6d`. Frozen Target/Raw (committed before the proof):
  `3008a3eb52a478e3de8a9547a03bb2d7df0c3896`.
- Commits: ACK `b7e9161fa`, report `7297e0be2`.
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.

## Consume

- Modules: `NativeAnnularFullDisk` (proof, with `exact_consumer`) and `NativeAnnularFullDiskRaw`. The definition
  `fullBand` lives in `NativeAnnularFullDiskTarget`. The gate is `GateNativeAnnularFullDisk`.
- Objects: `research/git_claude/actual_native_annular_full_disk/objects/`.
- LEAN_PATH: prepend this objects directory to root's `actual_relative_native_annular_avoidance` LEAN_PATH. The verbatim
  copy is `environment/environment.json`.
- Namespaces: `Poincare4D.ActualNativeAnnularFullDiskNext` (`fullBand`, target) and
  `Poincare4D.ActualNativeAnnularFullDiskProof`.

| theorem | statement |
|---|---|
| `fullBand_closedEmbedding sign k r s (hr : 0 < r) (hrs : r < s)` | `IsClosedEmbedding (fullBand sign k r s)` on `(loopCircle × I) × closedBall 0 (radius sign k)` |
| `fullBand_continuous` | `Continuous (fullBand sign k r s)` |
| `fullBand_zero sign k r s q w (hw : (w:Plane) = 0)` | `fullBand (q,w) = nativeBand sign k r s q` |
| `fullBand_ends sign k r s z w` | clock 0 gives `homotopyFun (symm r, tube (z,w))`; clock 1 gives `homotopyFun (symm s, tube (z,w))`; for EVERY `w` in the closed disk |
| `fullBand_disjoint sign k k' r s r' s' (hk : k ≠ k') …` | disjoint ENTIRE ranges |
| `fullBand_eq_positiveRay` | literally root's block `positiveRay` at the positive clock, by `rfl` |

**For root's next step** (shrink the normal radius uniformly, fix the ENTIRE end feet, avoid arcs with the thickened
annulus):
- `fullBand` is a closed embedding of a compact space;
- its image is compact;
- its zero section is the band;
- its end feet are the full disks at clock `r` and `s`.

Openness and local flatness are NOT proved, and no framing is implied.

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/NativeAnnularFullDiskTarget-001.json` | `743b2cc44c72e228cbf82842e6671c93d3afc29d4f25658b13d412cf91badf9a` | `694ffdf7202de845d83123ea231e4636a7c6d710835e2768b827714b0dfc77b1` |
| `build/NativeAnnularFullDiskRaw-001.json` | `ef37607a3c1d03dc88d1971424b2da4db85d167469242a1e743aba0be3ec96ea` | `6caa6acc255ac0ebbfeb03f91ccdc8862f2933c10f1895d2725d2c9644e15b4f` |
| `build/NativeAnnularFullDisk-001.json` | `3cb7b0b701b2b9228a632c2cd9c34e012ab2128452f16a59f1328c726bee1df1` | `5548cd05f701726e2c93027c20937b21aba2822a58a8009f98b524a3ce68b7bb` |
| `build/GateNativeAnnularFullDisk-001.json` | `2157544230dcaec2b0c5607155cc2ef3db4aae9fdcf86624b87ef588d6a80e60` | `f4efd353e825640e1f7db580c33e8bf670bb7f9fda5657bf2f6602c9db2cebf8` |

**Gate-001:** ALL13 (private 0, generated 0), closure 42,735, std3/safety/`@exactRaw`, 10 direct USES.

**Direct pins** (`SUPPLIER_PINS.json`). Each olean matches its receipt, and each receipt's source matches both the
commit blob and the live file:
- root `b8153fb6f`, `dbd9f7237` and `9c0060d97`;
- my `ec0811eef`.

## Remaining (not claimed)

- openness and local flatness;
- framing;
- changed-`C_j` arcs and Casson moves;
- 4.3, DET.

The original theorem is OPEN.
