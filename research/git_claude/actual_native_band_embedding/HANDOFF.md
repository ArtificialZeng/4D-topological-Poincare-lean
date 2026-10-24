# HANDOFF — CL-ACTUAL-NATIVE-BAND-EMBEDDING

- Proof: `ec0811eefaf2595f93877a55501ae31578f053b6`. Frozen Target/Raw (committed before the proof):
  `06b7e05aeff308736900efbdd70f6868f9a5f7cc`.
- Commits: ACK `60debdd18`, report `67b98f6bf`.
- Review delta for the multiband proof: `eb83419f8`.
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.

## Consume

- Modules: `NativeBandEmbedding` (proof, with `exact_consumer`) and `NativeBandEmbeddingRaw`; the gate is
  `GateNativeBandEmbedding`.
- Objects: `research/git_claude/actual_native_band_embedding/objects/`.
- LEAN_PATH: prepend this objects directory to root's `actual_native_multiband_avoidance` LEAN_PATH. The verbatim copy
  is `environment/environment.json`.
- Namespace: `Poincare4D.ActualNativeBandEmbeddingProof`.

| theorem | statement |
|---|---|
| `nativeBand_closedEmbedding sign k r s (hr : 0 < r) (hrs : r < s)` | `IsClosedEmbedding (nativeBand sign k r s)` on the whole `loopCircle × I`; endpoints kept, `s = 1` allowed |
| `nativeBand_disjoint sign k k' r s r' s' (hk : k ≠ k') hr hrs hr' hrs'` | `Disjoint (range (nativeBand sign k r s)) (range (nativeBand sign k' r' s'))` |
| `nativeBand_injective` | injectivity |
| `nativeBand_eq_positiveRay` | literal identification with root's block `positiveRay`, by `rfl` |
| `nativeBandEmbeddingTarget_holds` | the whole frozen target |

**For root's `CX-ACTUAL-RELATIVE-NATIVE-ANNULAR-AVOIDANCE`.** The literal band is an embedding, so its image may be
treated as an embedded annulus, not merely as an image. Use `IsClosedEmbedding.toHomeomorph` onto the range to transport
the boundary circles `v = 0, 1`. Distinct ports give disjoint bands. Zero height is excluded (`0 < r`).

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/NativeBandEmbeddingTarget-001.json` | `838b1c51b099137bb7bc6364df4b2832e391a30d9e112d3cce36e16864d0a320` | `cf5bfc6b2abfb0d6df7413810030456728ab5f1d795e3a41c30bd9303014bc6d` |
| `build/NativeBandEmbeddingRaw-001.json` | `39d9bc86823206ebfea967963047a218397c5ab49d3a595e8147f04d466e9030` | `871f55dc927dad3cc12fffdb7eca3f7cb8f7758031a3376c7b77031d7a6d7cc4` |
| `build/NativeBandEmbedding-001.json` | `eca741d8fae67d07eef354a2effcbef0d7488669f5f00043eae2278ba2eeb937` | `9dfa6b90a810a6659f1c240687be282f30ae5be15c7b530ee126ba411d79b6ff` |
| `build/GateNativeBandEmbedding-001.json` | `f6b2d06cedb43a208e97481a5e080f52f6be2a3a1b1146789bb710be284bde1f` | `46522d69f390282ad5785f68b5b05cf4b4922fcbb0179e5fed2b5a7b8b8bf837` |

**Gate-001:** ALL11 (private 0, generated 0), closure 42,731, std3/safety/`@exactRaw`, 8 direct USES.

**Direct pins** (`SUPPLIER_PINS.json`). Each olean matches its receipt, and each receipt's source matches both the
commit blob and the live file:
- root `b8153fb6f`;
- root `dbd9f7237` (`positiveRay`/`positiveRay_injective`);
- root `9c0060d97` (`originalTube_mem_positive`).

## Remaining (not claimed)

- changed-`C_j` arcs;
- 4.3;
- DET.

The original theorem is OPEN.
