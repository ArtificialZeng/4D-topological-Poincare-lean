# HANDOFF — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (milestone 2)

- Proof: `16cd1c460a5b0e8c1bbea8e8a5dd7a94003e6178`. Frozen Target/Raw (committed before any proof):
  `5edbad90bcbc789e988f470fa5f9f5cee6b39873`.
- Commits:
  - ACK `0264dad11b0b72aea5af1a9f5e4010f1d595e76a`;
  - milestone 1 `a20ff8a92a578e8272d5d1a47090b485301c8224`;
  - report `e8dfe739c79a785f8c5def252bdef1b235c8645d`.
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.
- **Delivered:**
  - `lowSpineNonemptyTarget`;
  - **`lowSpineSurjectivityTarget` (every basepoint, no premise).**
- **NOT delivered:** `lowSpineInjectivityTarget` and `lowSpineComplementPi1Target`. The gate certifies that no owned
  theorem has these types.

## Consume

- Modules:
  - `LowSpinePi1` (milestone, exact consumers);
  - `CollarSurjectivity`;
  - `BlockFlatPieces`;
  - `PathPushoff`;
  - `LowSpineCollar`;
  - the frozen `LowSpinePi1Target`/`LowSpinePi1Raw`.

  The gate is `GateLowSpinePi1`.
- Objects: `research/git_claude/actual_low_spine_complement_pi1/objects/`.
- LEAN_PATH: exactly `environment/environment.json`, sha256
  `4fa1179c01c526b0ce2bfab68bab085327fb16e6eda2b212016d49619e0887b6`.
- Namespaces: `Poincare4D.ActualLowSpinePi1Proof`; targets in `Poincare4D.ActualLowSpinePi1Next`. They need
  `synthInstance.maxSize 4096` and `backward.isDefEq.respectTransparency false`.

| theorem | status |
|---|---|
| `lowSpineSurjectivityTarget_holds : lowSpineSurjectivityTarget` | FULLY SUPPLIED; `exact_surj_consumer` passes the frozen raw consumer |
| `lowSpineNonemptyTarget_holds : lowSpineNonemptyTarget` | FULLY SUPPLIED; `exact_nonempty_consumer` |
| `collarSurjObligation_holds T : CollarSurjObligation T` | proved |
| `injectivity_of_collarObligation`, `main_of_injObligation`, `exact_main_consumer_conditional` | conditional ONLY on `CollarInjObligation` |
| `block_path_pushoff` | (P-S) in every finite-kink block, for any sign |
| `core_flatPiece` | flat convex chart piece at every core point, avoiding the positive boundary |
| `outside_core_iff`, `local_core_iff`, `chartMap_core_iff` | the core in every canonical chart |
| `path_pushoff`, `path_pushoff_of_flat`, `FlatPiece` | generic pushoff engine |
| `childPiece_open`, `explicit_open_tube`, `tubeOpenAt_rel_open` | (P-N) relative openness |
| `pushX`, `pushY`, `collarFree_lowSpine_iff` | root-collar deformation (milestone 1) |

## Exact remaining obligation

```
CollarInjObligation T : ∀ (y : ThreeStageLowSpineComplement T) (γ : Path y y), (∀ t, (γ t).val ∉ collarSet T) →
    ∀ F : (γ.map (lowSpineRootInclusion T).continuous).Homotopy (Path.refl (lowSpineRootInclusion T y)),
      (∀ p, (F p).val ∉ collarSet T) → γ.Homotopic (Path.refl y)
```

Planned producer: transversality of the null-homotopy disk against the depth-1 cores inside the same flat pieces.
- In those pieces the core is a coordinate plane.
- Small-disk boundary loops are fibre loops, null in `T₃ − C₁₋₂` by CP2 `160623043` (consumed).
- Refill and paste.

The finite-transverse-intersection (2+2=4) step is the open mathematical work. Meridian nullity alone is not claimed to
give injectivity.

## Receipts (current sources; every source, olean and environment hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/LowSpinePi1Target-002.json` | `914a39ffc28b03eec25e026239f44f2ef38f491fbcc849005004a3deaa8a5433` | `306dc2706ccf73cbe407b8907c782126931d6ed19f523161968824e5b6ca81e6` |
| `build/LowSpinePi1Raw-002.json` | `8509e8a5177ed2417c828fe0b2d9da91f513540415be1f0041ee5186f7ce74fe` | `1bb4b1388bde123570e3cc4f2327bc307124273e81613a990fd826f6a13f7aad` |
| `build/LowSpineCollar-001.json` | `f86531b27addf38ef00e5f64925d101e1707d52e383a568f3e8e422e8552ae85` | `f16f6f1a5f24cf440b4ed54c49be80125197f4a848a33a9ca0ceddeae6ad16a2` |
| `build/PathPushoff-001.json` | `2538f9f188d5a9b675c301aaf555a805f0667437faa1ab98ec3e7521325e9357` | `4c2c108f010e64e6ccee181c9a9d99cacd658f175decd2de25f6690732d87b49` |
| `build/BlockFlatPieces-001.json` | `1f67d506c15db9a841ee224860e66547ca56d34e9d3c9bad1162f5e9d0bff7fd` | `56b4bbd66a96a8e84461cc79f9c4aa4ef5ef4ebd855abfffdf154e6d795a6b86` |
| `build/CollarSurjectivity-001.json` | `e294466aa81081b8193fb87bb38509a2ea2218e8f9e7b8679061ce4686e910ae` | `2198bea72b21f1bde83e3fa6cfbb1fd29a7668ed35ca4f2d57ba5c7fbbab6fb9` |
| `build/LowSpinePi1-003.json` | `75b151e1260034cf2c920b45bead6c458036bc95dbf0c835e59304b0ea9ee744` | `5347f6ebb3b9d12ea06a0d40204dd2e3b88b6327b321562f24167e0286a438ac` |
| `build/GateLowSpinePi1-002.json` | `65965cdb915702886bcffc16d05ed2a08d5bca79c2f82867a47fc0ab60635923` | `efeaab64762d351cbc84e4ed6f35e1f01ce4b4b27ee2b2676e9d56b7c59c2544` |

**Gate-002:**
- ALL214 over 8 modules (private 4, generated 55), closure 81,946, std3/safety;
- `SUPPLIED` nonempty + surjectivity; `NOT_CLAIMED` main + injectivity;
- 32 direct USES;
- collaring names only via canonical `nodeBlock`.

**Direct pins:**
- claude `fc2b4231c`/`c36e60cbb`/`79a46b775`/`e1a492a58`/`4e0b93ed5`;
- root `d6dc3bf60`/`dbd9f7237`;
- my `f83202f09`.

Each olean matches its receipt, and each receipt's source matches both the commit blob and the live file; re-run at
handoff time.

## Not claimed

- `CollarInjObligation`, the injectivity checkpoint, the main target;
- free basis, reembedded `Q`, 4.2–5.1, framing, DET.

The original theorem is OPEN.
