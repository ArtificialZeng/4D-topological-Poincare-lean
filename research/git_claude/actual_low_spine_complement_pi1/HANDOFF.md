# HANDOFF — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (milestone 3: main target supplied)

- Proof: **`17558d6d8e0685ef2bbf7ed538aa589edb1eef46`**.
- Injectivity leaf freeze, committed before any leaf proof: `86fc7bbeca1aebd0badddc4cb8f78b1df2f5d97c`.
- Original Target/Raw freeze: `5edbad90bcbc789e988f470fa5f9f5cee6b39873`.
- Earlier milestones: `a20ff8a92` (collar reduction) and `16cd1c460` (surjectivity).
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.
- Contract: continuation in integration `f2a2e3d67`, CL-TWO-LIFT-SEMANTIC-CHECK part 2.
  - Part 1 (the review) is handed off separately: review `82d23e23b`, handoff `e947fb02e`.

## Delivered (exact frozen types, no premise)

| theorem | type |
|---|---|
| **`lowSpineComplementPi1Target_holds`** | **`lowSpineComplementPi1Target`**: nonempty, and the inclusion `T₃ − C₁₋₂ → T₃ − C₁` is a `π₁` bijection at EVERY basepoint |
| `lowSpineInjectivityTarget_holds` | `lowSpineInjectivityTarget` |
| `lowSpineSurjectivityTarget_holds`, `lowSpineNonemptyTarget_holds` | milestone 2, unchanged |
| `collarInjTarget_holds` / `collarInjObligation_holds T hT` | the remaining milestone-2 obligation |
| `gridPushoffTarget_holds` | (A) generic grid pasting |
| `sourceMeridianNullTarget_holds` | (B) `jointPush` meridians null in `T₃ − C₁₋₂`, the only use of CP2 |
| `collarFreeGoodBasisTarget_holds` | (E) a `LoopDead` flat-piece basis at the collar-free spine |
| `exact_main_consumer`, `exact_inj_consumer` | the frozen raw consumers on the real producers |

## Consume

- Modules: `CollarInj` (main target), and through it `ProductPieces`, `ProductLoopDead`, `SourceMeridian`,
  `GridPushoff` and the frozen `CollarInjTarget`; the milestone-2 modules; the gate `GateLowSpinePi1` (revision 3).
- Objects: `research/git_claude/actual_low_spine_complement_pi1/objects/`.
- LEAN_PATH: exactly `environment/environment.json`, sha256
  `4fa1179c01c526b0ce2bfab68bab085327fb16e6eda2b212016d49619e0887b6`.
- Namespaces:
  - proofs: `Poincare4D.ActualLowSpinePi1Proof`;
  - targets: `Poincare4D.ActualLowSpinePi1Next`;
  - leaves: in `…Proof`.

  They need `synthInstance.maxSize 4096` and `backward.isDefEq.respectTransparency false`.

## Receipts (all exit 0, zero warnings, std3; source, olean and environment hashes equal the live files)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/LowSpinePi1Target-002.json` | `914a39ffc28b03eec25e026239f44f2ef38f491fbcc849005004a3deaa8a5433` | `306dc2706ccf73cbe407b8907c782126931d6ed19f523161968824e5b6ca81e6` |
| `build/LowSpinePi1Raw-002.json` | `8509e8a5177ed2417c828fe0b2d9da91f513540415be1f0041ee5186f7ce74fe` | `1bb4b1388bde123570e3cc4f2327bc307124273e81613a990fd826f6a13f7aad` |
| `build/CollarInjTarget-001.json` | `91d4893af8802e819b931ac69ae773ed4c926a5ab8b683229d0afc751cabfb0a` | `ffba31bfa15abc35ab6f0b473ebd573990e8e9c8185433978902cf6543efdfbb` |
| `build/GridPushoff-001.json` | `a1fd9055380a862a…` | `c6e4aca905ae4f12…` |
| `build/SourceMeridian-001.json` | `425f15347587958e…` | `1126cd260fd56ed0…` |
| `build/ProductLoopDead-001.json` | `b0c3972a4531f2d1…` | `9822b1d165434a39…` |
| `build/ProductPieces-001.json` | `ce19872c37e7c3f1…` | `912ee651811597a6…` |
| `build/CollarInj-001.json` | `8aa8e95078ed6f6b…` | `328e6c89fc09769c…` |
| `build/GateLowSpinePi1-003.json` | `1ff7c7547d447bd6…` | `52e4d8df909aec47…` |

The milestone-2 receipts (`LowSpineCollar-001`, `PathPushoff-001`, `BlockFlatPieces-001`, `CollarSurjectivity-001`,
`LowSpinePi1-003`) are unchanged.

**Gate-003:**
- ALL388 over 14 modules (private 4, generated 101), std3/safety, closure 82,834, 46 direct USES;
- `SUPPLIED` with EXACT frozen types for the main target, all three checkpoints and the four injectivity leaves;
- collaring names only via canonical `nodeBlock`.

**Direct pins:**
- earlier: claude `fc2b4231c`/`c36e60cbb`/`79a46b775`/`e1a492a58`/`4e0b93ed5`, root `d6dc3bf60`/`dbd9f7237`, my
  `f83202f09`;
- **new: claude `160623043` `MeridianDisk`** (`lemma41_meridian_filling`). Its olean equals the receipt, and its
  source equals the commit blob and the live file.
- Closure check: 6937 modules resolve to byte-identical oleans under this environment and under claude's committed
  CP2 environment.

## Not claimed

Free basis, reembedded `Q`, 4.2–5.1, framing, DET. Independent semantic acceptance is pending. The original theorem
is OPEN.
