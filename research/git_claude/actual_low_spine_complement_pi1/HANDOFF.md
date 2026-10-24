# HANDOFF — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (milestone 1)

- Milestone proof: `a20ff8a92a578e8272d5d1a47090b485301c8224`. Frozen Target/Raw (committed before any proof):
  `5edbad90bcbc789e988f470fa5f9f5cee6b39873`.
- Commits: ACK `0264dad11b0b72aea5af1a9f5e4010f1d595e76a`, report `003e4892767cf6f94a24b0e0dccd53703c122598`.
- Author: Claude-Q. Status AUTHOR_VERIFIED milestone. No push.
- **NOT delivered:** `lowSpineComplementPi1Target`, `lowSpineSurjectivityTarget`, `lowSpineInjectivityTarget`. The gate
  certifies that no owned theorem has these types.

## Consume

- Modules: `LowSpinePi1` (milestone, with the exact consumers) and `LowSpineCollar` (reduction); the frozen
  `LowSpinePi1Target`/`LowSpinePi1Raw`; the gate is `GateLowSpinePi1`.
- Objects: `research/git_claude/actual_low_spine_complement_pi1/objects/`.
- LEAN_PATH: exactly `environment/environment.json` (sha256 `4fa1179c01c526b0ce2bfab68bab085327fb16e6eda2b212016d49619e0887b6`).
  It is own objects + the claude meridian path verbatim + root-lineage directories appended.
- Namespaces:
  - Target/Raw: `Poincare4D.ActualLowSpinePi1Next`;
  - proofs: `Poincare4D.ActualLowSpinePi1Proof`.
  They need `synthInstance.maxSize 4096` and `backward.isDefEq.respectTransparency false`.

| theorem | status |
|---|---|
| `lowSpineNonemptyTarget_holds : lowSpineNonemptyTarget` | FULLY SUPPLIED, exact frozen type; `exact_nonempty_consumer` passes the frozen raw consumer |
| `surjectivity_of_collarObligation : (∀ T, NoTerminalVertices T → CollarSurjObligation T) → lowSpineSurjectivityTarget` | proved; conditional only on the obligation |
| `injectivity_of_collarObligation : (∀ T, … → CollarInjObligation T) → lowSpineInjectivityTarget` | proved; conditional only on the obligation |
| `main_of_collarObligations`, `exact_main_consumer_conditional` | the main frozen raw consumer, applied to the conditional assembly |
| `pushX : C(I × X, X)`, `pushY : C(I × Y, Y)`, `pushTrack`, `pushFun_zero`, `pushFun_one_not_collar` | the actual root-collar strong deformation |
| `collarFree_lowSpine_iff`, `childCore_not_collar` | off the open collar, `C₁₋₂ = ⋃_w C₂(w)` |
| `rayHomeo`, `blockPush`, `root_overlap_mem_positiveBoundary`, `root_child_core`, `blockPush_lowSpine_iff` | reusable root-chart and seam lemmas |

## Exact remaining obligations

```
CollarSurjObligation T : ∀ (y : ThreeStageLowSpineComplement T)
    (γ : Path (lowSpineRootInclusion T y) (lowSpineRootInclusion T y)),
    (∀ t, (γ t).val ∉ collarSet T) →
      ∃ γ' : Path y y, (γ'.map (lowSpineRootInclusion T).continuous).Homotopic γ

CollarInjObligation T : ∀ (y : ThreeStageLowSpineComplement T) (γ : Path y y), (∀ t, (γ t).val ∉ collarSet T) →
    ∀ F : (γ.map (lowSpineRootInclusion T).continuous).Homotopy (Path.refl (lowSpineRootInclusion T y)),
      (∀ p, (F p).val ∉ collarSet T) → γ.Homotopic (Path.refl y)
```

In words: push collar-free loops (resp. null-homotopy disks) off the depth-1 cores `C₂(w)`. Planned producers:
- **(P-N)** a neighbourhood of `C₂(w)` in the collar-free part inside `blockIn T 1 w`;
- **(P-S)** block-local path surjectivity in `FiniteKinkPlumbing.Space sign`, from a tilted pushoff of the
  pinched-interval graph and connectivity of the core complement;
- **(P-I)** disk general position against `C₂(w)`. Each meridian is null in `Y` by CP2 `160623043` (consumed).

Meridian nullity alone does not give the isomorphism and is not claimed to.

## Receipts (current sources; every source, olean and environment hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/LowSpinePi1Target-002.json` | `914a39ffc28b03eec25e026239f44f2ef38f491fbcc849005004a3deaa8a5433` | `306dc2706ccf73cbe407b8907c782126931d6ed19f523161968824e5b6ca81e6` |
| `build/LowSpinePi1Raw-002.json` | `8509e8a5177ed2417c828fe0b2d9da91f513540415be1f0041ee5186f7ce74fe` | `1bb4b1388bde123570e3cc4f2327bc307124273e81613a990fd826f6a13f7aad` |
| `build/LowSpineCollar-001.json` | `f86531b27addf38ef00e5f64925d101e1707d52e383a568f3e8e422e8552ae85` | `f16f6f1a5f24cf440b4ed54c49be80125197f4a848a33a9ca0ceddeae6ad16a2` |
| `build/LowSpinePi1-002.json` | `da1ce2ac5380a737921cb8ebbad3067d9022d657ce7d6750e4f00aa667cb75d7` | `5d7f279f59559f6c376a59ad70eac0305c1d8c14c9962ebb435cc27c3e2631c0` |
| `build/GateLowSpinePi1-001.json` | `987e18dadd6006397a74b03e5abdc8e636b162b14124e72f8550a8e219b7064b` | `c0df5c8ab7e9770fb7d9b887bebe86a5773b93cbd97a1356a7b2c39a8643e437` |

**Gate-001:**
- ALL108 (private 0, generated 27), closure 81,602, std3/safety;
- `NOT_CLAIMED`/`SUPPLIED` clauses;
- 21 direct USES;
- collaring names only via canonical `nodeBlock`.

**Direct pins:** claude `fc2b4231c`/`c36e60cbb`/`79a46b775`/`e1a492a58`; my `f83202f09`; root `dbd9f7237`. Each
olean matches its receipt, and each receipt's source matches both the commit blob and the live file.

## Not claimed

- the two obligations, hence the main target and both checkpoints;
- the free-basis description, the reembedded tower `Q`, 4.2–5.1, framing, DET.

The original theorem is OPEN. Work continues in this same scope on (P-N)/(P-S)/(P-I).
