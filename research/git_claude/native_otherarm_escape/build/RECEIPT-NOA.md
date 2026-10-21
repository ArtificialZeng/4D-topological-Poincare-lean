# RECEIPT — CL-NATIVE-OTHERARM-ROBUST-ESCAPE (packet `613d5c1ecb6777d82ca3118e0639daf164cef2c5`; setup `f63d8e2c2`)

- **Mathematical author.** Claude, the same single desktop writer. Worktree `/Users/zeng/Lean4D-worktrees/claude`,
  branch `agent/claude`. ACK `f2dd2abfe`.
- **Status.** Human expert NOT_REVIEWED. Independent review PENDING. Original theorem NOT_COMPLETE.

## Sources read and suppliers called (not reproved)

- **Reference, ported and NOT imported.** `CancelGoodExists.lean:136–227` (`exists_T₂`, `exists_ρ₁`).
- **Suppliers.**

| supplier | owner | used for |
|---|---|---|
| `F.leftSphere_terminal`, `nativeCaptured_index_zero_eq_basin` (`NativeBridgeClassBase`) | Codex | finite exit and capture |
| `F.indexZeroBasin`, `flow_mem_indexZeroBasin_iff` (`NativeIndexZeroBasinTube`) | Codex | basin and its flow invariance |
| `nativeGoodPairAt` (`NativeCommonEpsilonBridge`) | Codex | the two-arm witness |
| `F.exists_native_flow_armPt_eq` (`NativeGoodPairScale`) | my commit `63063f4d6` | same-index arm-scale transport |
| `transitionSheet` lemmas (`posPart`/`negPart`/`normSq_negPart`/`sheet_zero`/`contDiff_sheet`/`eq_of_parts`) | my `LevelTransition`, `df7899d29` | the opposite sheet |
| `flow_eq_chart_smul`, `chart_p_injective`, `chart_p_mem_image_ball`, `morseNorm_smul_pos` | my `CancelHdB`, `2c67983bd` | radial uniqueness and chart facts |
| `native_flow_ray_of_index_zero` | my `IndexZeroFlowRay`, `c7fb177b8` | the index-zero flow ray |
| `f_flow_eq_sub_of_avoid_uIcc`, `sub_le_f_flow`, `f_flow_antitone`, `F.smooth`, `continuous_flow` | Codex native flow laws | level law, monotonicity, continuity |
| `GoodPairScale.armPt_negPart_coord` | my `63063f4d6` | the sign of the opposite arm |

- **DS192.** DS192's selected-sheet `r₁` (`614953d10`) is NOT used and NOT duplicated.
- **Exact target.** `source/NativeOtherArmEscapeTarget.lean`, sha256
  `baeb8607a80d5e9ef6e240a2c9c6f86e4fc55101b5bdb586848b05171bf015f6`. It is unchanged since setup `f63d8e2c2` (`cmp`
  against the commit).

## Runtime

- Official Lean 4.35.0.
- Inherited `environment/build.py` (`7fbf186f…`).
- `environment/environment.json` (`e75218ee…`), unchanged from setup.
- No dependency rebuild.
- Self-watchdog: every build ≤ 13 s, with peak RSS < 4.1 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeOtherArmEscape.lean` | `3f0cc96a3a50a6c6869a049c5f4af4288e06279075ba494eff3dc665579e28f8` | `build/NativeOtherArmEscape-002`: exit 0, empty log |
| `source/GateNOA.lean` | `4f0d82d7aca36408414ac8accbf0be67cdf542e954f609bb1c80cc56b6f7a322` | `build/GateNOA-001`: exit 0 (first run) |

The olean is not committed: `NativeOtherArmEscape.olean`, sha256
`33ae6d128957d8423854862e22ebb7dd50d7f9341917132f7bad302a21ad67ae`.

## Attempt history (all receipts and source snapshots kept)

**`NativeOtherArmEscape-001`: exit 1.** There were two causes:
- The pattern `⟨-, -, j, -, hj'⟩` tried to clear `hk`, which `hj'` depends on, so `hj'` was never bound. The fix was to
  name it.
- `simpa` rewrote `fun μ => μ • y` into Pi-smul form. The fix was `Continuous.tendsto'` with `one_smul`.

**`NativeOtherArmEscape-002`: exit 0, no messages.**

## Gate (`build/GateNOA-001.log`)

- The gate is all-owned and module-indexed, including private and generated declarations. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeOtherArmEscape 12`, `MODULE NativeOtherArmEscapeTarget 13`, `COUNT 25`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of the three terminals.
- Three independent exact `example`s re-prove the three targets for arbitrary `P`/`U`/`g`/`a`/`b`/`p`/`q`.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved (in namespace `Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape`)

**`nativeOtherArmIndexAlignmentTarget_holds`, CP0.**
- `C.data.entry` puts the stored ν-arm in the basin (`selected_arm_mem_basin`).
- The same-index transport takes it to the ORIGINAL ε arm, using `ν < ε` from `C.nu_eq` and `r_q² < 2ε`.
- Against hgood's witness, the `Fin 2` cases give: arm `i` is in the basin iff `i = C.arm_index`.

**`nativeOtherArmFiniteEscapeTarget_holds`, CP1.**
- The opposite arm is not in the basin, and `g` is antitone along its orbit.
- No forward time meets the CLOSED p ball. This rests on the new geometric lemma `closedPModelBall_subset_basin`:
  - interior points are immediate;
  - for a sphere point, `F.flow ((μ² − ¼) rm²/2) (χ_p(μ•y)) = χ_p(y/2)` holds for every `½ < μ < 1`. This uses the
    index-zero ray, the unit level law along an orbit that avoids both small balls (`p` by injectivity, `q` by
    `D.disjoint`), and radial uniqueness. Continuity and Hausdorff limits at `μ → 1⁻` then give
    `F.flow (3rm²/8) (χ_p y) = χ_p(y/2)`.
- The strict exit comes from `leftSphere_terminal`/`bottom`. Capture at `p` would put the arm in the basin.

**`nativeOtherArmRobustEscapeTarget_holds`, CP2.**
- The closed p ball is closed (`isClosed_closedPModelBall`: a compact chart image in a Hausdorff space).
- On the compact `Icc 0 T₂`, with joint flow continuity, there is a neighbourhood of the opposite arm.
- The opposite sheet is `transitionSheet ε (armPt ε (i+1))`. It is continuous, equals the arm at `0`, and is unique
  given `nf = g q − ε`, `C.σ·uq < 0` and its positive part (the 1-D sign argument with `armPt_negPart_coord` and
  `C.sigma_eq`).
- With `ρ₁ = min r √ε`, the bound `4 neg² pos² ≤ ρ₁⁴` gives `‖pos‖ < ρ₁`.

## Remaining scope and boundaries

- This is NOT full perturbation-support avoidance or Good. That needs the separate selected-sheet / closed-middle-tube
  basin producer (DS192 and root) and the q-support height separation.
- Not claimed: cancellation, DET, a product or CH.
- No new premise. No push, and no account, model or permission change.
