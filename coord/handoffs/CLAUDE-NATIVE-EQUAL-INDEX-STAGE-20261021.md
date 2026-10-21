# CLAUDE handoff — CL-NATIVE-EQUAL-INDEX-STAGE (root dispatch `d726c2c123cd0adb6d6dc5f6b0e9de1644ff3fb8`)

**FROZEN at `eba288b481b106f2e0f495ac1b0662a5b7d36cb0`.** Scope `research/git_claude/native_equal_index_stage/`; ACK
`c4cb3208f`.
- **Sources.**
  - `NativeEqualIndexStage.lean` (CP0–CP2), sha256 `c84b7923…7728642`;
  - `NativeEqualIndexStageOriginal.lean` (CP3), sha256 `9d9085a9…6f113884`.
- **Receipt.** `build/RECEIPT-NST.md`.
- **Gate.** `build/gate-NST.txt`: COUNT 46 (44 + 2), std3 only, safety checks throw.
- **Control.** `build/control-ControlBaseNonempty.txt` (expected failure).

**Build.** Official Lean 4.35.0, peak RSS < 4 GB and 4–8 s per build, under a self-watchdog. `LEAN_PATH` is:
own objects : `native_finite_twist` : `native_equal_index` : DS173 `5f40832d3` : exact DS174 `f53094fe6` environment
(DS174/172/171/170, Codex low-handle, then the frozen native `ff37ddebe` base). All supplier blobs match their fixed
commits.

**To consume.** `import NativeEqualIndexStageOriginal` (or `NativeEqualIndexStage`). The namespace is
`Poincare4D.NativeRelativeCriticalSwap.EqualIndexStage`.

## Proved (actual physical-boundary `W = CappedCylinder (U:Set P)`, no Boundaryless; a faithful reference port)

### CP0 (reference lines 610–671)

- **`NativeStageSetup D₀ crit₁ ε`** has the reference fields: `hf`, `hε`, `hcrit₁` (crit₁ = the index-one
  points), `hgap` (40ε), `hab`, `hinj`, `hmid`, `hR` (2ε ≤ R²), `hr₀` (r₀² < ε/2) and `hrm` (65ε < rm²). It
  also has the ORIGINAL `htan` and `hint`.
- **`NativeStageInv D₀ F₀ D F crit₁ S ε`** for an ACTUAL `F : RelativeGradientFlow D` records:
  - chart, k, R and R' equal to `D₀`'s;
  - `r₀` not increased;
  - `rm² = 32ε` on `S`, and `rm` unchanged off `S`;
  - `Disjoint (F.rightSphere q … (g q + 33ε)) (F.leftSphere q' … (g q + 33ε))` for processed `q` and higher
    index-one `q'`;
  - REAL positive-time `F.flow t x ∉ D.smallBall q` from the `q'` left-sphere points;
  - `D.V = D₀.V` and `F.flow = F₀.flow` on both physical ends, for all t.
- **Accessors.** `.disjoint`, `.arm`, `.end_field`, `.end_flow`, `.htan` and `.hint` (the last two are derived,
  not stored).
- **Base.** `NativeStageInv.base` from the actual `D₀`, `F₀`.

### CP1 (reference lines 814–998): `NativeStageInv.step`

It adds a new `p` below every processed point.
1. ONE `FiniteTwist.exists_native_twist_stage_ends` twist (`1b455aa16`) handles all higher processed targets.
2. The common tube width uses `exists_uniform_tube_disjoint` (mine; reference 587–611) and `F.exists_tube_disjoint`.
3. The original `shrinkAt` shrinks the `p` chart.
4. Old data are preserved by DS173 `ArmFlowComparison.flow_eq_of_agree_above{,_neg,_of_le}`.
5. New arm avoidance uses DS173 `arm_avoids_of_tube`. Its local `hmid` comes from the OLD invariant and the setup's
   `hmid`. There is NO `harm`/`armsAgree` input.
6. The new strip's actual flow comes from `exists_relative_gradient_flow`, with tangency from the proved
   end-field equality (`shrunkV_of_notMem` together with the twist's support law and `hint`).

### CP2 (reference lines 1031–1075)

`exists_nativeStageInv_all (F₀) (hS) : ∃ D F, NativeStageInv D₀ F₀ D F crit₁ crit₁ ε`. It holds for every finite
`crit₁`, including the empty one.

### CP3: `exists_nativeEqualIndexStage_of_original D hg htan hint hinj hidx`

- **Input.** The original `D`.
- **DS174 step.** DS174 `exists_common_epsilon_setup` gives `ε`, `E`, `FE`, which become
  `NativeStageSetup E (crit.filter (morseIndex · = 1)) ε`.
- **Output.**
  - the full invariant for `D'` and `F'`;
  - `E`'s chart and `rm` relations to `D`;
  - `D'`'s chart, k, R and R' equal to `D`'s;
  - `D'.V = D.V` on both ends;
  - `F'.flow = FE.flow` on both ends.
- **Inherited from DS174.** `hinj` and `hidx` stay DS174's honest outstanding original-Morse inputs.

## Notes

- **Supplier status.** The flow-uniqueness supplier `2d1ab3d12` stays PENDING. It is not imported here, and per root
  its gate and controls were not re-run.
- **Earlier memory blow-ups.** The 45–67 GB events were transient machine state. The same stack now loads at under
  4 GB.
- **Next work (separate, not started).** The global pair-tube / open-thickening (reference 1077–1384), then
  `no_ball_of_tube_point` / `exists_allPairs_of_setup` / `exists_gradientLike_allPairs` (1327–1572), then the
  native `leftSphere_direct` consumer.

## Not claimed

All-pairs, the bridge, cancellation, a proper product, Poincaré. No push, and no account, model or permission change.
