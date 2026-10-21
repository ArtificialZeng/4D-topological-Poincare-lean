# DS192 — actual original-flow sheet neighborhood

**Task:** `DS-192-NATIVE-SHEET-NEIGHBORHOOD`
**Mathematical author:** DeepSeek
**Status:** `AUTHOR_ACTUAL_SHEET_NEIGHBORHOOD_COMPILED_OWNED_STD3_SAFETY_PASS`
**Human expert:** `NOT_REVIEWED`
**Original theorem:** `NOT_COMPLETE`

## 1. Exact target proved

The terminal theorem is

```
Poincare4D.NativeRelativeCriticalSwap.NativeSheetNeighborhoodTargets.nativeSheetNeighborhoodTarget_proof :
  ∀ {P} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U} {g} {a b} [T2Space P],
    Poincare4D.NativeRelativeCriticalSwap.NativeSheetNeighborhoodTargets.nativeSheetNeighborhoodTarget
```

in the same `NativeSheetNeighborhoodTargets` namespace. The exact frozen target
`source/NativeSheetNeighborhoodTarget.lean` is unchanged
(sha256 `3552af42eeddfb79fd14dfbcecb16b33eb16ebab103d3aacd93b0c4377bc1cb6`,
matching `ROOT_PREP_READY.json`) and the explicit `T2Space P` instance binder is
preserved.

Inputs are only the same original `W/g/D/F`, `hp/hq`, `ε > 0`, the raw
`r₀² < 2ε` and `8ε < rm²` chart inequalities, the raw gap `g p + 2ε < g q`, and
an already produced `C : CanonicalBufferCone D F hp hq ε`. There is no
`FullCancelConsts`, `Good`, desired-radius, continuity, positive-axis, capture
or `S`-nonzero input. The parameters are literally
`g p + C.data.γ`, `g q - C.data.ν`, `C.data.ν`, `C.data.u₀`.

For that data the theorem produces a genuine `r > 0` such that for every
`v : EuclideanSpace ℝ (Fin (5 - (D.chart q hq).k))` with `‖v‖ < r`:

1. `‖v‖² < ε`;
2. the actual `flowedTransitionSheet F hq (g p + C.data.γ) (g q - C.data.ν)
   C.data.ν C.data.u₀ v` lies in the ORIGINAL chart image
   `(D.chart p hp).χ '' {y | morseNorm 5 y ^ 2 < 3ε}`;
3. `0 < transitionAxial C.e₁ (pChartTransition F hp hq (g p + C.data.γ)
   (g q - C.data.ν) C.data.ν C.data.u₀ v)`.

This is the missing honest `r₁` producer that `CancelGoodExists.lean:348-411`
will choose below `δDoublePrime` and use at `437-440` for `Good.hHσ`. This task
alone does **not** prove `hLσ`, `FullConsts → Good`, the modified-field escape,
or cancellation.

## 2. Mathematical proof actually compiled

### CP1 — actual transition data from the canonical cone and raw supplier

From the same raw data the source obtains the actual DS184 supplier

```
buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
```

and uses its `tube_flow_domain`, `strip_left`, `strip_right` fields. The scalar
gap is re-derived directly, without any full-const input:

```
bufferEta_pos : 0 < bufferEta D hp hq ε
```

from `lowerEps - r₀²/2 > 0`, `upperEps - r₀²/2 > 0` and `r₀² < 2ε`.

The canonical equations `C.lo_eq`, `C.hi_eq`, `C.nu_eq`, `C.gamma_eq`, the
canonical level `C.data.levels` and the strict gap give

* `C.data.lo < g p + C.data.γ`,
* `g p + C.data.γ < g q - C.data.ν`,
* `g q - C.data.ν < C.data.hi`,
* both levels lie in `Ioo a b`,
* `g ⁻¹' Ioo C.data.lo C.data.hi ⊆ F.regularFlowDomain (g q - C.data.ν)`
  using `buf.tube_flow_domain`.

Then the EXISTING theorem `LevelTransition.native_level_transition` is
instantiated exactly as required:

```
LevelTransition.native_level_transition hq F hp hg C.data.hkp C.data.hν C.data.hγ
  rfl rfl hord hc1ab hc2ab hreg C.data.u_mem C.data.u_pure C.data.u_sq
  C.data.y_mem C.data.y_sq C.data.entry
```

This returns `hY0 : pChartTransition ... 0 = C.data.y₀`, a genuine `r₀ > 0`,
`ContDiffOn ℝ ∞ (pChartTransition ...) (Metric.ball 0 r₀)`, and the pointwise
packet including the actual sheet's p-chart `rm`-membership and
`morseNorm 5 (pChartTransition ... v) ^ 2 = 2 * C.data.γ`. The transition
geometry and derivatives are not ported or reproved.

### CP2 — `N² < 3ε` in the original p-chart

`2 * C.data.γ < 3 * ε` is derived from `C.gamma_eq` and the raw
`r₀² < 2ε`: `2 * lowerEps = r₀²/2 + ε < 2ε < 3ε` using `0 < ε`.

On `‖v‖ < r₀` the transition packet gives

* `flowedTransitionSheet ... v ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}`,
* `morseNorm 5 (pChartTransition ... v) ^ 2 = 2 * C.data.γ < 3ε`.

The witness for the original chart image is the actual p-coordinate
`pChartTransition ... v`. The genuine chart right-inverse identity is supplied
by the actual chart API together with the transition's chart-domain witness:

```
(D.chart p hp).symm_image_eq
  (D.modelBall_subset_image_ball p hp hHp)
```

This is a use of the supplier's real chart inverse/domain data, not a new
abstract map and not a desired-membership premise. Hence
`flowedTransitionSheet ... v ∈ (D.chart p hp).χ '' {y | N y ^ 2 < 3ε}`.

### CP3 — positive actual axial component on a genuine radius

At `0`, `hY0` and `C.e₁_eq` identify `C.e₁` with `C.data.axis`; the finite-sum
identity `transitionAxial_eq_sum` and
`LevelTransitionCone.morseNorm_sq_eq_sum` give

```
transitionAxial C.e₁ (pChartTransition ... 0)
  = (morseNorm 5 C.data.y₀)⁻¹ * (morseNorm 5 C.data.y₀)^2
  = morseNorm 5 C.data.y₀ > 0,
```

using `C.data.y_norm_pos`. This is exactly the proof-local finite-sum step
attributed to `NativeCancelHdB.lean:429-436`.

Continuity of the actual transition at `0` comes from
`hYsm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr₀)`. Continuity of
the axial component is obtained by rewriting the finite sum as
`LevelTransition.axialL C.e₁` applied to the transition
(`axialL_apply`, `transitionAxial_eq_sum`) and composing continuous maps. The
open `Ioi 0` preimage then gives a genuine `rax > 0` with
`0 < ∑ i, pChartTransition ... v i * C.e₁ i` for `‖v‖ < rax`. This is the
proof-local `hax0/hYcont0/haxc/rax` argument attributed to
`NativeCancelHdB.lean:429-445`; no joint-neighborhood theorem or hdB result is
assumed.

The final radius is

```
r = min r₀ (min rax (Real.sqrt ε))
```

which is positive. For `‖v‖ < r`:

* `‖v‖ < Real.sqrt ε` gives `‖v‖² < ε` via `mul_pos` and `nlinarith`;
* `‖v‖ < r₀` gives the CP2 chart membership;
* `‖v‖ < rax` gives the CP3 axial positivity via `Metric.mem_ball`,
  `dist_zero_right`, and `transitionAxial_eq_sum`.

Thus all three literal target conclusions are outputs of the original data.

## 3. Sources consumed (no re-derivation)

| Source | Use |
| --- | --- |
| `claude/.../native_cancel_level_transition/source/NativeLevelTransition.lean:302-330` | Actual `LevelTransition.native_level_transition`: `Y 0 = y₀`, `r₀ > 0`, `ContDiffOn Y`, actual `H` p-ball and `N(Y v)² = 2γ`. Consumed, not ported. |
| `.../NativeLevelTransition.lean:61-84` | `axialL`, `axialL_apply`, `transitionAxial_eq_sum` for the finite-sum/continuity step. |
| `codex/.../native_cancel_buffer_cone/source/NativeCancelBufferCone.lean:28-58` | `CanonicalBufferCone` equations `gamma_eq`, `nu_eq`, `lo_eq`, `hi_eq`; `C.data` is the existing `AxisData`. |
| `codex/.../native_cancel_axis_tube/source/NativeCancelAxisTube.lean:26-87` | `AxisData` raw fields `hkp/hkq/hν/hγ/u_mem/u_pure/u_sq/y_mem/y_sq/entry/levels` and `y_norm_pos`; `C.e₁_eq` identifies the same normalized axis. |
| `codex/.../native_canonical_cancel_consts/source/NativeCanonicalCancelConsts.lean:45-66` | Source guidance for the canonical specialization of the level order and regular band. No `FullCancelConsts` is imported or required; only `nativeCancellationBuffers` is used. |
| `claude/.../native_cancel_hdB/source/NativeCancelHdB.lean:414-445` | The exact proof-local axial positivity and continuity/open-`Ioi` argument, ported with attribution. `hdB` itself is not reproved or assumed. |

No broad flow geometry, old bank, `hLσ`, full-const, Good or cancellation work
was re-derived. No private declaration is called by a fabricated name.

## 4. Receipts and hashes

All compilation used only
`python3 environment/build.py <module>` and the frozen environment
(`environment/environment.json`, sha256
`21dc69b2f68705f5b5216f1c35c5980b52ab5fd85f967a18e0b8f82bdd8508b8`).

| Module | Receipt | Exit | Source sha256 | Log sha256 | Olean sha256 |
| --- | --- | --- | --- | --- | --- |
| `NativeSheetNeighborhoodTarget` | `build/NativeSheetNeighborhoodTarget-001.json` | 0 | `3552af42…f7bc1cb6` | `07f53b6f…d21400` | `db55dd71…1fdb595` |
| `NativeSheetNeighborhood` (attempt 1) | `build/NativeSheetNeighborhood-001.json` | 1 | `f01f0f67…af4156f6` | `9306ef94…76f3754d` | — |
| `NativeSheetNeighborhood` (attempt 2) | `build/NativeSheetNeighborhood-002.json` | 1 | `29b059a1…328f0e3a` | `7b3a08f3…dffb75c2` | — |
| `NativeSheetNeighborhood` (success) | `build/NativeSheetNeighborhood-003.json` | 0 | `0a9feb51…cf5bfa2d` | `e3b0c442…b855` (empty log) | `43a03d9e…22fbd266` |
| `Audit` | `build/Audit-001.json` | 0 | `0352f207…b36ace76` | `f389cf7f…d6441c` | `8c7a6d9a…3bf6f8f70` |

Full final source snapshot: `build/NativeSheetNeighborhood-003.source.lean.txt`
(sha256 `0a9feb510cec16ca0fc44f2b94454aae9e082129be826a428ba49f6dcf5bfa2d`,
identical to `source/NativeSheetNeighborhood.lean`). Audit snapshot:
`build/Audit-001.source.lean.txt`, identical to `source/Audit.lean` and to
`environment/Audit.lean.txt`.

### Audit result (actual)

`build/Audit-001.log` contains:

```
MODULE	NativeSheetNeighborhood	7
MODULE	NativeSheetNeighborhoodTarget	6
COUNT	13
DS192_ALL_OWNED_STD3_SAFETY_PASS
@Poincare4D.NativeRelativeCriticalSwap.NativeSheetNeighborhoodTargets.nativeSheetNeighborhoodTarget_proof : …
  Poincare4D.NativeRelativeCriticalSwap.NativeSheetNeighborhoodTargets.nativeSheetNeighborhoodTarget
'…nativeSheetNeighborhoodTarget_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
DS192_EXACT_SHEET_NEIGHBORHOOD_PROOF
```

The module-index gate covered all 13 owned declarations in both modules,
including private/generated ones, rejected custom axioms/`sorryAx`/`unsafe`/
`partial`/`implementedBy`, and allowed only `propext`, `Classical.choice`,
`Quot.sound`. The independent example checked the theorem at the exact
original typed target.

## 5. Failed attempts preserved

### Attempt 001 — `build/NativeSheetNeighborhood-001.log`

Source sha256 `f01f0f67aaa63b93274e7ba7e83cc987aa117ed2c6c754b569ffd4afad4156f6`,
exit 1, six errors:

1. `hreg`: `rw [C.lo_eq, C.hi_eq, C.nu_eq] at hx ⊢` failed because `C.data.lo`
   does not occur in the goal `x ∈ F.regularFlowDomain (...)` after `intro`.
2. `hmem`: `rw [hYsq]` failed because the goal was the set membership
   `... v ∈ {y | morseNorm 5 y ^ 2 < 3 * ε}`, not the unfolded inequality.
3. `AxisData.axis` was an unknown identifier: the `CancelAxisTube` namespace
   was not opened.
4. The `sq_lt_sq`/`abs_of_nonneg` route collapsed the goal to
   `‖v‖ ^ 2 < ‖v‖ ^ 2` (bad rewrite elaboration).
5. The subsequent `Real.sq_sqrt` rewrite could not find `√ε ^ 2` for the same
   reason.
6. `Metric.mem_ball_zero.mpr` is not a declaration in this toolchain.

The exact source and log are preserved in
`build/NativeSheetNeighborhood-001.source.lean.txt` and
`build/NativeSheetNeighborhood-001.log`.

### Attempt 002 — `build/NativeSheetNeighborhood-002.log`

Source sha256 `29b059a1748b7daec24d093cc175dcdfe68fcf75737d45c6d6caa8d1328f0e3a`,
exit 1, two errors:

1. `simpa only [C.lo_eq, C.hi_eq]` left `x ∈ g ⁻¹' Ioo ...` instead of
   `g x ∈ Ioo ...`; `Set.mem_preimage` was missing from the simp set.
2. `add_pos_of_nonneg_of_pos h1 h2` had its arguments in the wrong order; the
   second factor `√ε + ‖v‖` required `add_pos_of_pos_of_nonneg h2 h1`.

The exact source and log are preserved in
`build/NativeSheetNeighborhood-002.source.lean.txt` and
`build/NativeSheetNeighborhood-002.log`.

### Attempt 003 — success

`build/NativeSheetNeighborhood-003` compiled with exit code 0 and an empty
compiler log (no errors and no `sorry`/`admit` warnings). The build snapshot is
byte-identical to the submitted main source.

## 6. Honest scope limits

* The exact target `nativeSheetNeighborhoodTarget` is proved; this is the
  actual original-flow sheet-neighborhood `r₁` producer.
* `hLσ` is **not** proved here.
* `FullConsts → Good` is **not** proved here; no `FullCancelConsts` is imported
  or assumed.
* Modified-field escape, compactness, nonzero `S`, and the cancellation field
  are **not** proved here.
* No assumption of the desired neighborhood, positivity, capture, continuity,
  or any radius was added; the radius is constructed.
* No Git operation, state/GUI/model change, old-WIP edit, dependency-bank
  rebuild, or new devProbe was performed. The frozen target was not modified.
* Human expert: `NOT_REVIEWED`. Original theorem: `NOT_COMPLETE`.
