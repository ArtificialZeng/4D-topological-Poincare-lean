# CLAUDE handoff — CL-NATIVE-RESCALED-STRIP (root dispatch `9f2eb6537b170e4665082679ca178962800e1a52`, amendment `90fe2a21c4e8389e4257fedd5fcf28dea13067e7`)

**Proof commit `aaccfbff82d9fb9ec726c2bffde8d0f6a0ce0262`.** Scope `research/git_claude/native_rescaled_strip/`; ACK `3fd589065`.
- **Sources.** `source/NativeRescaledStrip.lean` (core) and `source/NativeRescaledStripEnds.lean` (CP1).
- **Receipt.** `build/RECEIPT-NRS.md`, plus each build's `build/*.json` and `build/*.log`.
- **Gate.** `source/GateNRS.lean`, run in `build/GateNRS-001.log`: MODULE 4 + 5, COUNT 9, std3 only, and a
  packet-literal `example`.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_rescaled_strip/objects` on `LEAN_PATH`, then `import
  NativeRescaledStripEnds`, which imports `NativeRescaledStrip`.

## Terminal 1 (core)

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.exists_native_rescaled_strip`.

**Inputs** (`W = CappedCylinder (U:Set P)`, `D : GradientLikeStrip fiveModel g a b crit`, arbitrary finite `crit`):
- `hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g`; `ha : a ≤ a'`, `hab' : a' < b'`, `hb : b' ≤ b`;
- `μ` with `hμ : ContMDiffOn … μ (g ⁻¹' Ioo a' b')`, `hμ01 : ∀ x, μ x ∈ Icc 0 1`, and
  `hμV : ∀ x ∈ g ⁻¹' Ioo a' b', mfderiv … μ x (D.V x) = 0`;
- `σ` with `hσ : ContDiff ℝ ∞ σ`, `hσ' : ∀ t, 0 < deriv σ t`, `hσid : ∀ t, t ∉ Ioo a₃ b₃ → σ t = t`, and
  `h₃ : a' < a₃ ∧ b₃ < b'`;
- `Rn rmn : ∀ p ∈ crit, ℝ`, with the EXACT packet `hRn`, `hrmn` and raw `hconst`.

**Output.** In the packet's order, with the amendment formula retained as the last conjunct:
```lean
∃ D₂ : GradientLikeStrip fiveModel (Rearrange.rearranged g μ σ) a b crit,
  (∀ p hp, (D₂.chart p hp).χ = (D.chart p hp).χ ∧ (D₂.chart p hp).k = (D.chart p hp).k ∧
    (D₂.chart p hp).r₀ = (D.chart p hp).r₀ ∧ (D₂.chart p hp).R' = (D.chart p hp).R' ∧
    (D₂.chart p hp).R = Rn p hp) ∧
  (∀ p hp, D₂.rm p hp = rmn p hp) ∧
  ∃ φ : W → ℝ, Continuous φ ∧ (∃ m M₀, 0 < m ∧ ∀ x, m ≤ φ x ∧ φ x ≤ M₀) ∧ (∀ x, D₂.V x = φ x • D.V x) ∧
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ φ ∧ ∀ x, φ x = (1 + μ x * (deriv σ (g x) - 1))⁻¹
```

**Differences from the reference.**
- `hσmaps` is DERIVED inside: `σ` is strictly monotone (`strictMono_of_deriv_pos`) and fixes `a'` and `b'`. Codex's
  consumer output therefore suffices without it.
- The reference's `hreg`, `hcrit` and `hμcrit` are not needed.
- `hkidx` holds because `g₁ = g + μ p (σ (g p) − g p)` on the open old chart ball `χ '' {‖y‖ < Rn}`, using
  `hconst.1`. Then `MonotoneShift.morseIndex_congr_nhds` and `DistinctValues.morseIndex_add_const` apply. No
  Boundaryless `rearrange'` is used.
- The preimages come from `Rearrange.modifiedWithin_rearranged` and `ModifiedWithin.mono`.
- The `φ` bounds are `[(max σ'(t₂) 1)⁻¹, (min σ'(t₁) 1)⁻¹]`, where `t₁` and `t₂` are the min and max of the positive
  continuous `σ'` on `[a', b']` and `σ' = 1` outside. No strip compactness is assumed.

## Terminal 2 (CP1, physical ends)

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.exists_native_rescaled_strip_ends`.

**Inputs.** The same inputs as Terminal 1, plus the band cutoff's ACTUAL boundary clause, verbatim with
`a₂ b₂ := a' b'`:
`hμend : ∀ x ∈ nativeModel.boundary W, g x ∈ Ioo a' b' → ∀ᶠ y in 𝓝 x, μ y = 0`.

**Output.** The Terminal 1 conclusion, plus:
- `∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D₂.V x = D.V x`;
- `NativeFlow.TangentToEnds U (toNativeField D.V) → NativeFlow.TangentToEnds U (toNativeField D₂.V)`, i.e. the old
  `htan` transfers;
- the old `hint` (chart-ball images interior) gives the same statement for `D₂`.

**Standalone pieces.**
- `rescaled_V_eq_on_ends`: for any `D₂` with `D₂.V x = (1 + μ x (σ' (g x) − 1))⁻¹ • D.V x`.
- `tangentToEnds_of_V_eq_on_ends`.
- `rescale_factor_eq_one_on_ends`.

## Map from Codex's frozen `exists_native_single_target_lowering_of_allPairs`

Take `a' b' := a₂ b₂`:
- `hab' := hqI.1.trans hqI.2`;
- `hg := hg5`, i.e. `D₀.smooth` composed with `(modelChange U).symm`;
- its `μ`, `σ`, `hμ`, `hμ01`, `hμV`, `ContDiff σ`, `deriv σ > 0`, `σ = id` outside `(a₃, b₃)`, and `h₃` are used
  verbatim;
- its boundary clause is `hμend`;
- its `g₁ = Rearrange.rearranged g μ σ` matches the output type.

## Exact remaining inputs (not done here)

- **Codex.** Owns:
  - `Rn`, `rmn`, `hRn`, `hrmn` and the raw `hconst`;
  - then the new relative flow `exists_relative_gradient_flow D₂ htan₂`, from the transferred `htan`;
  - newF, basins and good-pair assembly.
- **DS179.** Owns the time change and hitting, given `D₂.V = φ • D.V` with `φ` positive, bounded, smooth and given
  by the explicit formula.
- **DS181.** Owns the old-field-shrink basin equivalence.
- Not claimed: cancellation, Whitney/DET, a proper product, Freedman/Poincaré. The original goal is NOT COMPLETE.
- The NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING. No heavy gate was rerun.
